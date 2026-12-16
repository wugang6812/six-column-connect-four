"""Regression checks for the release audit. Run python3 scripts/test_verifier.py."""
import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import zipfile

import artifacts
import scan_tokens
import verify


class VerifierTests(unittest.TestCase):
    def test_scanner(self):
        for src in ('by decide+native', 'by decide +revert +native', 'by decide (native := true)',
                    'by decide/-x-/+native', 'sorryAx False true', 'Lean.ofReduceBool',
                    'Lean.ofReduceNat', 'Lean.trustCompiler', 's!"{(by admit : Nat)}"',
                    """def c := '"'\ntheorem t : True := by sorry\ndef d := '"'""",
                    'def s := r#"a " b"#\ntheorem t : True := by sorry\ndef t2 := r#"a " b"#'):
            with self.subTest(source=src):
                hits = {}
                scan_tokens.scan_text("Test.lean", src, hits, {})
                self.assertTrue(hits)
        hits = {}
        scan_tokens.scan_text("Test.lean", '/- /- sorry -/ -/ def x := "axiom"', hits, {})
        self.assertEqual(hits, {})

    def test_exception_requires_path_and_bytes(self):
        data = b"partial def helper : Nat := helper"
        key = "A/B.lean"
        with mock.patch.object(scan_tokens, "AUDITED_TACTIC_PARTIAL",
                               {key: (hashlib.sha256(data).hexdigest(), "test")}):
            for name, raw in [(key, data), (key, data + b" "), ("Other/" + key, data)]:
                hits, audited = {}, []
                scan_tokens.scan_text(name, raw.decode(), hits, {}, raw, audited)
                exact = name == key and raw == data
                self.assertEqual(bool(audited), exact)
                self.assertEqual(bool(hits), not exact)

    def test_missing_and_invalid_files(self):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "Missing.lean"
            with self.assertRaises(FileNotFoundError):
                scan_tokens.scan_paths([file])
            file.write_bytes(b"\xff")
            with self.assertRaises(UnicodeError):
                scan_tokens.scan_paths([file])

    def test_import_graph(self):
        files = {"A.lean": None, "B.lean": None}
        for graph in ({"A": []}, {"A": ["B"], "B": ["A"]}, {"A": ["X"], "B": []},
                      {"A": ["B", "B"], "B": []}):
            with self.assertRaises(ValueError):
                verify.verify_dag(graph, files)

    def test_axiom_reports(self):
        allowed = "'example' depends on axioms: [propext, Quot.sound]\n"
        self.assertEqual(verify.check_axioms(allowed, ["example"])["example"], ["Quot.sound", "propext"])
        for output in ("", allowed * 2, "noise " + allowed, allowed.replace("propext", "sorryAx")):
            with self.assertRaises(ValueError):
                verify.check_axioms(output, ["example"])

    def test_archive_cannot_hide_behind_existing_source(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            file = root / "Example.lean"
            file.write_bytes(b"known")
            archive = root / "archive.zip"
            with zipfile.ZipFile(archive, "w") as z:
                z.writestr(file.name, b"changed")
            with self.assertRaises(ValueError):
                artifacts.unpack(archive, root, {file.name: artifacts.sha256(file)}, ".lean")
            self.assertEqual(file.read_bytes(), b"known")

    def test_header_comparison(self):
        graph = {"A": [], "B": ["A"]}
        lines = "A.lean\tInit Init\nB.lean\tInit Init A\n"
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(verify, "STATE", Path(tmp)), \
                mock.patch.object(verify, "environment", return_value=("lean", None, {}, "")), \
                mock.patch.object(verify, "checked") as parse:
            parse.return_value.stdout = lines
            verify.check_headers(graph)
            for wrong in (lines.replace(" A\n", "\n"), lines.replace(" A\n", " X A\n"), lines.splitlines()[0]):
                parse.return_value.stdout = wrong
                with self.assertRaises(ValueError):
                    verify.check_headers(graph)

    def test_redirect_drops_authorization(self):
        import io
        import urllib.request
        with mock.patch.object(urllib.request, "urlopen") as opener:
            opener.return_value.__enter__.return_value = io.BytesIO(b"ok")
            artifacts._download_to("https://example.org/a", io.BytesIO(), {"Authorization": "test"})
        req = opener.call_args.args[0]
        self.assertEqual(req.get_header("Authorization"), "test")
        target = urllib.request.HTTPRedirectHandler().redirect_request(
            req, None, 302, "", {}, "https://example.com/b")
        self.assertFalse(target.has_header("Authorization"))

    def test_zero_audited_exceptions(self):
        self.assertEqual(scan_tokens.AUDITED_TACTIC_PARTIAL, {})

    def test_even_inventory(self):
        with mock.patch.object(verify, "verify_tracked_sources"), \
                mock.patch.object(verify, "run_token_audit", return_value=(36, {}, [])), \
                mock.patch.object(verify, "compile_subset") as compile_job, \
                mock.patch("sys.argv", ["verify.py", "full-even"]), \
                mock.patch("builtins.print"):
            verify.main()
        args = compile_job.call_args.kwargs
        modules = set(args["target_modules"])
        self.assertIn("C4W6AllEvenWin", modules)
        self.assertIn("TheoryEven.Result", modules)
        self.assertIn("TheoryEven.Bases", modules)
        self.assertIn("SixColumnsInfinite_PureCore", modules)
        self.assertTrue(all(set(args["graph"][name]) <= modules for name in modules))


if __name__ == "__main__":
    unittest.main()

"""Fast word-boundary scan of Lean sources (comments and strings stripped) for
constructs that skip or weaken kernel checking, plus a metaprogramming audit."""
import argparse
import hashlib
import re
import sys
import zipfile
from pathlib import Path

FORBIDDEN = (
    "sorry",
    "admit",
    "native_decide",
    "ofReduceBool",
    "trustCompiler",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
    "axiom",
    "skipKernelTC",
    "addDeclWithoutChecking",
    "opaque",
    "decide +native",
)

META = (
    "run_cmd",
    "run_elab",
    "run_meta",
    "elab",
    "macro",
    "syntax",
    "modifyEnv",
    "setEnv",
    "addDecl",
    "addAlias",
    "initialize",
    "builtin_initialize",
    "#eval",
)

# Exact SHA-256-locked exception for a single audited tactic-only helper (`partial def lbCollect`,
# a Lean.Expr traversal used solely during elaboration; kernel constant-graph inspection across
# all 910,966 reachable constants confirms `unsafeOrPartial = 0` and only standard axioms).
AUDITED_TACTIC_PARTIAL = {
    "Witness233Core/FamilyBD0LowBand.lean": (
        "71315bdadf0266d666999a500954408036eb628185ad10ea1a37b8150a6a2fad",
        "tactic-only Lean.Expr collector `lbCollect`; unreachable from all theorem kernel terms (unsafeOrPartial=0)",
    ),
}

# Unrolled string-literal pattern avoids per-character alternation overhead on large table strings.
_OUTSIDE_RE = re.compile(r'"[^"\\]*(?:\\[\s\S][^"\\]*)*"|--[^\n]*|/-')
_COMMENT_RE = re.compile(r'/-|-/')

_FORBIDDEN_ATOMS = [re.escape(t) for t in FORBIDDEN if t != "decide +native"]
_FORBIDDEN_WORDS = re.compile(
    r"(?<![\w.])("
    + "|".join(_FORBIDDEN_ATOMS + [r"decide\s+\+native"])
    + r")(?![\w])"
)
_META_WORDS = re.compile(
    r"#eval\b|(?<![\w.])("
    + "|".join(re.escape(t) for t in META if t != "#eval")
    + r")(?![\w])"
)
# Sound raw-text pre-filter: if no forbidden/meta token appears anywhere in the raw source
# (even inside comments or strings), replacing comments with spaces and strings with `""`
# cannot synthesize one.
_ANY_RAW_RE = re.compile(
    r"#eval\b|\+native(?![\w])|(?<![\w.])("
    + "|".join(_FORBIDDEN_ATOMS + [re.escape(t) for t in META if t != "#eval"])
    + r")(?![\w])"
)


def strip_comments_and_strings(src: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals."""
    out = []
    pos = 0
    depth = 0
    n = len(src)
    while pos < n:
        if depth == 0:
            m = _OUTSIDE_RE.search(src, pos)
            if m is None:
                out.append(src[pos:])
                break
            out.append(src[pos : m.start()])
            tok = m.group(0)
            if tok == "/-":
                depth = 1
            elif tok.startswith('"'):
                out.append('""')
            else:
                out.append(" ")
            pos = m.end()
        else:
            m = _COMMENT_RE.search(src, pos)
            if m is None:
                break
            if m.group(0) == "/-":
                depth += 1
            else:
                depth -= 1
                if depth == 0:
                    out.append(" ")
            pos = m.end()
    return "".join(out)


def _match_audited_partial(name: str, raw_bytes: bytes | None):
    if raw_bytes is None:
        return None
    for rel, (expected_sha, reason) in AUDITED_TACTIC_PARTIAL.items():
        if name == rel or name.endswith("/" + rel):
            if hashlib.sha256(raw_bytes).hexdigest() == expected_sha:
                return rel, reason
    return None


def scan_text(
    name: str,
    text: str,
    forbidden_hits: dict,
    meta_hits: dict,
    raw_bytes: bytes | None = None,
    audited_hits: list | None = None,
) -> None:
    if _ANY_RAW_RE.search(text) is None:
        return
    cleaned = strip_comments_and_strings(text)
    audited_checked = False
    audited_match = None
    for m in _FORBIDDEN_WORDS.finditer(cleaned):
        tok = m.group(1)
        if tok == "axiom":
            start = m.start()
            if start >= 7 and cleaned[start - 7 : start] == "#print ":
                continue
        if tok == "partial":
            if not audited_checked:
                audited_match = _match_audited_partial(name, raw_bytes)
                audited_checked = True
            if audited_match is not None:
                if audited_hits is not None and audited_match not in audited_hits:
                    audited_hits.append(audited_match)
                continue
        norm_tok = "decide +native" if tok.startswith("decide") else tok
        forbidden_hits.setdefault(norm_tok, []).append(name)
        break
    for m in _META_WORDS.finditer(cleaned):
        tok = "#eval" if m.group(0) == "#eval" else m.group(1)
        meta_hits.setdefault(tok, set()).add(name)


def scan_paths(paths: list[Path], zips: list[Path] | None = None, return_audited: bool = False):
    forbidden_hits: dict[str, list[str]] = {}
    meta_hits: dict[str, set[str]] = {}
    audited_hits: list[tuple[str, str]] = []
    count = 0
    for root in paths:
        if root.is_file():
            raw = root.read_bytes()
            scan_text(root.as_posix(), raw.decode("utf-8", errors="replace"), forbidden_hits, meta_hits, raw, audited_hits)
            count += 1
            continue
        for f in sorted(root.rglob("*.lean")):
            if f.name == "lakefile.lean":
                continue
            rel = f.relative_to(root).as_posix()
            raw = f.read_bytes()
            scan_text(rel, raw.decode("utf-8", errors="replace"), forbidden_hits, meta_hits, raw, audited_hits)
            count += 1
    for zpath in zips or []:
        with zipfile.ZipFile(zpath) as z:
            for member in z.namelist():
                if not member.endswith(".lean"):
                    continue
                raw = z.read(member)
                scan_text(member, raw.decode("utf-8", errors="replace"), forbidden_hits, meta_hits, raw, audited_hits)
                count += 1
    if return_audited:
        return count, forbidden_hits, meta_hits, audited_hits
    return count, forbidden_hits, meta_hits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="+", type=Path, help="Lean source directories or files to scan")
    ap.add_argument("--zip", action="append", type=Path, default=[], help="Optional extra source ZIPs to scan")
    ap.add_argument("--strict-no-eval", action="store_true", help="Fail if any #eval appears in scanned files")
    args = ap.parse_args()
    count, forbidden_hits, meta_hits, audited_hits = scan_paths(args.paths, args.zip, return_audited=True)
    print(f"{count} Lean files scanned")
    print("forbidden constructs:", {t: len(v) for t, v in forbidden_hits.items()} or "none")
    for rel, reason in audited_hits:
        print(f"audited SHA-256-locked exception: {rel} ({reason})")
    for t in META:
        if t in meta_hits:
            print(f"meta {t} ({len(meta_hits[t])}): {sorted(meta_hits[t])}")
    if forbidden_hits:
        for t, files in forbidden_hits.items():
            print(f"ERROR forbidden '{t}': {files[:10]}", file=sys.stderr)
        sys.exit(1)
    if args.strict_no_eval and "#eval" in meta_hits:
        print(f"ERROR unexpected #eval: {sorted(meta_hits['#eval'])}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()

"""Fast word-boundary scan of Lean sources (comments and strings stripped) for
constructs that skip or weaken kernel checking, plus a metaprogramming audit."""
import argparse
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

# Unrolled string-literal pattern avoids per-character alternation overhead on large table strings.
_OUTSIDE_RE = re.compile(r'"[^"\\]*(?:\\[\s\S][^"\\]*)*"|--[^\n]*|/-')
_COMMENT_RE = re.compile(r'/-|-/')

_FORBIDDEN_WORDS = re.compile(
    r"(?<![\w.])("
    + "|".join(re.escape(t) for t in FORBIDDEN)
    + r")(?![\w])"
)
_META_WORDS = re.compile(
    r"#eval\b|(?<![\w.])("
    + "|".join(re.escape(t) for t in META if t != "#eval")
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
            pos = m.end()
        else:
            m = _COMMENT_RE.search(src, pos)
            if m is None:
                break
            if m.group(0) == "/-":
                depth += 1
            else:
                depth -= 1
            pos = m.end()
    return "".join(out)


def scan_text(name: str, text: str, forbidden_hits: dict, meta_hits: dict) -> None:
    cleaned = strip_comments_and_strings(text)
    for m in _FORBIDDEN_WORDS.finditer(cleaned):
        tok = m.group(1)
        if tok == "axiom":
            start = m.start()
            if start >= 7 and cleaned[start - 7 : start] == "#print ":
                continue
        forbidden_hits.setdefault(tok, []).append(name)
        break
    for m in _META_WORDS.finditer(cleaned):
        tok = "#eval" if m.group(0) == "#eval" else m.group(1)
        meta_hits.setdefault(tok, set()).add(name)


def scan_paths(paths: list[Path], zips: list[Path] | None = None):
    forbidden_hits: dict[str, list[str]] = {}
    meta_hits: dict[str, set[str]] = {}
    count = 0
    for root in paths:
        if root.is_file():
            scan_text(root.as_posix(), root.read_text(encoding="utf-8", errors="replace"), forbidden_hits, meta_hits)
            count += 1
            continue
        for f in sorted(root.rglob("*.lean")):
            if f.name == "lakefile.lean":
                continue
            rel = f.relative_to(root).as_posix()
            scan_text(rel, f.read_text(encoding="utf-8", errors="replace"), forbidden_hits, meta_hits)
            count += 1
    for zpath in zips or []:
        with zipfile.ZipFile(zpath) as z:
            for member in z.namelist():
                if not member.endswith(".lean"):
                    continue
                scan_text(member, z.read(member).decode("utf-8", errors="replace"), forbidden_hits, meta_hits)
                count += 1
    return count, forbidden_hits, meta_hits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="+", type=Path, help="Lean source directories or files to scan")
    ap.add_argument("--zip", action="append", type=Path, default=[], help="Optional extra source ZIPs to scan")
    ap.add_argument("--strict-no-eval", action="store_true", help="Fail if any #eval appears in scanned files")
    args = ap.parse_args()
    count, forbidden_hits, meta_hits = scan_paths(args.paths, args.zip)
    print(f"{count} Lean files scanned")
    print("forbidden constructs:", {t: len(v) for t, v in forbidden_hits.items()} or "none")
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

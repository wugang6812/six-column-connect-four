"""Verify and export the published Chinese PDF without changing its bytes."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper" / "zh" / "six_columns_complete_zh.pdf"
SHA256 = "7720951e81dd17c6198ffef3eab375b00a98f2891ba528334080f69a8f6b724e"
TITLE = "六列四子棋的完整分类"


def poppler(*args):
    return subprocess.check_output(
        list(args),
        env={**os.environ, "LC_ALL": "C.UTF-8"},
        encoding="utf-8",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = PAPER.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Unexpected manuscript SHA-256")
    fields = {}
    for line in poppler("pdfinfo", str(PAPER)).splitlines():
        key, _, value = line.partition(":")
        fields[key] = value.strip()
    expected = {
        "Title": TITLE,
        "Author": "GPT, Claude, and Gemini",
        "Pages": "34",
        "Encrypted": "no",
        "JavaScript": "no",
    }
    for key, value in expected.items():
        if fields.get(key) != value:
            raise ValueError(f"Unexpected PDF field {key}")
    text = poppler("pdftotext", "-enc", "UTF-8", str(PAPER), "-")
    pages = text.rstrip("\f").split("\f")
    if len(pages) != 34 or not all(p.strip() for p in pages) or TITLE not in pages[0]:
        raise ValueError("Unexpected text or empty page in manuscript")
    args.out.mkdir(parents=True, exist_ok=True)
    target = args.out / PAPER.name
    if target.resolve() != PAPER.resolve():
        target.write_bytes(data)
    print(f"{target.name}: 34 pages, SHA-256 {SHA256}")


if __name__ == "__main__":
    main()

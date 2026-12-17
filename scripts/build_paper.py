"""Verify and export the published English and Chinese PDFs without changing their bytes."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPERS = [
    {
        "path": ROOT / "paper" / "en" / "six_columns_complete_en.pdf",
        "sha256": "7742efcad10d1ba8e34e65e9abef29ec36d1b88f6b6599d46b17aa4203802667",
        "pdf_title": "A Complete Classification of Six-Column Connect Four (Version 2)",
        "page1_title": "A Complete Classification of Six-Column Connect Four",
        "pages": 50,
    },
    {
        "path": ROOT / "paper" / "zh" / "six_columns_complete_zh.pdf",
        "sha256": "dfbcdf9d9f33cc4d6ba2579160fcec3447b974b7229caf6c8776af6ceafe295f",
        "pdf_title": "六列四子棋的完整分类（第二版）",
        "page1_title": "六列四子棋的完整分类",
        "pages": 40,
    },
]


def poppler(*args):
    return subprocess.check_output(
        list(args),
        env={**os.environ, "LC_ALL": "C.UTF-8"},
        encoding="utf-8",
    )


def verify_and_export(spec, out_dir):
    paper = spec["path"]
    sha256 = spec["sha256"]
    pdf_title = spec["pdf_title"]
    page1_title = spec["page1_title"]
    page_count = spec["pages"]
    data = paper.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha256:
        raise ValueError(f"Unexpected manuscript SHA-256 for {paper.name}")
    fields = {}
    for line in poppler("pdfinfo", str(paper)).splitlines():
        key, _, value = line.partition(":")
        fields[key] = value.strip()
    expected = {
        "Title": pdf_title,
        "Author": "GPT, Claude, and Gemini",
        "Pages": str(page_count),
        "Encrypted": "no",
        "JavaScript": "no",
    }
    for key, value in expected.items():
        if fields.get(key) != value:
            raise ValueError(f"Unexpected PDF field {key} in {paper.name}: got {fields.get(key)!r}")
    text = poppler("pdftotext", "-enc", "UTF-8", str(paper), "-")
    pages = text.rstrip("\f").split("\f")
    if len(pages) != page_count or not all(p.strip() for p in pages) or page1_title not in pages[0]:
        raise ValueError(f"Unexpected text or empty page in {paper.name}")
    target = out_dir / paper.name
    if target.resolve() != paper.resolve():
        target.write_bytes(data)
    print(f"{target.name}: {page_count} pages, SHA-256 {sha256}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for spec in PAPERS:
        verify_and_export(spec, args.out)


if __name__ == "__main__":
    main()

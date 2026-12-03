# Reproducing version 0.1.0

Use Git, Python 3.11 or later, and the Lean 4 toolchain selected by `lean/lean-toolchain`: `leanprover/lean4:v4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`). This project has **zero external Lean package dependencies** (`lean/lake-manifest.json` lists `"packages": []`, no Mathlib download required).

```sh
git clone --branch v0.1.0 https://github.com/wugang6812/six-column-connect-four.git
cd six-column-connect-four
python3 scripts/verify.py core --jobs 2
python3 scripts/verify.py sources
```

## What each verification mode establishes

Be careful not to conflate hash checking, partial cold builds, full cold builds, and historical seal receipts:

| Command | Work performed on your machine | Release download? |
| --- | --- | --- |
| `core` | Verifies SHA-256 of all 106 Git-tracked modules, runs token scan, **cold-compiles all 88 zero-shard core modules** from source (frozen Layer 0 theory/checkers, `CounterexampleQ20`, `AxiomAudit`/`AxiomAuditAll`, `Empty6x2Refutation`, `Generated.W6x4Z` 7/7, `OpeningGlue`, `SixColumnsInfinite_PureCore`, and all 57 hand-written W10/W12/W14/MidCut/Packed checker/theory modules), and checks `CheckCore.lean` + `ReviewAuditH4.lean` axioms. | None (0 MB) |
| `sources` | Downloads all 7 Release source archives (35.4 MB total), unpacks all 14,103 shard `.lean` files under `lean/`, verifies all 14,209 per-file SHA-256 hashes against `certificates/modules.json`, verifies import DAG acyclicity against `certificates/imports.json`, and runs `scripts/scan_tokens.py` across all 14,213 Lean files (asserting 0 forbidden constructs and 0 `#eval`). Does **not** run Lean on the shard files. | 7 ZIPs (35.4 MB) |
| `h6` | Downloads `c4w6-h6-source.zip` (1.07 MB, 97 files), verifies hashes and tokens, **cold-compiles 186 modules** (all 88 core + all 98 `Generated.W6x6Z` modules), and checks `ReviewAudit.lean` (`H=2`, `H=4`, `H=6`, `opening_all_even_of_roots`, `review_conditional`) plus `CheckCore.lean`. Peak RAM per `W6x6Z` shard is ~2.5–3 GiB; 8+ GiB RAM recommended (use `--jobs 1` on tight-memory machines). | 1 ZIP (1.07 MB) |
| `full` | Runs `sources`, then **cold-compiles all 14,209 project modules** from source in topological order with zero binary cache, and runs `CheckEndpoints.lean` verifying exact types and standard Lean axioms (`⊆ {propext, Classical.choice, Quot.sound}`) for all 5 finite all-even endpoints and all 3 infinite-strip endpoints. Requires substantial RAM and many CPU-hours (compiled `.olean` closure is ~12.3 GiB). | 7 ZIPs (35.4 MB) |

Adding `--leanchecker` to `core`, `h6`, or `full` additionally invokes the official standalone `leanchecker` binary bundled with Lean `4.34.0-rc2` on the top compiled modules of that mode.

Each Lean run creates a fresh temporary workspace under `.replay/<mode>-*/` with its own compiled objects, per-module logs, and a machine-readable `acceptance.json`. `--jobs` limits concurrent Lean processes; each process uses all logical CPU cores visible to it (`-j <cores>`).

## Offline verification

Download the 7 `c4w6-*-source.zip` archives (and `SHA256SUMS.txt` if desired) from the tagged Release into one local directory, then pass `--assets /path/to/dir`:

```sh
python3 scripts/verify.py core --jobs 2
python3 scripts/verify.py sources --assets /path/to/dir
python3 scripts/verify.py h6 --assets /path/to/dir --jobs 2
python3 scripts/verify.py full --assets /path/to/dir --jobs 2
```

Every archive is verified for exact byte length and SHA-256 before extraction, and every member is checked against `certificates/modules.json` before writing. Locally modified files cause an immediate error. To recreate the 7 deterministic source archives bit-for-bit from a materialized checkout, run:

```sh
python3 scripts/pack_sources.py --out _build/source-archives
```

## Why `v0.1.0` distributes sources only (no `.olean` cache)

Unlike the five-column proof (3,204 modules, ~140 MB compressed `.olean` cache), the full six-column all-even compiled `.olean` closure spans 14,205 modules totaling **12.29 GiB uncompressed** (8.00 GiB in `Generated.PureAir` alone), exceeding single-asset hosting limits and standard CI runner disk budgets. Instead:

1. All 14,209 `.lean` sources are distributed in full (106 in Git + 14,103 across 7 deterministic Release ZIPs totaling 35.4 MB).
2. GitHub Actions CI cold-compiles all 88 core modules (`verify.py core`, zero binary cache) and verifies all 14,209 source hashes, import DAG, and token scan (`verify.py sources`) on tagged releases.
3. The full-closure sealed build receipts (`v4.1 Review-Hardened`, 2026-12-02), `FinalAxiomsAudit.log`, 58-module standalone `leanchecker` replay receipt, independent external review report, and independent C WDL solver runs are archived under [`receipts/`](../receipts/).

## Independent solver tools and manuscript typesetting

See [`tools/README.md`](../tools/README.md) for compiling `tools/independent_solver/c4wdl.c`, `c4wdl2.c`, and the C++ certificate tools (`zlib1g-dev` required).

To typeset the Chinese manuscript on Ubuntu/Debian:

```sh
sudo apt-get install texlive-latex-extra texlive-xetex texlive-lang-chinese texlive-fonts-recommended fonts-linuxlibertine fonts-noto-cjk
python3 scripts/build_paper.py --out _build/paper
```

The script runs three XeLaTeX passes and fails on undefined references, undefined citations, or missing font characters. PDF bytes can differ slightly across TeX installations.

## Subsequent releases (odd heights & English manuscript)

When odd-height proofs ($H = 7, 9, \dots$), an English manuscript (`paper/en/six_columns_even_win_en.tex`), or proof-compression improvements are completed, regenerate `certificates/{modules,imports,sources,core-modules}.json`, verify candidate assets offline before tagging, publish the new tag and assets via the maintenance SOP, and preserve `v0.1.0` unchanged for citation.

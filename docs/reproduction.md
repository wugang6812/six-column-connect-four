# Reproducing the `v2.0.0` / `v2.1.0` proofs

Use Git, Python 3.11 or later, and the Lean 4 toolchain selected by `lean/lean-toolchain`: `leanprover/lean4:v4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`). This project has **zero external Lean package dependencies** (`lean/lake-manifest.json` lists `"packages": []`, no Mathlib download required).

```sh
git clone --branch v2.1.0 https://github.com/wugang6812/six-column-connect-four.git
cd six-column-connect-four
python3 scripts/verify.py core --jobs 2 --leanchecker
python3 scripts/verify.py sources --check-headers
```

## What each verification mode establishes in `v2.0.0`

Each row describes an independent verification mode in `scripts/verify.py`:

| Command | Work performed on your machine | Release download? |
| --- | --- | --- |
| `core` | Verifies SHA-256 of all `96` Git-tracked modules, runs zero-exception token scan, **cold-compiles all `95` core + all-even modules** from source (all even heights $H = 2m$ via `TheoryEven/*` + `C4W6AllEvenWin`, all low-height draws $H \in \{1, 2, 3, 5\}$ `SmallDrawsAll`, `RuleAudit`, Layer 0 / odd foundation `OddOpeningGlue`, and `SixColumnsInfinite_PureCore`), and checks `CheckCore.lean`, `CheckSmallDraws.lean`, and `CheckEndpoints.lean` axioms. With `--leanchecker`, additionally runs `12` standalone `leanchecker` replays. | None (0 MiB) |
| `sources` | Downloads all `4` odd-height Release source archives (`19.45 MiB` total), unpacks all `1,782` odd `.lean` modules under `lean/`, verifies all `1,878` per-file SHA-256 digests against `certificates/modules.json`, verifies full `1,878`-node import DAG acyclicity (`3,431` local edges), and runs `scripts/scan_tokens.py` across all `1,883` Lean files (`0` forbidden, `0` `#eval`, `0` audited exceptions). Adding `--check-headers` also invokes `Lean.parseImports'` via `scripts/ReadHeaders.lean` to verify every direct import in order. | 4 ZIPs (19.45 MiB) |
| `full-even` | Cold-compiles only the `38`-module closure of `C4W6AllEvenWin` and `SixColumnsInfinite_PureCore` from Git-tracked sources and checks `CheckEndpoints.lean` (plus `leanchecker` with `--leanchecker`). | None (0 MiB) |
| `full-odd` | Materializes all `4` odd-height archives (`19.45 MiB`), cold-compiles the `1,848`-module closure (`C4W6AllOddWinUnconditional`, `H5Draw`, `RuleAudit`), and checks `CheckOddEndpoints.lean` and `CheckSmallDraws.lean`. | 4 ZIPs (19.45 MiB) |
| `full` | Runs `sources`, cold-compiles all `1,878` project modules from zero `.olean` cache in topological order, and checks `CheckAllEndpoints.lean` (including the unified `c4w6_all_positive_heights` theorem), `CheckEndpoints.lean`, `CheckOddEndpoints.lean`, `CheckSmallDraws.lean`, and `CheckCore.lean`. | 4 ZIPs (19.45 MiB) |

Each Lean run creates a fresh temporary workspace under `.replay/<mode>-*/` with its own compiled objects, per-module logs, and a machine-readable `acceptance.json`. `--jobs` limits concurrent Lean processes; each process uses all logical CPU cores visible to it (`-j <cores>`).

## Offline verification & deterministic archive packing

Download the `4` `c4w6-odd-*-source.zip` archives (and `SHA256SUMS.txt` if desired) from the `v2.1.0` Release into one local directory, then pass `--assets /path/to/dir`:

```sh
python3 scripts/verify.py core --jobs 2 --leanchecker
python3 scripts/verify.py sources --assets /path/to/dir --check-headers
python3 scripts/verify.py full --assets /path/to/dir --jobs 2 --leanchecker
```

Every archive is verified for exact byte length and SHA-256 before extraction, and every member is checked against `certificates/modules.json` before writing. Locally modified files cause an immediate error. To recreate all `4` deterministic source archives bit-for-bit from a materialized checkout (on Linux zlib matching Ubuntu 24.04), run:

```sh
python3 scripts/pack_sources.py --out _build/source-archives
```

## Companion kernel audit scripts

Two standalone Lean 4 scripts are included under `scripts/`:

- `scripts/Inspect.lean`: Given a compiled `LEAN_PATH` containing project `.olean` files, walks the raw kernel constant graph (`env.toKernelEnv.find?`) from any list of target theorem names, reporting all reachable constants, reached project modules, raw axioms, and any reachable `unsafe`/`partial` definitions without relying solely on cached axiom summaries.
- `scripts/ReadHeaders.lean`: Emits direct imports from `Lean.parseImports'`. `verify.py sources --check-headers` compares these records with `certificates/imports.json`.

## Why `v2.0.0` distributes sources only (no `.olean` cache)

In `v2.0.0`, the full uncompressed `.olean` tree shrank by **`68.5×`** relative to `v1.2.0` (`86.38 GiB` → **`1.262 GiB`**, consisting of `62.97 MiB` for all even heights and `0.953 GiB` for all `1,782` odd shards). Because `.olean` files are platform- and toolchain-specific build caches, the release continues to distribute pure sources only:

1. All **`1,878`** `.lean` sources are distributed in full (`96` in Git totaling `6.44 MiB` + `1,782` across `4` deterministic Release ZIPs totaling `19.45 MiB`).
2. GitHub Actions CI cold-compiles all **`95`** core + all-even modules (`verify.py core --leanchecker`, zero binary cache — unconditionally establishing all even heights $H = 2m$, all low draws $H \in \{1, 2, 3, 5\}$, `RuleAudit`, odd foundation, and $6 \times \infty$) and verifies all `1,878` source hashes, import DAG, Lean parser headers, and zero-exception token scan (`verify.py sources --check-headers`) on tagged releases.
3. [`receipts/v200_audit_summary.md`](../receipts/v200_audit_summary.md) and [`receipts/THEORY_V2_LEDGER.json`](../receipts/THEORY_V2_LEDGER.json) record the full `Inspect.lean` kernel traversal (`225,989` reachable constants, `unsafeOrPartial = 0`), per-track named `leanchecker -v` replays, and `0`-diff source-vs-object import audit.

## Independent solver tools and manuscripts

See [`tools/README.md`](../tools/README.md) for compiling `tools/independent_solver/c4wdl.c`, `c4wdl2.c`, and the historical C++ tools (`zlib1g-dev` required).

The `paper/` directory ships the Version 2 English (50 pages) and Chinese (40 pages) PDFs and single-file LaTeX sources (`paper/en/six_columns_complete_en.*` and `paper/zh/six_columns_complete_zh.*`), documenting the `v2.0.0` pure-theory formalization. To verify their pinned SHA-256 digests, metadata, page counts, and extracted text:

```sh
sudo apt-get install poppler-utils
python3 scripts/build_paper.py --out _build/paper
```

## Historical releases

- `v2.0.0`: Pure-theory rewrite (`1,878` modules, `68.5×` smaller `.olean`, `0` token exceptions; `v2.1.0` adds the matching Version 2 bilingual manuscripts with all Lean sources and archives unchanged).
- `v1.2.0` / `v1.1.0` / `v1.0.0`: Original `42,994`-module complete positive-height formalization and first-edition bilingual complete manuscripts (`v1.2.0` remains archived for exact reproduction of the first-edition manuscript citations).
- `v0.1.1` / `v0.1.0`: Earlier even-height-only formalization and bilingual even-height manuscripts.

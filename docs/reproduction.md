# Reproducing the v1.2.0 sources

Use Git, Python 3.11 or later, and the Lean 4 toolchain selected by `lean/lean-toolchain`: `leanprover/lean4:v4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`). This project has **zero external Lean package dependencies** (`lean/lake-manifest.json` lists `"packages": []`, no Mathlib download required).

```sh
git clone --branch v1.2.0 https://github.com/wugang6812/six-column-connect-four.git
cd six-column-connect-four
python3 scripts/verify.py core --jobs 2 --leanchecker
python3 scripts/verify.py sources
```

## Verifier changes since v1.0.0

The 16 source archives and the checked-in Lean modules are identical to those in `v1.0.0`. In `v1.0.0`, `full-even` selects 14,018 modules (the 14,017-module even endpoint closure plus the infinite strip). This checkout also includes 186 W12 shards and five tracked modules outside that closure, restoring the complete 14,209-module inventory. Both versions of `full` include all 42,994 modules.

In the original verifier, `ReviewAuditH4` in `core`, `CheckCore` in `h6`, and `CheckCore` and `ReviewAudit` in `full-even` and `full` were checked for successful elaboration only. This checkout also validates their printed axiom lists. The original release workflow verified the declared graph. In this checkout, `python3 scripts/verify.py sources --check-headers` additionally uses the pinned Lean parser to compare every direct project import in order. The plain `sources` command remains Python-only.

## What each verification mode establishes in this checkout

Each row describes a separate verification mode.

| Command | Work performed on your machine | Release download? |
| --- | --- | --- |
| `core` | Verifies SHA-256 of all 174 Git-tracked modules, runs token scan, **cold-compiles all 149 zero-shard core modules** from source (Layer 0 theory/checkers, `H ∈ {1, 2, 3, 5}` complete draws `SmallDrawsAll`, `RuleAudit`, `H = 4` forced White win, `OpeningGlue`, core odd-height theory/soundness modules, `SixColumnsInfinite_PureCore`, and all W10–W14/MidCut/Packed checkers), and checks `CheckCore.lean`, `CheckSmallDraws.lean`, and `ReviewAuditH4.lean` axioms. | None (0 MB) |
| `sources` | Downloads all 16 Release source archives (161.57 MB total: 7 even + 9 odd), unpacks all 42,820 shard `.lean` files under `lean/`, verifies all 42,994 per-file SHA-256 hashes against `certificates/modules.json`, verifies full 42,994-node import DAG acyclicity against `certificates/imports.json`, and runs `scripts/scan_tokens.py` across all 43,001 Lean files. Does **not** run Lean on the shard files. | 16 ZIPs (161.57 MB) |
| `h6` | Downloads `c4w6-h6-source.zip` (1.12 MB, 97 files), verifies hashes and tokens, **cold-compiles 247 modules** (all 149 core + all 98 `Generated.W6x6Z` modules), and checks `ReviewAudit.lean`, `CheckSmallDraws.lean`, and `CheckCore.lean`. Peak RAM per `W6x6Z` shard is ~2.5–3 GiB; 8+ GiB RAM recommended (use `--jobs 1` on tight-memory machines). | 1 ZIP (1.12 MB) |
| `full-even` | Materializes the 7 even-height source archives (37.15 MB), **cold-compiles the 14,209-module even and `6 × ∞` inventory** from source with zero binary cache, and runs `CheckEndpoints.lean`, `CheckCore.lean`, and `ReviewAudit.lean`. | 7 ZIPs (37.15 MB) |
| `full-odd` | Materializes the 9 odd-height source archives (124.42 MB), **cold-compiles 28,796 modules, comprising the 28,768-module unconditional odd closure, 25 draw and rule modules, and `Empty6x2Refutation`, `SpecSanity` and `TheoremSWComplete`** from source, and runs `CheckOddEndpoints.lean` and `CheckSmallDraws.lean`. | 9 ZIPs (124.42 MB) |
| `full` | Runs `sources`, **cold-compiles all 42,994 project modules** from source in topological order with zero binary cache, and runs `CheckAllEndpoints.lean` (including the unified `c4w6_all_positive_heights` theorem), `CheckEndpoints.lean`, `CheckOddEndpoints.lean`, `CheckSmallDraws.lean`, `CheckCore.lean`, and `ReviewAudit.lean`. | 16 ZIPs (161.57 MB) |

Adding `--leanchecker` to any build mode additionally invokes the official standalone `leanchecker` binary bundled with Lean `4.34.0-rc2` on selected modules of that mode. The core check runs 11 targets with this flag. Their imports remain trusted. Neither a lexical scan nor a targeted replay is a fresh replay of every declaration.

Each Lean run creates a fresh temporary workspace under `.replay/<mode>-*/` with its own compiled objects, per-module logs, and a machine-readable `acceptance.json`. `--jobs` limits concurrent Lean processes; each process uses all logical CPU cores visible to it (`-j <cores>`).

## Offline verification

Download the 16 `c4w6-*-source.zip` archives (and `SHA256SUMS.txt` if desired) from the tagged Release into one local directory, then pass `--assets /path/to/dir`:

```sh
python3 scripts/verify.py core --jobs 2 --leanchecker
python3 scripts/verify.py sources --assets /path/to/dir
python3 scripts/verify.py h6 --assets /path/to/dir --jobs 2
python3 scripts/verify.py full --assets /path/to/dir --jobs 2
```

Every archive is verified for exact byte length and SHA-256 before extraction, and every member is checked against `certificates/modules.json` before writing. Locally modified files cause an immediate error. To recreate all 16 deterministic source archives bit-for-bit from a materialized checkout (on Linux zlib matching Ubuntu 24.04), run:

```sh
python3 scripts/pack_sources.py --out _build/source-archives
```

## Companion kernel audit scripts

Two standalone Lean 4 scripts are included under `scripts/`:

- `scripts/Inspect.lean`: Given a compiled `LEAN_PATH` containing project `.olean` files, walks the raw kernel constant graph (`env.toKernelEnv.find?`) from any list of target theorem names, reporting all reachable constants, reached project modules, raw axioms, and any reachable `unsafe`/`partial` definitions without relying solely on cached axiom summaries.
- `scripts/ReadHeaders.lean` emits direct imports from `Lean.parseImports'`. The verifier compares these records with `certificates/imports.json` when `--check-headers` is requested. Comparing object imports requires separate output from `Inspect.lean`.

## Why `v1.2.0` distributes sources only (no `.olean` cache)

The historical even object tree contains 14,205 modules (12,887,192,136 bytes, 12.00 GiB). Its direct local import sets differ from the patched inventory for 493 modules. The historical odd tree contains 28,768 modules (79,866,762,192 bytes, 74.38 GiB). These are separate measurements of the earlier trees. The packaged proof is distributed as source.

1. All **42,994** `.lean` sources are distributed in full (`174` in Git + `42,820` across 16 deterministic Release ZIPs totaling `161.57 MB`).
2. GitHub Actions CI cold-compiles all **149** core modules (`verify.py core --leanchecker`, zero binary cache — covering `H ∈ {1, 2, 3, 4, 5}`, `RuleAudit`, `OpeningGlue`, odd core theory, and `6 × ∞`) and verifies all `42,994` source hashes, import DAG acyclicity, and token scan (`verify.py sources`) on tagged releases.
3. [Receipts](../receipts/) include historical even logs and summaries of the cross-platform odd and small-draw audits. The odd and small-draw summaries give hashes of raw output retained separately. The [audit summary](../receipts/v100_audit_summary.md) distinguishes targeted replays from the core build.

## Independent solver tools and manuscript verification

See [`tools/README.md`](../tools/README.md) for compiling `tools/independent_solver/c4wdl.c`, `c4wdl2.c`, and the C++ certificate tools (`zlib1g-dev` required).

The [complete English paper](../paper/en/six_columns_complete_en.pdf) (42 pages) and [complete Chinese paper](../paper/zh/six_columns_complete_zh.pdf) (34 pages) are supplied as finished PDFs together with their standalone single-file LaTeX sources (`paper/en/six_columns_complete_en.tex` and `paper/zh/six_columns_complete_zh.tex`). To check the pinned SHA-256, title, byline, page count, and non-empty extracted text on all pages of both PDFs, install Poppler and run the export script (which preserves the original PDF bytes):

```sh
sudo apt-get install poppler-utils
python3 scripts/build_paper.py --out _build/paper
```

To re-typeset either manuscript locally from its single-file LaTeX source (in a clean directory, 3 passes for cross-references):

```sh
# English (pdflatex, standard TeX Live packages: mathpazo, helvet, lmtt, microtype, tikz, cleveref)
pdflatex -interaction=nonstopmode -halt-on-error paper/en/six_columns_complete_en.tex

# Chinese (xelatex, Noto Serif/Sans/Mono CJK SC + Linux Libertine O + mathpazo)
xelatex -interaction=nonstopmode -halt-on-error paper/zh/six_columns_complete_zh.tex
```

## Historical releases

Both complete manuscripts cite `v1.0.0` for the proof archive. Release `v1.1.0` added the initial Chinese complete manuscript, and `v1.2.0` adds the matching English complete manuscript, includes the LaTeX sources of both editions, and fixes one section cross-reference in §10.5 of the Chinese edition while keeping all 42,994 Lean modules and 16 certificate source archives unchanged. Release `v1.0.0` also preserves the [earlier even-height manuscripts and LaTeX sources](https://github.com/wugang6812/six-column-connect-four/tree/v1.0.0/paper). Check out that tag to typeset those editions with its original script.

The earlier bilingual manuscripts cite the original `v0.1.0` archive. Use `v0.1.1` or later to obtain the missing `PackedBindings` import. In the manuscript discussion of the H4 and H6 cold rebuild, the total of 106 includes the audit file (7 + 98 + 1).

Tagged releases `v0.1.0` (initial even-height seal) and `v0.1.1` (`CommonW8` import patch + bilingual even-height PDFs) are preserved unchanged for citation.

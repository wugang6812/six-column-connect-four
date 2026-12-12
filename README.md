# Six-Column Connect Four: All Even Heights

On a gravity Connect Four board with **six columns and any even finite height $H = 2m \ge 4$**, the **second player (White)** has a forced winning strategy. At height $H = 2$, White cannot force a win (the game is a draw).

> **Repository scope (`v0.1.1`)**: This repository collects formal Lean 4 results for six-column Connect Four across board heights. Release `v0.1.1` patches a missing `import PackedBindings` line in `W5Generated/CommonW8/Main.lean` inside `c4w6-witness34-w12-source.zip` (keeping the other 6 source archives byte-identical to `v0.1.0`) and distributes both the English (25 pp.) and Chinese (20 pp.) even-height manuscripts as release assets, sealing the complete **all-even finite-height theorem** ($H = 2m$, $m \ge 1$). Odd finite heights ($H = 7, 9, 11, \dots$) and low-height draws (`H ∈ {1, 2, 3, 5}`) will follow in `v1.0.0`.

[English paper (PDF)](paper/en/six_columns_even_win_en.pdf) · [中文论文 (PDF)](paper/zh/six_columns_even_win_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 0.1.1 and certificates](https://github.com/wugang6812/six-column-connect-four/releases/tag/v0.1.1) · [Reproduction guide](docs/reproduction.md)

## Main theorem

```lean
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))
```

- **$H = 2$ refutation**: `Empty6x2Refutation.lean` proves `¬ WWin false (emptyPos 2)` using a defensive pairing strategy for Black.
- **Base cases $H = 4, 6$**: `Generated.W6x4Z.Main` and `Generated.W6x6Z.Main` prove `WWin false (emptyPos 4)` and `WWin false (emptyPos 6)` via kernel-checked finite game trees.
- **All even heights $H = 2m \ge 8$**: `OpeningGlue.lean` uses mirror symmetry to reduce the empty board to three canonical two-ply roots (`root14`, `root22`, `root34`) and lifts `H = 8` cone membership to every `2 * m` (`m ≥ 4`). Three sealed hybrid/S-W/PureAir/MidCut/Ceiling certificate witnesses (`Generated.Witness14.win`, `Generated.Witness22.win`, `Generated.Witness34.win`) close all three roots unconditionally in the Lean 4 kernel.
- **Zero external dependencies**: `lean/lake-manifest.json` has `"packages": []` (pure Lean 4 `v4.34.0-rc2`, no Mathlib). All five finite-height endpoints depend solely on `[propext, Classical.choice, Quot.sound]`.

[Top-level theorem](lean/C4W6AllEvenWin.lean) · [Opening symmetry & cone glue](lean/OpeningGlue.lean) · [Endpoint checks](lean/CheckEndpoints.lean)

A board with a floor and no ceiling is a different game: Yamaguchi, Tanaka, and Yamaguchi (2014) already established that the ceiling-free strip of any finite width is a draw. For completeness alongside the narrower-board repositories, `lean/SixColumnsInfinite_PureCore.lean` includes a standalone, certificate-free Lean 4 proof of the six-column infinite-strip draw (`C4W6Inf.six_columns_inf_draw`, `[propext, Quot.sound]`). [2014 paper](https://doi.org/10.1007/978-3-319-09165-5_14) · [Infinite-strip file](lean/SixColumnsInfinite_PureCore.lean)

## Verify in Lean 4

With Python 3.11+ and the pinned Lean toolchain (`leanprover/lean4:v4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`) on your path, run from the repository root:

```sh
# 1. Cold-compile all 88 core modules (Layer 0 theory/checkers, H=2, H=4, opening glue, 6×∞)
#    and verify core/infinite axioms — requires ZERO Release downloads and ZERO Mathlib!
python3 scripts/verify.py core --jobs 2

# 2. Download the 7 Release source archives (35.4 MB total), verify all 14,209 Lean source
#    SHA-256 digests, check DAG acyclicity, and run the full forbidden-token scan (0 hits).
python3 scripts/verify.py sources

# 3. Optional: cold-compile H=6 (186 modules total) + ReviewAudit.lean (~8+ GiB RAM recommended)
python3 scripts/verify.py h6 --jobs 2

# 4. Optional: cold-compile the entire 14,209-module proof from source (no binary cache)
python3 scripts/verify.py full --jobs 2
```

Unlike the five-column repository, `v0.1.1` intentionally distributes **source archives only** (35.4 MB across 7 deterministic ZIPs) rather than precompiled `.olean` caches (whose uncompressed closure is ~12.3 GiB). See [Reproduction and verification levels](docs/reproduction.md) for offline usage, `--leanchecker` replay, and exact distinctions between hash verification, `core`/`h6` cold builds, `full` cold builds, and the sealed `v4.1 Review-Hardened` receipts.

## Proof inventory (`v0.1.1`, 14,209 project modules)

| Family | Location | Modules | Role |
| --- | --- | ---: | --- |
| Core theory, checkers, $H=2$, $H=4$, $6\times\infty$, top entries | Git (`lean/`) | 106 | Frozen Layer 0 (24), `W6x4Z` (7), hand-written W10–W14/MidCut/Packed checkers & `Main` entries (74), `SixColumnsInfinite_PureCore` (1) |
| `c4w6-h6-source.zip` | Release `v0.1.1` | 97 | `Generated.W6x6Z` base case ($H=6$, 64 check shards + data) |
| `c4w6-pureair-source.zip` | Release `v0.1.1` | 8,586 | Sharded PureAir (`Ceiling`, `TallCol`, `FinitePL`) certificates |
| `c4w6-swtables-source.zip` | Release `v0.1.1` | 1,059 | Sharded S–W stretch-closed strategy tables |
| `c4w6-witness14-22-source.zip` | Release `v0.1.1` | 71 | `Generated.Witness14` and `Generated.Witness22` shards |
| `c4w6-witness34-w10-source.zip` | Release `v0.1.1` | 300 | Root34 opening & C4 bridge (`W10Root`, `W10C4`) |
| `c4w6-witness34-w12-source.zip` | Release `v0.1.1` | 3,329 | Root34 Part 1 / `root168` (`W5Generated`, `W5NewSW`; `CommonW8` import patched in `v0.1.1`) |
| `c4w6-witness34-w14-source.zip` | Release `v0.1.1` | 661 | Root34 Part 2 / `pivot12` (`W13*`, `W14*`, ceiling compression) |

All 14,209 project modules pass comment/string-stripped token scanning with **0 forbidden constructs** (`sorry`, `admit`, `native_decide`, `unsafe`, `axiom`, `partial`, `opaque`, `skipKernelTC`, etc.) and **0 `#eval` commands**. Independent review receipts, `leanchecker` receipts, and independent C WDL solver checks ($H = 1\text{–}7$ and canonical roots at $H = 4, 6, 8$) are archived under [`receipts/`](receipts/).

## Citation and related work

The English and Chinese manuscripts carry the byline **GPT, Claude, and Gemini**. Original code and Lean sources are licensed under MIT; both manuscripts and their LaTeX sources use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt) · [Third-party notices](THIRD_PARTY.md)

Sibling repositories in the narrow Connect Four series:
- [Narrow Connect Four (widths 1–4)](https://github.com/wugang6812/narrow-connect-four)
- [Five-Column Connect Four (all finite heights draw)](https://github.com/wugang6812/five-column-connect-four)

# Six-Column Connect Four: Complete Positive-Height Classification

On a gravity Connect Four board with **six columns and any positive finite height $H \ge 1$**, optimal play is now **unconditionally classified in the Lean 4 kernel** (`v4.34.0-rc2`, zero external packages, zero Mathlib, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

| Board height $H$ | Optimal outcome | Unconditional Lean 4 theorem |
| --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **Strict draw** ($\neg\mathrm{BWin} \wedge \neg\mathrm{WWin}$) | `SmallDrawsAll` (`H5Draw.lean`) |
| Even $H = 2m \ge 4$ | **Second player (White) wins** | `PairLeaf180.AllEven.c4w6_all_even_characterization` (`C4W6AllEvenWin.lean`) |
| Odd $H = 2m + 1 \ge 7$ | **First player (Black) wins** | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional` (`C4W6AllOddWinUnconditional.lean`) |
| $6 \times \infty$ (no ceiling) | **Draw** (literature result, included for completeness) | `C4W6Inf.six_columns_inf_draw` (`SixColumnsInfinite_PureCore.lean`) |

**[A Complete Classification of Six-Column Connect Four (English PDF)](paper/en/six_columns_complete_en.pdf)** · 42 pages ([LaTeX source](paper/en/six_columns_complete_en.tex)) · **[中文版 PDF](paper/zh/six_columns_complete_zh.pdf)** · 34 pages ([LaTeX source](paper/zh/six_columns_complete_zh.tex)), December 12, 2026

Both editions cover the low-height draws and the winning strategies at even and odd heights. Appendix C maps the results to Lean declarations. Start with [CheckAllEndpoints.lean](lean/CheckAllEndpoints.lean) for the formal statements.

In `v1.2.0`, the English complete manuscript and the single-file LaTeX sources of both editions are added alongside a minor section cross-reference fix in the Chinese manuscript (`§10.5 → §10.3`). All 42,994 Lean modules and 16 certificate source archives are unchanged from `v1.0.0` and `v1.1.0`. The earlier even-height papers and their LaTeX sources remain preserved at [v1.0.0](https://github.com/wugang6812/six-column-connect-four/tree/v1.0.0/paper).

[Version 1.2.0 and certificates](https://github.com/wugang6812/six-column-connect-four/releases/tag/v1.2.0) · [Reproduction guide](docs/reproduction.md) · [中文说明](README.zh-CN.md) · [CI history](https://github.com/wugang6812/six-column-connect-four/actions/workflows/check.yml) · [v1.1.0 CI](https://github.com/wugang6812/six-column-connect-four/actions/runs/48990840782) · [v1.0.0 CI](https://github.com/wugang6812/six-column-connect-four/actions/runs/48977407635) · [v0.1.1 CI](https://github.com/wugang6812/six-column-connect-four/actions/runs/48969664994)

## Main theorems

All finite-height theorems use the same physical six-column board (`PairLeaf180.SW.Pos`, `false` = Black moves first, `true` = White moves second, full board without four-in-a-row is a draw; verified in [`lean/RuleAudit.lean`](lean/RuleAudit.lean)):

```lean
-- 1. All low-height draws (H ∈ {1, 2, 3, 5}, cold-compiled in CI):
theorem SmallDrawsAll :
    ((¬ BWin false (emptyPos 1)) ∧ (¬ WWin false (emptyPos 1))) ∧
    ((¬ BWin false (emptyPos 2)) ∧ (¬ WWin false (emptyPos 2))) ∧
    ((¬ BWin false (emptyPos 3)) ∧ (¬ WWin false (emptyPos 3))) ∧
    ((¬ BWin false (emptyPos 5)) ∧ (¬ WWin false (emptyPos 5)))

-- 2. All even heights (H = 2m):
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))

-- 3. All odd heights (H = 2m + 1, unconditional):
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m
```

- **Low heights $H \in \{1, 2, 3, 5\}$ (draws)**: [`LowDraw.lean`](lean/LowDraw.lean), [`SmallHeights.lean`](lean/SmallHeights.lean), [`DefendH5.lean`](lean/DefendH5.lean), and the 22-module pruned DAG defense [`H5Draw.lean`](lean/H5Draw.lean) establish both `¬ BWin` and `¬ WWin` on the exact same empty position (`Landing.sameEmpty`). CI checks the assembly lemma `CheckSmallDraws.c4w6_all_positive_heights_of_even_and_odd` with the even and odd wins as hypotheses. `CheckAllEndpoints.c4w6_all_positive_heights` uses the unconditional wins in the full build.
- **Even heights $H = 2m \ge 4$ (White wins)**: `Generated.W6x4Z.Main` ($H=4$), `Generated.W6x6Z.Main` ($H=6$), and `OpeningGlue.lean` plus three sealed hybrid/S–W/PureAir/MidCut/Ceiling witnesses (`Witness14`, `Witness22`, `Witness34`) close all even heights $H = 2m \ge 8$.
- **Odd heights $H = 2m + 1 \ge 7$ (Black wins)**: `OddOpeningGlue.lean`, `OddMasterConditional.lean`, `Witness233Final.lean`, `Assembly82.lean` (82/97 Family B representatives), and `Round3` controllers (15/97 Family B representatives) discharge `PinpointLeaves` unconditionally in [`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean).
- **Kernel audits.** The pinned Lean distribution needs no external packages. The three finite classification endpoints above use only `[propext, Classical.choice, Quot.sound]`. A separate traversal of the four odd endpoints reached 910,966 kernel constants with no reachable unsafe or partial definitions. See the [scope of the historical audits](receipts/v100_audit_summary.md).

[All-even entry](lean/C4W6AllEvenWin.lean) · [All-odd unconditional entry](lean/C4W6AllOddWinUnconditional.lean) · [Low-height draws](lean/H5Draw.lean) · [Rule equivalence](lean/RuleAudit.lean) · [Unified endpoint check](lean/CheckAllEndpoints.lean)

A board with a floor and no ceiling is a different game: Yamaguchi, Tanaka, and Yamaguchi (2014) already established that the ceiling-free strip of any finite width is a draw. For completeness alongside the narrower-board repositories, [`lean/SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean) includes a standalone, certificate-free Lean 4 proof of the six-column infinite-strip draw (`C4W6Inf.six_columns_inf_draw`, `[propext, Quot.sound]`). [2014 paper](https://doi.org/10.1007/978-3-319-09165-5_14)

## Verify in Lean 4

With Python 3.11+ and the pinned Lean toolchain (`leanprover/lean4:v4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`) on your path, run from the repository root:

```sh
# 1. Cold-compile all 149 core modules (Layer 0 theory, H=1, 2, 3, 4, 5 complete proofs,
#    RuleAudit, OpeningGlue, odd core theory, 6×∞) + 11 targeted leanchecker replays. No release download.
python3 scripts/verify.py core --jobs 2 --leanchecker

# 2. Download all 16 Release source archives (161.57 MB total), verify all 42,994 Lean source
#    SHA-256 digests, check 42,994-node DAG acyclicity, and run the lexical scan.
python3 scripts/verify.py sources

# 3. Optional: cold-compile H=6 alongside core (247 modules total; ~8+ GiB RAM recommended)
python3 scripts/verify.py h6 --jobs 2

# 4. Optional: full cold builds from source (no binary cache; large RAM & CPU-hours)
python3 scripts/verify.py full-even --jobs 2   # 14,209 modules (all even + 6×∞)
python3 scripts/verify.py full-odd  --jobs 2   # 28,796 modules including draws and their prerequisites
python3 scripts/verify.py full      --jobs 2   # all 42,994 modules (complete positive-height proof)
```

The 16 deterministic source archives total 161,571,836 bytes (154.09 MiB). Historical object trees measured 12.00 GiB for even heights and 74.38 GiB for odd heights. The release distributes source files. See [reproduction](docs/reproduction.md) for offline commands and the differences between this checkout and the original tag. The `v1.0.0` version of `full-even` selected 14,018 modules.

## Proof inventory (`v1.2.0`, 42,994 unique project modules)

| Family | Location | Modules | Role |
| --- | --- | ---: | --- |
| Core theory, checkers, $H\in\{1,2,3,4,5\}$, `RuleAudit`, $6\times\infty$, top entries | Git (`lean/`) | 174 | 106 even core/entries + 43 odd core/entries + 25 `SmallDrawsAll`/`RuleAudit` modules (149 cold-compiled in CI `verify.py core`) |
| 7 even-height source archives (`c4w6-h6` .. `c4w6-witness34-w14`) | Release `v1.2.0` | 14,103 | $H=6$ (97), `PureAir` (8,586), `SWTables` (1,059), `Witness14/22` (71), `Witness34` W10/W12/W14 (4,290); 37.15 MB total |
| `c4w6-odd-base-source.zip` | Release `v1.2.0` | 150 | Finite odd bases (`H=7`, `222 H=9`) and `W7Core` helpers |
| `c4w6-odd-other-roots-source.zip` | Release `v1.2.0` | 690 | Odd canonical opening roots `212`, `244`, `252`, `263`, and `233Exits` |
| `c4w6-odd-222-source.zip` | Release `v1.2.0` | 2,028 | Odd root `222` witness shards and shared blocks |
| `c4w6-odd-233-core-source.zip` | Release `v1.2.0` | 320 | Odd root `233` core & center framework modules |
| `c4w6-odd-233-prefix-side-source.zip` | Release `v1.2.0` | 1,191 | Odd root `233` prefix and side-branch witnesses |
| `c4w6-odd-pinpoint-exits-source.zip` | Release `v1.2.0` | 16,014 | Pinpoint `Exit1`, `Exit5`, and `Exit6` roof proof shards |
| `c4w6-odd-pinpoint-familyb-source.zip` | Release `v1.2.0` | 3,494 | Family B production leaves and `Assembly82` dependencies |
| `c4w6-odd-astra-core-source.zip` | Release `v1.2.0` | 1,921 | Family B strict-D / bounds / watched-check core proofs |
| `c4w6-odd-astra-round3-source.zip` | Release `v1.2.0` | 2,909 | Round 3 controllers closing the final 15/97 Family B representatives |

The release scan covered 42,994 project modules and seven audit scripts. It reported no `#eval` or other forbidden matches after one SHA-256-pinned exception. The elaboration helper `partial def lbCollect` in `Witness233Core/FamilyBD0LowBand.lean` and its recursive implementation were absent from the four audited odd endpoint dependency lists. The scanner is a lexical check. See the [audit summary](receipts/v100_audit_summary.md) for the independent kernel checks.

## Citation and related work

The complete manuscripts carry the byline **GPT, Claude, and Gemini**. Original code and Lean sources are licensed under MIT. The manuscripts and their LaTeX sources use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt) · [Third-party notices](THIRD_PARTY.md)

Sibling repositories in the narrow Connect Four series:
- [Narrow Connect Four (widths 1–4)](https://github.com/wugang6812/narrow-connect-four)
- [Five-Column Connect Four (all finite heights draw)](https://github.com/wugang6812/five-column-connect-four)

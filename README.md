# Six-Column Connect Four: Complete Positive-Height Classification

On a gravity Connect Four board with **six columns and any positive finite height $H \ge 1$**, optimal play is **unconditionally classified in the Lean 4 kernel** (`v4.34.0-rc2`, zero external packages, zero Mathlib, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

| Board height $H$ | Optimal outcome | Unconditional Lean 4 theorem |
| --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **Strict draw** ($\neg\mathrm{BWin} \wedge \neg\mathrm{WWin}$) | `SmallDrawsAll` ([`H5Draw.lean`](lean/H5Draw.lean)) |
| Even $H = 2m \ge 4$ | **Second player (White) wins** | `PairLeaf180.AllEven.c4w6_all_even_characterization` ([`C4W6AllEvenWin.lean`](lean/C4W6AllEvenWin.lean)) |
| Odd $H = 2m + 1 \ge 7$ | **First player (Black) wins** | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional` ([`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean)) |
| $6 \times \infty$ (no ceiling) | **Draw** (literature result, included for completeness) | `C4W6Inf.six_columns_inf_draw` ([`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean)) |

## What's new in `v3.0.0` (Analytic Leaf & Engine Compression)

`v3.0.0` upgrades the odd-height pure-theory proof engines with a unified symbolic analytic leaf theorem (**`ZShadeL6.lean`**: multi-height Frozen-Poison + Tempo-Paired column-flipping closure across `hRep ∈ {7, 9, 11, 13}`) and zero-overhead `pairLeaf` / `splitLeaf` / 2-level single-exception edge inlining across all odd-height book and wire engines (`SameBook`, `FlexBook`, `WFourBook`, `LineBook`, `FiniteBook`, `BudNine`, `TallLine`, `WallBook`, `SpineBook`, `AWire`, `AWAWire`, `DWire`, `LDWire`). Every one of the **`96` Git-tracked modules** (including 100% of all even heights, low-height draws, `RuleAudit`, `6×∞`, and `C4W6AllOddWinUnconditional.lean`) and **every public theorem signature** remain **byte-for-byte unchanged**:

| Metric | `v1.2.0` | `v2.0.0` / `v2.1.0` | `v3.0.0` | Reduction (`v2.1.0 → v3.0.0` / `v1.2.0 → v3.0.0`) |
| --- | ---: | ---: | ---: | ---: |
| Total unique project Lean modules | 42,994 | 1,878 | **1,577** | `1.19×` / **`27.3×`** |
| Odd-height unique stored rows (`*Data.lean`) | — | 1,291,273 (`85` tables) | **213,326** (`84` tables) | **`6.05×`** (`-83.5%`) |
| Odd-height raw Lean source | — | 118.40 MiB | **23.79 MiB** | **`4.98×`** |
| Release source archives | 16 ZIPs (`154.09 MiB`) | 4 ZIPs (`19.45 MiB`, `1,782` files) | **4 ZIPs (`4.84 MiB`, `1,481` files)** | **`4.02×`** / **`31.9×`** |
| All-even proof (`6 × 2m`, all $m \ge 1$) | 14,006 mods (`12.00 GiB` `.olean`) | **28 `TheoryEven/*` + 1 entry (`62.97 MiB` `.olean`, 100% in Git & CI)** | **Unchanged (`62.97 MiB` `.olean`)** | **`483×` mods / `195×` `.olean`** |
| Combined `.olean` tree (all $H \ge 1 + 6\times\infty$) | 86.38 GiB | 1.262 GiB | **1.108 GiB** (`0.799 GiB` odd) | `1.14×` / **`78.0×`** |
| Reachable kernel constants (`Inspect.lean`) | 910,966 (odd only) | 225,989 (all 7 endpoints) | **79,895** (all 7 endpoints) | **`2.83×`** / **`>11.4×`** |
| Lexical token-scan audited exceptions | 1 (`partial def lbCollect`) | 0 | **0** (`0` forbidden, `0` `#eval`, `0` meta) | **Zero exceptions** |

In particular, **100% of all even heights ($H = 2m$, $m \ge 1$)**, all low-height draws ($H \in \{1, 2, 3, 5\}$), `RuleAudit`, and $6 \times \infty$ live directly in Git (`95` core modules) and are **cold-compiled from scratch and verified by `leanchecker` on every GitHub Actions CI run with zero Release downloads**, while the entire odd-height proof now downloads in **`4.84 MiB`** across `4` deterministic ZIPs.

**[A Complete Classification of Six-Column Connect Four — Version 2 (English PDF)](paper/en/six_columns_complete_en.pdf)** · 50 pages ([LaTeX source](paper/en/six_columns_complete_en.tex)) · **[中文第二版 PDF](paper/zh/six_columns_complete_zh.pdf)** · 40 pages ([LaTeX source](paper/zh/six_columns_complete_zh.tex)), December 16, 2026

*Pairing, Projection and the Central Tower: a Lean 4 Proof for All Heights.* Both Version 2 manuscripts document the complete pure-theory four-track architecture (low-height draws, the 28-module symbolic even-height proof, the four odd-height tower tracks, and the kernel audit); `v3.0.0` preserves the exact four-track structure while replacing odd-height search subtrees with the analytic `ZShadeL6` leaf theorem and inlined `Book`/`Wire` engines. The first-edition (`v1.0.0`–`v1.2.0`) manuscripts remain preserved at [`v1.2.0`](https://github.com/wugang6812/six-column-connect-four/tree/v1.2.0/paper).

[Version 3.0.0 and certificates](https://github.com/wugang6812/six-column-connect-four/releases/tag/v3.0.0) · [v3.0.0 Audit Summary](receipts/v300_audit_summary.md) · [Reproduction guide](docs/reproduction.md) · [中文说明](README.zh-CN.md) · [CI history](https://github.com/wugang6812/six-column-connect-four/actions/workflows/check.yml) · [v2.1.0 archive](https://github.com/wugang6812/six-column-connect-four/releases/tag/v2.1.0) · [v1.2.0 archive](https://github.com/wugang6812/six-column-connect-four/releases/tag/v1.2.0)

## Main theorems

All finite-height theorems use the same physical six-column board (`PairLeaf180.SW.Pos`, `false` = Black moves first, `true` = White moves second, full board without four-in-a-row is a draw; verified in [`lean/RuleAudit.lean`](lean/RuleAudit.lean)):

```lean
-- 1. All low-height draws (H ∈ {1, 2, 3, 5}, cold-compiled in CI):
theorem SmallDrawsAll :
    ((¬ BWin false (emptyPos 1)) ∧ (¬ WWin false (emptyPos 1))) ∧
    ((¬ BWin false (emptyPos 2)) ∧ (¬ WWin false (emptyPos 2))) ∧
    ((¬ BWin false (emptyPos 3)) ∧ (¬ WWin false (emptyPos 3))) ∧
    ((¬ BWin false (emptyPos 5)) ∧ (¬ WWin false (emptyPos 5)))

-- 2. All even heights (H = 2m, 100% cold-compiled in CI):
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))

-- 3. All odd heights (H = 2m + 1, unconditional):
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m
```

- **Low heights $H \in \{1, 2, 3, 5\}$ (draws)**: [`LowDraw.lean`](lean/LowDraw.lean), [`SmallHeights.lean`](lean/SmallHeights.lean), [`DefendH5.lean`](lean/DefendH5.lean), and the 22-module pruned DAG defense [`H5Draw.lean`](lean/H5Draw.lean) establish both `¬ BWin` and `¬ WWin` on the exact same empty position (`Landing.sameEmpty`).
- **Even heights $H = 2m \ge 4$ (White wins)**: The 28-module `TheoryEven/` proof (`TheoryEven.Bases` for $H = 4, 6$; `TheoryEven.Climb`, `TheoryEven.Long23`, `TheoryEven.Towers`, `TheoryEven.CentreSwitch`, `TheoryEven.Projection`, `TheoryEven.Result` for all even $H = 2m \ge 8$) closes all three opening families (`03`, `11`, `23`) via symbolic active-tower inductions, delayed phase flips, timed exchanges, donor reserves, and even-cut projection in `47,123` stored rows (`50.1×` fewer rows and `483×` fewer modules than `v1.2.0`), exported at [`C4W6AllEvenWin.lean`](lean/C4W6AllEvenWin.lean).
- **Odd heights $H = 2m + 1 \ge 7$ (Black wins)**: [`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean) composes four self-contained pure-theory tracks (`Mission` for $H=7$, the five non-center roots, `S(1)`, `S(2)`, and full alternating roof; `ThirdFork`/`TowerFour`/`TailW1` for `S(3)`, `W4`, and `W1`; `TailW2` for `W2`; and `TailRight` via `DoubleSpine`/`WTripleRay`/`ALadder` for `W5` and `W6`), closing all odd $H = 2m + 1 \ge 7$ unconditionally in `1,481` odd modules (`213,326` unique rows across `84` tables, `23.79 MiB` raw / `4.84 MiB` zipped) using the symbolic `ZShadeL6` analytic leaf engine and inlined `pairLeaf`/`splitLeaf`/`1-exc` books and wires.
- **Kernel audits**: `scripts/Inspect.lean` traverses the raw kernel constant graph across all 7 unified endpoints in [`CheckAllEndpoints.lean`](lean/CheckAllEndpoints.lean), reaching `79,895` constants across `1,532` project modules with `unsafeOrPartial = 0`, `opaque = 0`, `0` source-vs-object import differences (`2,842` local edges), and raw axioms strictly `[propext, Classical.choice, Quot.sound]`. See [`receipts/v300_audit_summary.md`](receipts/v300_audit_summary.md).

[All-even entry](lean/C4W6AllEvenWin.lean) · [All-odd unconditional entry](lean/C4W6AllOddWinUnconditional.lean) · [Low-height draws](lean/H5Draw.lean) · [Rule equivalence](lean/RuleAudit.lean) · [Unified endpoint check](lean/CheckAllEndpoints.lean)

For completeness alongside the narrower-board repositories, [`lean/SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean) includes a standalone, certificate-free Lean 4 proof of the six-column ceiling-free strip draw (`C4W6Inf.six_columns_inf_draw`, `[propext, Quot.sound]`), reproducing the classical literature result of Yamaguchi, Tanaka, and Yamaguchi (2014). [2014 paper](https://doi.org/10.1007/978-3-319-09165-5_14)

## Verify in Lean 4

With Python 3.11+ and the pinned Lean toolchain (`leanprover/lean4:v4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`) on your path, run from the repository root:

```sh
# 1. Cold-compile all 95 core + all-even modules (ALL even H=2m unconditionally,
#    H=1,2,3,5 complete draws, RuleAudit, odd foundation, 6×∞) + 12 leanchecker replays.
#    Zero Release downloads required! (~6-12 min on standard multi-core machines.)
python3 scripts/verify.py core --jobs 2 --leanchecker

# 2. Download all 4 odd-height Release source archives (4.84 MiB total), verify all
#    1,577 Lean source SHA-256 digests, check 1,577-node DAG acyclicity + Lean parser
#    import headers, and run the zero-exception lexical scan across all 1,582 files.
python3 scripts/verify.py sources --check-headers

# 3. Optional: cold-compile ONLY the 38-module all-even + 6×∞ closure (zero downloads)
python3 scripts/verify.py full-even --jobs 2 --leanchecker

# 4. Optional: full cold builds from source including all 1,481 odd modules (zero cache)
python3 scripts/verify.py full-odd --jobs 2 --leanchecker  # 1,547 modules (all odd + draws + rules)
python3 scripts/verify.py full     --jobs 2 --leanchecker  # all 1,577 modules (complete H >= 1 + 6×∞)
```

## Proof inventory (`v3.0.0`, 1,577 unique project modules)

| Family | Location | Modules | Size | Role |
| --- | --- | ---: | ---: | --- |
| Core, **all even $H=2m$ (`TheoryEven/*`)**, draws $H\in\{1,2,3,5\}$, `RuleAudit`, `6×∞`, top entries | Git (`lean/`) | 96 | 6.44 MiB raw | 95 modules cold-compiled in CI (`verify.py core`) + `C4W6AllOddWinUnconditional.lean` |
| `c4w6-odd-opening-source.zip` | Release `v3.0.0` | 450 | 1.57 MiB zip | Odd $H=7$, 5 non-center roots (`212/222/244/252/263`), `S(1)`, `S(2)`, full roof, `Mission`, shared `ZShadeL6` |
| `c4w6-odd-tower-w1-w4-source.zip` | Release `v3.0.0` | 488 | 1.28 MiB zip | `S(3)` lateral exits, `W4` (`TowerFour`), `W1` (`TailW1`), `SecondAttack`, `SpineBook`, `FixedBridge` |
| `c4w6-odd-w2-source.zip` | Release `v3.0.0` | 204 | 0.55 MiB zip | `W2` high-tower exit (`TailW2.exit2_all`, all $4 \le j \le m$) |
| `c4w6-odd-w5-w6-source.zip` | Release `v3.0.0` | 339 | 1.43 MiB zip | `W5` & `W6` high-tower exits (`TailRight`, `DoubleSpine`, `WTripleRay`, `ALadder`) |

All `1,577` project modules and `5` audit scripts (`1,582` Lean files total) pass `scripts/scan_tokens.py` with **zero forbidden tokens, zero `#eval`, zero audited exceptions, and zero metaprogramming token hits**.

## Citation and related work

The manuscripts carry the byline **GPT, Claude, and Gemini**. Original code and Lean sources are licensed under MIT; manuscripts and their LaTeX sources use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt) · [Third-party notices](THIRD_PARTY.md)

Sibling repositories in the narrow Connect Four series:
- [Narrow Connect Four (widths 1–4)](https://github.com/wugang6812/narrow-connect-four)
- [Five-Column Connect Four (all finite heights draw)](https://github.com/wugang6812/five-column-connect-four)

# Version 3.0.0 Analytic Leaf & Engine Compression Audit Summary (2026-12-26)

This receipt records the complete verification boundary and compression ledger for **`v3.0.0`** of `six-column-connect-four` on Lean `4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`, `"packages": []`, zero Mathlib).

`v3.0.0` upgrades the odd-height proof engines with a unified symbolic analytic leaf theorem (**`ZShadeL6.lean`**: multi-height `hRep ∈ {7, 9, 11, 13}` Frozen-Poison and Tempo-Paired column-flipping closure) together with zero-overhead `pairLeaf` / `splitLeaf` / 2-level single-exception edge inlining across `SameBook`, `FlexBook`, `WFourBook`, `LineBook`, `FiniteBook`, `BudNine`, `TallLine`, `WallBook`, `SpineBook`, and all `Wire` engines (`AWire`, `AWAWire`, `DWire`, `LDWire`). All **`96` Git-tracked modules** (all even heights $H = 2m$, all low-height draws $H \in \{1, 2, 3, 5\}$, `RuleAudit`, `OddOpeningGlue`, `SixColumnsInfinite_PureCore`, and `C4W6AllOddWinUnconditional.lean`) and **every public theorem name and type** remain **100% byte-for-byte unchanged** from `v2.0.0` / `v2.1.0`.

## Preserved Public Theorems & Strict Standard Axioms

All finite-height theorems use the same physical six-column board (`PairLeaf180.SW.Pos`, `false` = Black moves first, `true` = White moves second, full board without four-in-a-row is a draw; verified in `RuleAudit.lean`):

| Board height $H$ | Optimal outcome | Unconditional Lean 4 theorem | Raw kernel axioms |
| --- | --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **Strict draw** (`¬ BWin ∧ ¬ WWin`) | `SmallDrawsAll` (`H5Draw.lean`) | `[propext, Classical.choice, Quot.sound]` |
| Even $H = 2m \ge 4$ | **Second player (White) wins** (`WWin ∧ ¬ BWin`) | `PairLeaf180.AllEven.c4w6_all_even_characterization` (`C4W6AllEvenWin.lean`) | `[propext, Classical.choice, Quot.sound]` |
| Odd $H = 2m + 1 \ge 7$ | **First player (Black) wins** (`BWin ∧ ¬ WWin`) | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional` (`C4W6AllOddWinUnconditional.lean`) | `[propext, Classical.choice, Quot.sound]` |
| All finite $H \ge 1$ | **Unified three-way classification** | `CheckAllEndpoints.c4w6_all_positive_heights` (`CheckAllEndpoints.lean`) | `[propext, Classical.choice, Quot.sound]` |
| $6 \times \infty$ (no ceiling) | **Draw** (certificate-free proof) | `C4W6Inf.six_columns_inf_draw` (`SixColumnsInfinite_PureCore.lean`) | `[propext, Quot.sound]` |

## Compression Scoreboard (`v1.2.0` → `v2.1.0` → `v3.0.0`)

| Metric | `v1.2.0` | `v2.0.0` / `v2.1.0` | `v3.0.0` | `v2.1.0 → v3.0.0` | `v1.2.0 → v3.0.0` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Total unique project Lean modules | `42,994` | `1,878` | **`1,577`** | `1.19×` | **`27.3×`** |
| Odd-height unique stored rows (`*Data.lean`) | — (legacy) | `1,291,273` (`85` tables) | **`213,326`** (`84` tables) | **`6.05×`** (`-83.5%`) | — |
| Odd-height raw Lean source | — | `118.40 MiB` (`271,183` lines) | **`23.79 MiB`** (`137,419` lines) | **`4.98×`** | — |
| Combined raw Lean source (all modules) | — | `124.84 MiB` (`311,766` lines) | **`30.23 MiB`** (`178,002` lines) | **`4.13×`** | — |
| Release source archives | `16` ZIPs (`154.09 MiB`) | `4` ZIPs (`19.45 MiB`, `1,782` files) | **`4` ZIPs (`4.84 MiB`, `1,481` files)** | **`4.02×`** | **`31.9×`** |
| Odd-height `.olean` object tree | `74.38 GiB` | `0.953 GiB` | **`0.799 GiB`** (`818.41 MiB`) | `1.19×` | **`93.1×`** |
| Combined `.olean` object tree | `86.38 GiB` | `1.262 GiB` | **`1.108 GiB`** (`1,134.52 MiB`) | `1.14×` | **`78.0×`** |
| Local import edges (`imports.json`) | `>100,000` | `3,431` | **`2,842`** (`0` diffs vs `.olean`) | `1.21×` | **`>35×`** |
| Project declarations / theorems (`Inspect.lean`) | — | `233,423` / `158,756` | **`87,846` / `64,814`** | **`2.66×` / `2.45×`** | — |
| Reachable kernel constants (all 7 endpoints) | `910,966` (odd only) | `225,989` | **`79,895`** (`1,532` modules) | **`2.83×`** | **`>11.4×`** |
| Lexical token-scan audited exceptions | `1` | `0` | **`0`** (`0` forbidden, `0` `#eval`, `0` meta) | Zero exceptions | Zero exceptions |

## Odd-Height Engine Compression Highlights (`1,291,273 → 213,326` Unique Rows)

| Engine Family | Tables | `v2.1.0` Rows | `v3.0.0` Rows | Reduction | Key Pure-Theory Mechanism |
| --- | ---: | ---: | ---: | ---: | --- |
| `SameBook` / `FlexBook` / `WFourBook` | 31 | `672,784` | **`50,755`** | **`13.3×`** | Unified `ZShadeL6` (`hRep ∈ {7, 9, 11, 13}`) + `splitLeaf` + 2-level `1-exc` |
| `Wire-A` / `AWA` (`APlan`, `AWAPlan`) | 2 | `103,740` | **`14,206`** | **`7.30×`** | `pairLeaf` + `splitLeaf` + 2-level `1-exc` in `AWire/ABook`, `AWAWire/AWABook` |
| Minor `Wire` tables (`XPlan`, `RDirect`, `YCloud`, `WPPlan`, `SEarly`, `SLater`, etc.) | 8 | `31,548` | **`5,368`** | **`5.88×`** | Unified `pairLeaf` / `splitLeaf` / 2-level `1-exc` |
| `Wall`, `WDepart`, `Spine`, `Rise`, `FiveTall` | 11 | `110,786` | **`19,334`** | **`5.73×`** | `TallLine` + `ZShadeL6`, `WallBook`/`SpineBook` `splitLeaf` + `1-exc` |
| `Wire-D` / `LD` (`DLower`, `DTwin`, `DMiddle`, `DAir`, `LOut`, `LAt`, `YLeave`, `YEnd`) | 8 | `104,337` | **`21,416`** | **`4.87×`** | `DWire/DBook` & `LDWire/LDBook` `pairLeaf`/`splitLeaf`/`1-exc`; `WDepartExtra` folded into `DLower` (`0` extra rows) |
| `LineBook` / `Delayed` (`2*m+9`) | 12 | `56,338` | **`18,023`** | **`3.13×`** | `ZShadeL6` + `splitLeaf` + 2-level `1-exc` |
| `FiniteBook` + `BudNine` (`Seven`, `Nine`, `RightNine`, `WFourEleven`, `Dawn`, etc.) | 10 | `209,006` | **`81,136`** | **`2.58×`** | `ZShadeL6` + monotone exclusive-node DAG pruning |
| Unchanged small tables (`Hinge`, `Forks`) | 2 | `3,088` | **`3,088`** | `1.00×` | Remapped `Hinge → Rise` indices |
| **All odd `*Data.lean` tables** | **84** | **`1,291,273`** | **`213,326`** | **`6.05×`** | **`1,077,947` stored rows eliminated** |

*(Note: `v2.1.0` had 85 tables including `WDepartExtraData` which duplicated 48,161 rows of `DLowerData` plus 444 unique rows; `v3.0.0` folds all remaining `WDepartExtra` entries into `DLower`, leaving 84 distinct odd tables.)*

## Unified Inventory (`1,577` Unique Project Modules + `5` Audit Scripts)

1. **Git-tracked (`96` project modules, `6.44 MiB` raw, `40,583` lines — byte-for-byte unchanged from `v2.1.0`)**:
   - **`95` CI cold-compiled core + all-even modules** (`certificates/core-modules.json`): `28` `TheoryEven/*` + `C4W6AllEvenWin.lean` (`3.66 MiB`, `47,123` rows, `62.97 MiB` `.olean`), `47` low-height draw & rule-audit modules, `1` `SixColumnsInfinite_PureCore`, and `18` shared Layer 0 & odd foundation modules.
   - **`1` Git-tracked odd top entry**: `C4W6AllOddWinUnconditional.lean`.
   - **`5` audit scripts**: `CheckCore.lean`, `CheckSmallDraws.lean`, `CheckEndpoints.lean`, `CheckOddEndpoints.lean`, `CheckAllEndpoints.lean`.
2. **Release `v3.0.0` odd-height source archives (`4` deterministic ZIPs, `1,481` modules, `4.84 MiB` compressed / `23.79 MiB` raw)**:
   - `c4w6-odd-opening-source.zip` (`450` modules, `1.57 MiB` zip / `7.13 MiB` raw): height-7 base, 5 non-center roots, `S(1)`, `S(2)`, full alternating roof, `Mission.goal_of_tail3`, and shared `ZShadeL6.lean`.
   - `c4w6-odd-tower-w1-w4-source.zip` (`488` modules, `1.28 MiB` zip / `5.79 MiB` raw): `S(3)` lateral exits, `W4` (`TowerFour.exit4_all`), `W1` (`TailW1.exit1_all`), `SecondAttack`, `SpineBook`, `FixedBridge`.
   - `c4w6-odd-w2-source.zip` (`204` modules, `0.55 MiB` zip / `2.61 MiB` raw): `W2` high-tower exit (`TailW2.exit2_all`, all $4 \le j \le m$).
   - `c4w6-odd-w5-w6-source.zip` (`339` modules, `1.43 MiB` zip / `8.26 MiB` raw): `W5` & `W6` high-tower exits (`TailRight.exit5_all`, `TailRight.exit6_all`) via `DoubleSpine`, `WTripleRay`, `SLadder`, `ALadder`.

## Independent Kernel Audits Performed Before Release (WSL2 x86-64 Linux, Lean `4.34.0-rc2`)

1. **Full 1,578-module unified build & standalone `leanchecker` replays**:
   - `leanchecker C4W6AllEvenWin`: **PASS** (`6.37s`)
   - `leanchecker C4W6AllOddWinUnconditional`: **PASS** (`14.81s`)
   - `leanchecker H5Draw`: **PASS** (`6.56s`)
   - `leanchecker RuleAudit`: **PASS** (`6.60s`)
   - `leanchecker SixColumnsInfinite_PureCore`: **PASS** (`6.40s`)
   - `leanchecker CheckAllEndpoints`: **PASS** (`15.42s`)
2. **Raw kernel constant-graph traversal (`scripts/Inspect.lean` on `CheckAllEndpoints`, `29.29s`)**:
   - Imported project modules: `1,578` (`1,577` project modules + `CheckAllEndpoints`), `87,846` project declarations (`64,814` theorems, `0` project `axiom`, `0` `unsafe`, `0` `opaque`; `166` compiler-generated `._unsafe_rec` auxiliaries, `0` non-`._unsafe_rec` flagged).
   - From all **7** unified endpoints (`c4w6_all_even_characterization`, `c4w6_all_odd_win_iff_unconditional`, `SmallDrawsAll`, `c4w6_all_positive_heights`, `six_columns_inf_draw`, `six_columns_inf_neither_wins`, `winForInf_empty_embeds`): **`79,895` reachable kernel constants** across **`1,532` reached project modules**, **`unsafeOrPartial = 0`**, and raw kernel axioms strictly **`[propext, Classical.choice, Quot.sound]`**.
3. **Source-vs-object import-graph identity (`scripts/ReadHeaders.lean` vs `.olean` headers)**: Across all `1,577` project modules, `2,842` local source import edges equal `2,842` local `.olean` import edges with **`0` differences**.
4. **Zero-exception lexical scan & deterministic ZIP reproduction (`scripts/verify.py sources --check-headers` + `scripts/pack_sources.py`)**: Across all `1,582` Lean files (`1,577` project modules + `5` audit scripts), **`0` forbidden constructs**, **`0` `#eval`**, **`0` audited exceptions**, **`0` metaprogramming token hits**, and bit-exact deterministic reproduction of all `4` Release ZIP SHA-256 digests.

Machine-readable breakdown: [`THEORY_V3_LEDGER.json`](THEORY_V3_LEDGER.json). Historical `v1.0.0`–`v2.1.0` receipts remain preserved in this directory.

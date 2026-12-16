# Version 2.0.0 Pure-Theory Rewrite & Kernel Audit Summary (2026-12-16)

This receipt records the full verification boundary and compression ledger for **`v2.0.0`** of `six-column-connect-four` on Lean `4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`, `"packages": []`, zero Mathlib).

`v2.0.0` replaces the entire `v1.2.0` legacy strategy-table/hybrid/PureAir/Round-3 proof trees (`42,994` modules, `86.38 GiB` of `.olean` objects, `16` Release archives) with a clean, self-contained **pure-theory rewrite** (`1,878` modules, `1.262 GiB` of `.olean` objects, `4` Release archives) while preserving the **exact public theorem names and types** across all positive finite heights $H \ge 1$ and $6 \times \infty$.

## Preserved Public Theorems & Strict Standard Axioms

All finite-height theorems use the same physical six-column board (`PairLeaf180.SW.Pos`, `false` = Black moves first, `true` = White moves second, full board without four-in-a-row is a draw; verified in `RuleAudit.lean`):

| Board height $H$ | Optimal outcome | Unconditional Lean 4 theorem | Raw kernel axioms |
| --- | --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **Strict draw** (`¬ BWin ∧ ¬ WWin`) | `SmallDrawsAll` (`H5Draw.lean`) | `[propext, Classical.choice, Quot.sound]` |
| Even $H = 2m \ge 4$ | **Second player (White) wins** (`WWin ∧ ¬ BWin`) | `PairLeaf180.AllEven.c4w6_all_even_characterization` (`C4W6AllEvenWin.lean`) | `[propext, Classical.choice, Quot.sound]` |
| Odd $H = 2m + 1 \ge 7$ | **First player (Black) wins** (`BWin ∧ ¬ WWin`) | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional` (`C4W6AllOddWinUnconditional.lean`) | `[propext, Classical.choice, Quot.sound]` |
| All finite $H \ge 1$ | **Unified three-way classification** | `CheckAllEndpoints.c4w6_all_positive_heights` (`CheckAllEndpoints.lean`) | `[propext, Classical.choice, Quot.sound]` |
| $6 \times \infty$ (no ceiling) | **Draw** (certificate-free proof) | `C4W6Inf.six_columns_inf_draw` (`SixColumnsInfinite_PureCore.lean`) | `[propext, Quot.sound]` |

## Compression Scoreboard (`v1.2.0` → `v2.0.0`)

| Metric | `v1.2.0` | `v2.0.0` | Reduction |
| --- | ---: | ---: | ---: |
| Total unique project Lean modules | `42,994` | **`1,878`** | **`22.9×`** |
| All-even proof (`6 × 2m`) modules | `14,006` | **`28` (`TheoryEven/*`) + `1` entry** | **`483×`** |
| All-even raw Lean source | `356.18 MiB` | **`3.66 MiB`** (now 100% in Git & CI!) | **`97.3×`** |
| All-even `.olean` object tree | `12.00 GiB` | **`62.97 MiB`** | **`195.2×`** |
| All-odd shard `.olean` object tree | `74.38 GiB` | **`0.953 GiB`** (`1,782` odd shards) | **`78.1×`** |
| Combined `.olean` object tree (all $H \ge 1 + 6\times\infty$) | `86.38 GiB` | **`1.262 GiB`** | **`68.5×`** |
| Release source archives | `16` ZIPs (`42,820` files, `154.09 MiB`) | **`4` ZIPs (`1,782` files, `19.45 MiB`)** | **`7.92×` size / `24.0×` files** |
| Local import edges (`imports.json`) | `>100,000` (`76,192` odd alone) | **`3,431`** (`0` source-vs-object diffs) | **`>22×`** |
| Reachable kernel constants (`Inspect.lean`) | `910,966` (odd 4 endpoints only) | **`225,989`** (ALL 7 unified endpoints) | **`>4.0×`** |
| Lexical token-scan audited exceptions | `1` (`partial def lbCollect`) | **`0`** (`0` forbidden, `0` `#eval`, `0` meta) | **Zero exceptions** |

## Unified Inventory (`1,878` Unique Project Modules + `5` Audit Scripts)

1. **Git-tracked (`96` project modules, `6.44 MiB` raw, `40,583` lines)**:
   - **`95` CI cold-compiled core + all-even modules** (`certificates/core-modules.json`):
     - `28` `TheoryEven/*` modules + `C4W6AllEvenWin.lean` (`3.66 MiB`, `47,123` stored strategy rows vs `2,361,425` in `v1.2.0` — `50.1×` row compression, closing $H = 2, 4, 6$ and all even $H = 2m \ge 8$ via symbolic active towers, delayed phase flips, timed exchanges, donor reserves, and even-cut projection).
     - `47` low-height draw & rule-audit modules (`DefendH5*`, `H5*`, `LowDraw`, `SmallHeights`, `RuleAudit`, `Empty6x2Refutation`, `SpecSanity`, `TheoremSWComplete`).
     - `1` ceiling-free strip module (`SixColumnsInfinite_PureCore`).
     - `18` shared Layer 0 & odd foundation modules (`GapTransport`, `MoveTransferBPrime`, `OddGame`, `OddOpeningGlue`, etc.).
   - **`1` Git-tracked odd top entry**: `C4W6AllOddWinUnconditional.lean`.
   - **`5` audit scripts**: `CheckCore.lean`, `CheckSmallDraws.lean`, `CheckEndpoints.lean`, `CheckOddEndpoints.lean`, `CheckAllEndpoints.lean`.
2. **Release `v2.0.0` odd-height source archives (`4` deterministic ZIPs, `1,782` modules, `19.45 MiB` compressed / `118.40 MiB` raw)**:
   - `c4w6-odd-opening-source.zip` (`522` modules, `5.59 MiB`): height-7 base, 5 non-center roots (`212`, `222`, `244`, `252`, `263`), `S(1)`, `S(2)`, full alternating roof, `Mission.goal_of_tail3`.
   - `c4w6-odd-tower-w1-w4-source.zip` (`648` modules, `7.93 MiB`): `S(3)` lateral exits, `W4` (`TowerFour.exit4_all`), `W1` (`TailW1.exit1_all`), `SecondAttack`, `SpineBook`, `FixedBridge`.
   - `c4w6-odd-w2-source.zip` (`254` modules, `2.03 MiB`): `W2` high-tower exit (`TailW2.exit2_all`, all $4 \le j \le m$).
   - `c4w6-odd-w5-w6-source.zip` (`358` modules, `3.89 MiB`): `W5` & `W6` high-tower exits (`TailRight.exit5_all`, `TailRight.exit6_all`) via `DoubleSpine`, `WTripleRay`, `SLadder`, `ALadder`.

## Independent Kernel Audits Performed Before Release

1. **Cold-built CI core (`scripts/verify.py core --leanchecker`)**: Cold-compiles all **95** Git-tracked core + all-even modules from zero `.olean` cache on every commit and release, verifies `CheckCore.lean`, `CheckSmallDraws.lean`, and `CheckEndpoints.lean`, and runs **12** standalone `leanchecker` replays (`C4W6AllEvenWin`, `TheoryEven.Result`, `TheoryEven.Bases`, `Empty6x2Refutation`, `SixColumnsInfinite_PureCore`, `RuleAudit`, `LowDraw`, `SmallHeights`, `DefendH5`, `H5Defense`, `H5Draw`, `OddOpeningGlue`).
2. **All-odd independent named `leanchecker -v` replays**: Every one of the `1,782` odd shard modules passed its individual named `leanchecker -v <Module>` replay in Lean `4.34.0-rc2` on x86-64 Linux across the four independent odd tracks, and the unified entrypoint `C4W6AllOddWinUnconditional` passed standalone `leanchecker -v C4W6AllOddWinUnconditional`.
3. **Raw kernel constant-graph traversal (`scripts/Inspect.lean` on `CheckAllEndpoints`)**:
   - Imported project modules: `1,879` (`1,878` project modules + `CheckAllEndpoints`), `233,423` project declarations (`158,756` theorems, `0` project `axiom`, `0` `unsafe`, `0` `opaque`; `134` compiler-generated `._unsafe_rec` auxiliaries).
   - From all **7** unified endpoints (`c4w6_all_even_characterization`, `c4w6_all_odd_win_iff_unconditional`, `SmallDrawsAll`, `c4w6_all_positive_heights`, `six_columns_inf_draw`, `six_columns_inf_neither_wins`, `winForInf_empty_embeds`): **`225,989` reachable kernel constants** across **`1,834` reached project modules**, **`unsafeOrPartial = 0`**, and raw kernel axioms strictly **`[propext, Classical.choice, Quot.sound]`**.
4. **Source-vs-object import-graph identity (`scripts/ReadHeaders.lean` vs `.olean` headers)**: Across all `1,878` project modules, `3,431` local source import edges equal `3,431` local `.olean` import edges with **`0` differences**.
5. **Zero-exception lexical scan (`scripts/scan_tokens.py`)**: Across all `1,883` Lean files (`1,878` project modules + `5` audit scripts), **`0` forbidden constructs**, **`0` `#eval`**, **`0` audited exceptions**, and **`0` metaprogramming token hits**.

Machine-readable breakdown: [`THEORY_V2_LEDGER.json`](THEORY_V2_LEDGER.json). Historical `v1.0.0`–`v1.2.0` receipts remain preserved in this directory.

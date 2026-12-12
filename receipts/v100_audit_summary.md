# Version 1.0.0 Verification and Audit Summary (2026-12-12)

This note records the consolidated verification boundary for **`v1.0.0`** of `six-column-connect-four` on Lean `4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`, `"packages": []`, zero Mathlib).

## Complete Positive-Height Three-Way Classification (`H >= 1`)

For each winning row the exclusion of the other side follows using `Landing.exclusive`. All finite-height theorems share the same physical six-column board (`PairLeaf180.SW.Pos`, `false` = Black to move first, `true` = White to move second, full board without four-in-a-row is a draw; `Landing.sameEmpty`, `Landing.exclusive`, `Landing.full_draw`, `Landing.legal_step`):

| Board height `H` | Optimal outcome | Kernel theorem(s) | Standard axioms |
| --- | --- | --- | --- |
| `H ∈ {1, 2, 3, 5}` | **Strict draw** (`¬ BWin ∧ ¬ WWin`) | `SmallDrawsAll` (`draw1`, `draw2`, `draw3`, `draw5_not_wwin`, `draw5`) | `[propext, Classical.choice, Quot.sound]` |
| Even `H = 2m ≥ 4` | **Second player (White) wins** (`WWin ∧ ¬ BWin`) | `PairLeaf180.AllEven.c4w6_all_even_characterization` | `[propext, Classical.choice, Quot.sound]` |
| Odd `H = 2m + 1 ≥ 7` | **First player (Black) wins** (`BWin ∧ ¬ WWin`) | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional` | `[propext, Classical.choice, Quot.sound]` |
| `6 × ∞` (no ceiling) | **Draw** (literature result, included for completeness) | `C4W6Inf.six_columns_inf_draw` | `[propext, Quot.sound]` |

## Unified Source Inventory (`42,994` unique Lean modules)

- **Even-height inventory + `6 × ∞`**: `14,209` modules (`106` Git-tracked + `14,103` across 7 deterministic Release ZIPs totaling `37.15 MB`; `W5Generated/CommonW8/Main.lean` missing `import PackedBindings` patched in `v0.1.1` and preserved in `v1.0.0`).
- **Odd-height unconditional proof closure**: `28,768` modules total, sharing **8 byte-identical Layer 0 modules** with the even proof (`AirMonotonicity`, `ClippingTheorem`, `GapTransport`, `GlobalStretch`, `MoveTransferBPrime`, `PairLeafEncoding`, `ShapeLattice`, `TightClipping`), plus `28,760` odd-only modules (`43` Git-tracked + `28,717` across 9 deterministic Release ZIPs totaling `124.42 MB`).
- **Low-height draws (`H ∈ {1, 2, 3, 5}`) & rule-equivalence audit**: `25` Git-tracked modules (`22` H5 proof modules + `LowDraw`, `SmallHeights`, `RuleAudit`), all cold-compiled by the core job. Of these 25, the 11 standalone CI targets include `RuleAudit`, `LowDraw`, `SmallHeights`, `H5Defense` and `H5Draw`. The 22-module H5 replay belongs to a separate earlier audit.
- **Total unique project modules**: `14,209 + 28,760 + 25 = 42,994` (`174` Git-tracked + `42,820` across 16 Release ZIPs totaling `161.57 MB`). All `42,994` modules form a single acyclic import DAG (`certificates/imports.json`).

## Independent Kernel Audits and Scope Boundaries

1. **Cold-compiled CI core (`scripts/verify.py core --leanchecker`)**: Cold-compiles all **149** Git-tracked core modules from zero `.olean` cache (Layer 0 theory, `H = 1, 2, 3, 4, 5` complete proofs, `RuleAudit`, `OpeningGlue`, odd core theory/checkers, `6 × ∞`), then elaborates the audit scripts and runs 11 targeted `leanchecker` invocations. The CI assembly lemma takes both wins as hypotheses. The unconditional joint theorem is checked by `full`.
2. **All-odd unconditional closure (`28,768` modules, `79.87 GB` uncompressed `.olean` tree)**:
   - All `97/97` Family B representatives (`82` in `Assembly82` + `15` in `Round3`) are closed unconditionally with zero remaining `PinpointLeaves` hypothesis.
   - An independent comparison of `scripts/ReadHeaders.lean` and object records found `0` import-graph differences across all `28,768` modules (`76,192` local source edges = `76,192` local `.olean` edges).
   - `scripts/Inspect.lean` traverses all `910,966` reachable kernel constants across `28,107` reached project modules from all 4 unconditional endpoints and confirms `unsafeOrPartial = 0` and raw axioms strictly `[propext, Classical.choice, Quot.sound]`.
   - Native Linux and Windows `lean` runs produce byte-identical audit receipts (`sha256: af2a85645198b3e14c01c81a952b871dde87fed447da19b9228d940267e99934`).
3. **Transparent token-scan exception**: Across all `42,994` project modules and `7` audit scripts (`43,001` files total), `scripts/scan_tokens.py` reports `0` `#eval` commands and `0` unverified forbidden constructs, with **one** SHA-256-locked tactic helper exception: `partial def lbCollect` in `Witness233Core/FamilyBD0LowBand.lean` (`sha256: 71315bdadf0266d666999a500954408036eb628185ad10ea1a37b8150a6a2fad`), an elaboration-time `Lean.Expr` traversal absent from the dependencies of the four inspected odd endpoints, as was its recursive helper. The scan is a lexical check. The imported odd environment contains 140 partial and two opaque project entries.
4. **Scope of the release run.** The tagged CI run compiled 149 core modules, checked all 42,994 source hashes, tested acyclicity of the declared graph and scanned the sources. The native odd and H5 logs are summarized by digest here. The historical even audit used an earlier object tree. Its local import sets differ from the corrected sources for 493 modules. No full cold build of all 42,994 modules is claimed by this receipt.

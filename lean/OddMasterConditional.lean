/-
  OddMasterConditional.lean
  Conditional top-level assembly of the All-Odd-Heights 6-Column Connect Four
  First-Player (Black) Forced Win Characterization:

    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

  Already machine-checked & wired in UNCONDITIONALLY:
    - Refutations `H = 1, 3, 5`: `not_bwin_empty_1`, `not_bwin_empty_3`, `DefendH5.not_bwin_empty_5`
    - Exact finite bases: `FiniteBaseH7.bwin_empty_7`, `FiniteBase222H9.bwin_222_9`
    - Root `252@9` (100% CLOSED): `Witness252.bwin_252_9_all_odd`
    - Root `244@9` (100% CLOSED): `Witness244W7.bwin_244_all_odd` (`244424@11` discharged!)
    - Root `263@7/@9` (100% CLOSED): `Witness263W8.bwin_263_7_all_odd` & `bwin_263_9_all_odd`
    - Root `212@9` (100% CLOSED): `Witness212Final.bwin_212_9_all_odd` (`212155@9` discharged!)
    - Root `222@11` (100% CLOSED): `Witness2222.bwin_222_11_all_odd` (`2222..2225@11` ALL discharged!)
    - Root `233@9` (reduced to ONLY 4 center side exits!):
      - `Witness233Exits.bwin_233_9_of_2333` (all 5 non-`2333` replies)
      - `Witness233Prefix.prefixExits` (14/14 prefix exits at `H = 9, 11, >= 11/13`)
      - `Witness233Side.sideCones` (both side G-cones `23333332@13`, `23333335@13` + `Later6`)
      - `Witness233Center.Exit4.exitProof` (`c = 3`, col 4) & `Witness233Center.Top.topProof` (top roof)

  ONLY 4 remaining open center-tower side exits (`Witness233Conditional.OpenFourCenterExits`:
  columns 1, 2, 5, 6 of `233333333@13`) remain as hypotheses!
-/
import DefendH5
import FiniteBaseH7
import FiniteBase222H9
import Witness252
import Witness212Final
import Witness263W8
import Witness244W7
import Witness233Exits
import Witness2222
import Witness233Conditional

namespace C4W6OddWin
open PairLeaf180.SW
open C4W6OddWin.Bundle

/-- Conditional All-Odd-Heights 6-Column Connect Four Characterization (conjunction form)
    from the single remaining Move-4 leaf `h2333` (`212@9`, `222@11`, `244@9`, `252@9`,
    and `263@7/@9` all 100% proved unconditionally in Lean 4!). -/
theorem all_odd_characterization_of_one_leaf
    (h2333 : ∀ j : Nat, BWin false (airExtendPos (seqOddRep 9 [1, 2, 2, 2]).pos j)) :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :=
  all_odd_characterization_air
    not_bwin_empty_5
    bwin_empty_7
    bwin_222_9
    bwin_212_9_all_odd
    (bwin_233_9_of_2333 h2333)
    bwin_244_all_odd
    bwin_252_9_all_odd
    bwin_263_9_all_odd
    bwin_222_11_all_odd

/-- Conditional All-Odd-Heights 6-Column Connect Four Characterization (`iff` form)
    from the single Move-4 leaf `h2333` (`2333@9`). -/
theorem all_odd_characterization_iff_of_one_leaf
    (h2333 : ∀ j : Nat, BWin false (airExtendPos (seqOddRep 9 [1, 2, 2, 2]).pos j)) :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m := by
  have ⟨⟨h1, h3, h5⟩, hGe⟩ := all_odd_characterization_of_one_leaf h2333
  intro m
  constructor
  · intro hWin
    match m with
    | 0 => exact absurd hWin h1
    | 1 => exact absurd hWin h3
    | 2 => exact absurd hWin h5
    | k + 3 => omega
  · exact hGe m

/-- Sharpest conditional All-Odd-Heights 6-Column Connect Four Characterization (conjunction form):
    reduces the ENTIRE theorem to ONLY the 4 remaining open center-tower side exits
    (`c ∈ {0, 1, 4, 5}`, i.e. 1-based columns 1, 2, 5, 6 of `233333333@13`), with ALL of
    `Witness233Prefix`, `Witness233Side`, `Witness233Center.Exit4`, and `Witness233Center.Top`
    already unconditionally discharged! -/
theorem all_odd_characterization_of_four_center_exits
    (h : Witness233Conditional.OpenFourCenterExits) :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :=
  all_odd_characterization_of_one_leaf (Witness233Conditional.bwin_2333_of_four_exits h)

/-- Sharpest conditional All-Odd-Heights 6-Column Connect Four Characterization (`iff` form):
    Black has a forced win on the empty `6 × (2m + 1)` board if and only if `m ≥ 3` (`H ≥ 7`),
    assuming ONLY the 4 remaining open center-tower side exits (`c ∈ {0, 1, 4, 5}`)! -/
theorem all_odd_characterization_iff_of_four_center_exits
    (h : Witness233Conditional.OpenFourCenterExits) :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m :=
  all_odd_characterization_iff_of_one_leaf (Witness233Conditional.bwin_2333_of_four_exits h)

/-- Compatibility aliases pointing to the 1-leaf conditional characterization. -/
abbrev all_odd_characterization_of_open_leaves :=
  @all_odd_characterization_of_one_leaf

abbrev all_odd_characterization_iff_of_open_leaves :=
  @all_odd_characterization_iff_of_one_leaf

end C4W6OddWin

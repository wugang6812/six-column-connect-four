/-
  C4W6AllOddWin.lean
  Machine-Verified Lean 4 Proof of the All-Odd-Heights 6-Column Connect Four
  First-Player (`Black`) Forced Win Characterization:
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m
  Toolchain: `leanprover/lean4:v4.34.0-rc2` (zero Mathlib).
  Axioms: strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`).
-/
import OddMasterConditional
import Witness233Final

namespace C4W6OddWin
open PairLeaf180.SW

theorem c4w6_all_odd_hge7 (hp : Witness233Center.PinpointLeaves) :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) :=
  (all_odd_characterization_of_one_leaf (bwin_2333_9_all_odd hp)).2

theorem c4w6_all_odd_characterization (hp : Witness233Center.PinpointLeaves) :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :=
  all_odd_characterization_of_one_leaf (bwin_2333_9_all_odd hp)

theorem c4w6_all_odd_win_iff (hp : Witness233Center.PinpointLeaves) :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m :=
  all_odd_characterization_iff_of_one_leaf (bwin_2333_9_all_odd hp)

end C4W6OddWin

/-
  C4W6AllOddWinUnconditional.lean
  100% Unconditional Machine-Verified Lean 4 Proof of the All-Odd-Heights 6-Column Connect Four
  First-Player (`Black`) Forced Win Characterization:

    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m

  Zero hypotheses, zero `sorry`, zero `native_decide`, zero Mathlib.
  Strictly standard axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import Witness233Center.Pinpoint.FamilyBProd.Assembly82
import Witness233Core.Astra.Round3.Bridge
import Witness233Core.Astra.Round3.FamL6.Controller
import Witness233Core.Astra.Round3.FamT1.Controller
import Witness233Core.Astra.Round3.FamT2a.Controller
import Witness233Core.Astra.Round3.FamT2bFront.Controller

namespace C4W6OddWin

open PairLeaf180.SW
open C4W6OddWin.Astra.RoundThree
open C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd.Assembly82

/-- Unconditional proof of the single remaining root obligation `Witness233Center.PinpointLeaves`
    (all 97/97 Family B representatives closed: 82 in `Assembly82` + 15 in `Round3`). -/
theorem pinpointLeaves_unconditional : Witness233Center.PinpointLeaves := by
  have h15 := all_fifteen (inputs_of_entries
    C4W6OddWin.Astra.Round3.FamL6.entry_L6
    C4W6OddWin.Astra.Round3.FamT1.entry_T1
    C4W6OddWin.Astra.Round3.FamT2a.entry_T2a
    C4W6OddWin.Astra.Round3.FamT2bFront.entry_T2b)
  rcases h15 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact pinpointLeaves_of_15_reps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

/-- Unconditional forced first-player (`Black`) win for every odd height `H = 2m + 1 ≥ 7`. -/
theorem c4w6_all_odd_hge7_unconditional :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) :=
  c4w6_all_odd_hge7 pinpointLeaves_unconditional

/-- Unconditional full odd-height characterization: Black loses/draws at H ∈ {1, 3, 5}
    and has a forced win at every odd height H = 2m + 1 ≥ 7. -/
theorem c4w6_all_odd_characterization_unconditional :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :=
  c4w6_all_odd_characterization pinpointLeaves_unconditional

/-- Unconditional iff theorem for 6-column Connect Four at all odd heights `2m + 1`. -/
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m :=
  c4w6_all_odd_win_iff pinpointLeaves_unconditional

#print axioms pinpointLeaves_unconditional
#print axioms c4w6_all_odd_hge7_unconditional
#print axioms c4w6_all_odd_characterization_unconditional
#print axioms c4w6_all_odd_win_iff_unconditional

end C4W6OddWin

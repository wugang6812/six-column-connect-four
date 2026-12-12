import C4W6AllOddWinUnconditional

/-! Strict endpoint type and axiom checks for the unconditional all-odd-heights
    six-column Connect Four proof (`H = 2m + 1`: Black wins iff `3 ≤ m`). -/

example : C4W6OddWin.Witness233Center.PinpointLeaves :=
  C4W6OddWin.pinpointLeaves_unconditional

example : ∀ m : Nat, 3 ≤ m → C4W6OddWin.BWin false (C4W6OddWin.emptyPos (2 * m + 1)) :=
  C4W6OddWin.c4w6_all_odd_hge7_unconditional

example :
    (¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 1) ∧
     ¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 3) ∧
     ¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → C4W6OddWin.BWin false (C4W6OddWin.emptyPos (2 * m + 1))) :=
  C4W6OddWin.c4w6_all_odd_characterization_unconditional

example : ∀ m : Nat, C4W6OddWin.BWin false (C4W6OddWin.emptyPos (2 * m + 1)) ↔ 3 ≤ m :=
  C4W6OddWin.c4w6_all_odd_win_iff_unconditional

#print axioms C4W6OddWin.pinpointLeaves_unconditional
#print axioms C4W6OddWin.c4w6_all_odd_hge7_unconditional
#print axioms C4W6OddWin.c4w6_all_odd_characterization_unconditional
#print axioms C4W6OddWin.c4w6_all_odd_win_iff_unconditional

import H5Draw
import Mission
import ThirdFork
import TowerFour
import LongThree
import TailW1
import TailW2
import TailRight

/-!
  C4W6AllOddWinUnconditional.lean (v2.0.0 — Pure-Theory Rewrite)
  100% Unconditional Machine-Verified Lean 4 Proof of the All-Odd-Heights
  6-Column Connect Four First-Player (`Black`) Forced Win Characterization:

    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m

  Assembles the pure-theory zero-Mathlib odd opening (`Mission`), third-level and
  fourth-file towers (`ThirdFork`, `TowerFour`, `LongThree`), and all four high-tower
  lateral exits (`TailW1`, `TailW2`, `TailRight`), together with the low-height
  non-win theorems (`H = 1, 3, 5`). Zero hypotheses, zero `sorry`, zero `native_decide`,
  zero Mathlib, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace C4W6OddWin

open PairLeaf180.SW
open C4OddTheory.Tower

private theorem threeExit1 {m : Nat} (h : 4 ≤ m) : Exit m 3 0 := by
  by_cases e : m = 4
  · subst m; exact threeNine 0 (by decide)
  exact aboveNine (d := 2) (by omega) (by decide) C4Theory.CrossThree.win233333313

private theorem threeExit5 {m : Nat} (h : 4 ≤ m) : Exit m 3 4 := by
  by_cases e : m = 4
  · subst m; exact threeNine 4 (by decide)
  exact aboveNine (d := 5) (by omega) (by decide) C4Theory.LongThree.win233333356

private theorem threeExit6 {m : Nat} (h : 4 ≤ m) : Exit m 3 5 := by
  by_cases e : m = 4
  · subst m; exact threeNine 5 (by decide)
  exact aboveNine (d := 2) (by omega) (by decide) C4Theory.LongThree.win233333363

private theorem lateral3_all (m : Nat) (h : 4 ≤ m) : C4OddTheory.Tower.Lateral (2 * m + 1) 3 := by
  intro i ne
  rcases lateralCases i ne with rfl | rfl | rfl | rfl | rfl
  · exact threeExit1 h
  · exact threeExit2 h
  · exact threeExit4 h
  · exact threeExit5 h
  · exact threeExit6 h

/-- Unconditional forced first-player (`Black`) win for every odd height `H = 2m + 1 ≥ 7`. -/
theorem c4w6_all_odd_hge7_unconditional :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) := by
  apply C4OddTheory.Mission.goal_of_tail3
  intro m hm
  rw [tail_iff m 3 hm]
  intro j hj3 hjm
  by_cases h3 : j = 3
  · subst j; exact lateral3_all m hm
  have h4 : 4 ≤ j := by omega
  intro v hv
  rcases lateralCases v hv with rfl | rfl | rfl | rfl | rfl
  · exact exit1_all m j hm h4 hjm
  · exact exit2_all m j hm h4 hjm
  · exact exit4_all m j hm hj3 hjm
  · exact exit5_all m j hm h4 hjm
  · exact exit6_all m j hm h4 hjm

/-- Unconditional full odd-height characterization: Black does not win at `H ∈ {1, 3, 5}`
    and has a forced win at every odd height `H = 2m + 1 ≥ 7`. -/
theorem c4w6_all_odd_characterization_unconditional :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :=
  ⟨⟨not_bwin_empty_1, not_bwin_empty_3, not_bwin_empty_5⟩, c4w6_all_odd_hge7_unconditional⟩

/-- Unconditional iff theorem for 6-column Connect Four at all odd heights `2m + 1`. -/
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m := by
  intro m
  constructor
  · intro hb
    match m with
    | 0 => exact False.elim (not_bwin_empty_1 hb)
    | 1 => exact False.elim (not_bwin_empty_3 hb)
    | 2 => exact False.elim (not_bwin_empty_5 hb)
    | _ + 3 => omega
  · exact c4w6_all_odd_hge7_unconditional m

#print axioms c4w6_all_odd_hge7_unconditional
#print axioms c4w6_all_odd_characterization_unconditional
#print axioms c4w6_all_odd_win_iff_unconditional

end C4W6OddWin

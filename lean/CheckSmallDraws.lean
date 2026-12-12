import H5Draw
import RuleAudit

/-! Core checks for rule-equivalence / sanity theorems, all low-height draws
    (`H ∈ {1, 2, 3, 5}`), and the unified positive-height assembly lemma.
    Compiled from source with zero Release shard archives in `verify.py core`. -/

namespace CheckSmallDraws
open PairLeaf180.SW C4W6OddWin

example : ∀ H : Nat, C4W6OddWin.emptyPos H = PairLeaf180.AllEven.emptyPos H :=
  Landing.sameEmpty

example : ∀ {p : Pos} {t : Bool}, BWin t p → ¬ WWin t p :=
  @Landing.exclusive

example : ∀ {p : Pos} {t : Bool},
    (∀ c, ¬ Free p c) → ¬ Four p false → ¬ Four p true → ¬ BWin t p ∧ ¬ WWin t p :=
  @Landing.full_draw

example : ∀ {p : Pos}, (∀ c, Stack (p.col c)) → (∀ c, (p.col c).top ≤ p.h + 1) →
    ∀ {i : Col}, Free p i → ∀ x : Bool,
      (∀ c, Stack ((play p i x).col c)) ∧
      (∀ c, ((play p i x).col c).top ≤ (play p i x).h + 1) :=
  @Landing.legal_step

example : ¬ BWin false (emptyPos 1) ∧ ¬ WWin false (emptyPos 1) := Landing.Low.draw1
example : ¬ BWin false (emptyPos 2) ∧ ¬ WWin false (emptyPos 2) := Landing.draw2
example : ¬ BWin false (emptyPos 3) ∧ ¬ WWin false (emptyPos 3) := Landing.Low.draw3
example : ¬ WWin false (emptyPos 5) := draw5_not_wwin
example : ¬ BWin false (emptyPos 5) ∧ ¬ WWin false (emptyPos 5) := draw5

example :
    ((¬ BWin false (emptyPos 1)) ∧ (¬ WWin false (emptyPos 1))) ∧
    ((¬ BWin false (emptyPos 2)) ∧ (¬ WWin false (emptyPos 2))) ∧
    ((¬ BWin false (emptyPos 3)) ∧ (¬ WWin false (emptyPos 3))) ∧
    ((¬ BWin false (emptyPos 5)) ∧ (¬ WWin false (emptyPos 5))) :=
  SmallDrawsAll

/-- Complete three-way positive-height classification assembly from the even-height
    (`2m ≥ 4`) and odd-height (`2m + 1 ≥ 7`) win theorems plus `SmallDrawsAll`. -/
theorem c4w6_all_positive_heights_of_even_and_odd
    (hEven : ∀ m : Nat, 2 ≤ m → WWin false (PairLeaf180.AllEven.emptyPos (2 * m)))
    (hOdd : ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) :
    ∀ H : Nat, 1 ≤ H →
      (H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 5 → ¬ BWin false (emptyPos H) ∧ ¬ WWin false (emptyPos H)) ∧
      (H % 2 = 0 ∧ 4 ≤ H → WWin false (emptyPos H) ∧ ¬ BWin false (emptyPos H)) ∧
      (H % 2 = 1 ∧ 7 ≤ H → BWin false (emptyPos H) ∧ ¬ WWin false (emptyPos H)) := by
  intro H _
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact SmallDrawsAll.1
    · exact SmallDrawsAll.2.1
    · exact SmallDrawsAll.2.2.1
    · exact SmallDrawsAll.2.2.2
  · rintro ⟨heven, hge⟩
    have hEq : H = 2 * (H / 2) := by omega
    have hw : WWin false (emptyPos H) := by
      rw [hEq, Landing.sameEmpty]
      exact hEven (H / 2) (by omega)
    exact ⟨hw, fun hb => Landing.exclusive hb hw⟩
  · rintro ⟨hodd, hge⟩
    have hEq : H = 2 * (H / 2) + 1 := by omega
    have hb : BWin false (emptyPos H) := by
      rw [hEq]
      exact hOdd (H / 2) (by omega)
    exact ⟨hb, Landing.exclusive hb⟩

#print axioms Landing.sameEmpty
#print axioms Landing.exclusive
#print axioms Landing.full_draw
#print axioms Landing.legal_step
#print axioms Landing.Low.draw1
#print axioms Landing.draw2
#print axioms Landing.Low.draw3
#print axioms draw5_not_wwin
#print axioms draw5
#print axioms SmallDrawsAll
#print axioms CheckSmallDraws.c4w6_all_positive_heights_of_even_and_odd

end CheckSmallDraws

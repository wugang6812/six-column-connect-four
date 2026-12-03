import Empty6x2Refutation
import Generated.W6x4Z.Main
import OpeningGlue

/-! Reviewer's audit without the H = 6 certificate (2026-12-02).
Same assembly as `C4W6AllEvenWin`, with the H = 6 base case and the three
H ≥ 8 root theorems taken as hypotheses. -/

namespace ReviewAuditH4
open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven

#check @GenH4.h4_empty_win
#print axioms GenH4.h4_empty_win

theorem review_conditional_h6
    (h6 : WWin false (emptyPos 6))
    (w14 : ∀ m : Nat, 4 ≤ m → WWin false (root14 (2 * m)))
    (w22 : ∀ m : Nat, 4 ≤ m → WWin false (root22 (2 * m)))
    (w34 : ∀ m : Nat, 4 ≤ m → WWin false (root34 (2 * m))) :
    (¬ WWin false (emptyPos 2)) ∧ (∀ m : Nat, 2 ≤ m → WWin false (emptyPos (2 * m))) := by
  refine ⟨c4w6_empty_6x2_not_wwin, fun m hm => ?_⟩
  by_cases h2 : m = 2
  · subst h2; exact GenH4.h4_empty_win
  · by_cases h3 : m = 3
    · subst h3; exact h6
    · have hm4 : 4 ≤ m := by omega
      exact opening_all_even_of_roots (by omega) (by omega) ⟨w14 m hm4, w22 m hm4, w34 m hm4⟩

#print axioms review_conditional_h6

end ReviewAuditH4

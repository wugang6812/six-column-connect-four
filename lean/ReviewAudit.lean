import Empty6x2Refutation
import Generated.W6x4Z.Main
import Generated.W6x6Z.Main
import OpeningGlue

/-! Reviewer's audit (2026-12-02).
Everything except the three H ≥ 8 root witnesses is re-checked here from source:
the H = 2 refutation, the H = 4 and H = 6 base cases, and the opening glue.
`review_conditional` repeats the assembly of `C4W6AllEvenWin` with the three
root theorems taken as hypotheses, so its axiom list shows that nothing else is assumed. -/

namespace ReviewAudit
open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven

#check @c4w6_empty_6x2_not_wwin
#check @GenH4.h4_empty_win
#check @GenH6.h6_empty_win
#check @opening_all_even_of_roots
#print axioms c4w6_empty_6x2_not_wwin
#print axioms GenH4.h4_empty_win
#print axioms GenH6.h6_empty_win
#print axioms opening_all_even_of_roots

theorem review_conditional
    (w14 : ∀ m : Nat, 4 ≤ m → WWin false (root14 (2 * m)))
    (w22 : ∀ m : Nat, 4 ≤ m → WWin false (root22 (2 * m)))
    (w34 : ∀ m : Nat, 4 ≤ m → WWin false (root34 (2 * m))) :
    (¬ WWin false (emptyPos 2)) ∧ (∀ m : Nat, 2 ≤ m → WWin false (emptyPos (2 * m))) := by
  refine ⟨c4w6_empty_6x2_not_wwin, fun m hm => ?_⟩
  by_cases h2 : m = 2
  · subst h2; exact GenH4.h4_empty_win
  · by_cases h3 : m = 3
    · subst h3; exact GenH6.h6_empty_win
    · have hm4 : 4 ≤ m := by omega
      exact opening_all_even_of_roots (by omega) (by omega) ⟨w14 m hm4, w22 m hm4, w34 m hm4⟩

#print axioms review_conditional

end ReviewAudit

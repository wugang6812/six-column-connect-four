import Empty6x2Refutation
import Generated.W6x4Z.Main
import OpeningGlue
import SixColumnsInfinite_PureCore

/-! Core endpoint type and axiom checks requiring zero Release shard archives:
    1. Finite even base cases (`H = 2` refutation and `H = 4` forced White win)
    2. Opening symmetry & cone glue (`opening_all_even_of_roots`) and conditional assembly
    3. Ceiling-free infinite strip (`6 × ∞` draw, neither player wins, finite-horizon embedding) -/

namespace CheckCore
open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven

example : ¬ WWin false (emptyPos 2) := c4w6_empty_6x2_not_wwin
example : WWin false (emptyPos 4) := GenH4.h4_empty_win
example : ∀ m : Nat, 4 ≤ m → Cone (root14 8) (root14 (2 * m)) := root14_in_cone8
example : ∀ m : Nat, 4 ≤ m → Cone (root22 8) (root22 (2 * m)) := root22_in_cone8
example : ∀ m : Nat, 4 ≤ m → Cone (root34 8) (root34 (2 * m)) := root34_in_cone8

theorem all_even_conditional_h6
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

example : C4W6Inf.IsDrawInf C4W6Inf.emptyBoard6 := C4W6Inf.six_columns_inf_draw
example : (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.black k C4W6Inf.emptyBoard6) ∧
    (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.white k C4W6Inf.emptyBoard6) :=
  C4W6Inf.six_columns_inf_neither_wins
example : ∀ {H k : Nat} {p : C4W6Inf.Player},
    C4W6Inf.WinForInf p k C4W6Inf.emptyBoard6 → k < H → C4W6Inf.WinForFin H p k C4W6Inf.emptyBoard6 :=
  @C4W6Inf.winForInf_empty_embeds

#print axioms PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin
#print axioms PairLeaf180.AllEven.GenH4.h4_empty_win
#print axioms PairLeaf180.AllEven.opening_all_even_of_roots
#print axioms CheckCore.all_even_conditional_h6
#print axioms C4W6Inf.six_columns_inf_draw
#print axioms C4W6Inf.six_columns_inf_neither_wins
#print axioms C4W6Inf.winForInf_empty_embeds

end CheckCore

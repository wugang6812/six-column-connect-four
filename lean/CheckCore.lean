import C4W6AllEvenWin
import H5Draw
import RuleAudit
import SixColumnsInfinite_PureCore

/-! Core endpoint type and axiom checks requiring zero Release archives:
    1. Complete all-even characterization (`H = 2` refuted, every even `H = 2m ≥ 4` White wins)
    2. All low-height draws (`H ∈ {1, 2, 3, 5}`) and rule-equivalence sanity (`RuleAudit`)
    3. Ceiling-free infinite strip (`6 × ∞` draw, neither player wins, finite-horizon embedding) -/

namespace CheckCore
open PairLeaf180.SW PairLeaf180.AllEven

example : ¬ WWin false (emptyPos 2) := c4w6_empty_6x2_not_wwin
example : WWin false (emptyPos 4) := C4EvenTheory.Height4.empty_win
example : WWin false (emptyPos 6) := C4EvenTheory.Height6.empty_win
example : ∀ m : Nat, 2 ≤ m → WWin false (emptyPos (2 * m)) := c4w6_all_even_hge4
example : (¬ WWin false (emptyPos 2)) ∧ (∀ m : Nat, 2 ≤ m → WWin false (emptyPos (2 * m))) :=
  c4w6_all_even_characterization

example : C4W6Inf.IsDrawInf C4W6Inf.emptyBoard6 := C4W6Inf.six_columns_inf_draw
example : (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.black k C4W6Inf.emptyBoard6) ∧
    (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.white k C4W6Inf.emptyBoard6) :=
  C4W6Inf.six_columns_inf_neither_wins
example : ∀ {H k : Nat} {p : C4W6Inf.Player},
    C4W6Inf.WinForInf p k C4W6Inf.emptyBoard6 → k < H → C4W6Inf.WinForFin H p k C4W6Inf.emptyBoard6 :=
  @C4W6Inf.winForInf_empty_embeds

#print axioms PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin
#print axioms C4EvenTheory.Height4.empty_win
#print axioms C4EvenTheory.Height6.empty_win
#print axioms PairLeaf180.AllEven.c4w6_all_even_hge4
#print axioms PairLeaf180.AllEven.c4w6_all_even_characterization
#print axioms SmallDrawsAll
#print axioms C4W6Inf.six_columns_inf_draw
#print axioms C4W6Inf.six_columns_inf_neither_wins
#print axioms C4W6Inf.winForInf_empty_embeds

end CheckCore

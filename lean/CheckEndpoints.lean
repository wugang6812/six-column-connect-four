import C4W6AllEvenWin
import SixColumnsInfinite_PureCore

/-! Strict endpoint type and axiom checks for all even finite heights (`H = 2m`)
    and the ceiling-free infinite strip (`6 × ∞`). -/

example : ¬ PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 2) ∧
    (∀ m : Nat, 2 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos (2 * m))) :=
  PairLeaf180.AllEven.c4w6_all_even_characterization

example : ∀ m : Nat, 2 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos (2 * m)) :=
  PairLeaf180.AllEven.c4w6_all_even_hge4

example : PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 4) :=
  C4EvenTheory.Height4.empty_win

example : PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 6) :=
  C4EvenTheory.Height6.empty_win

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
#print axioms C4W6Inf.six_columns_inf_draw
#print axioms C4W6Inf.six_columns_inf_neither_wins
#print axioms C4W6Inf.winForInf_empty_embeds

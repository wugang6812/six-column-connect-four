import C4W6AllEvenWin
import SixColumnsInfinite_PureCore

/-! Strict endpoint type and axiom checks for the six-column Connect Four proofs:
    1. All even finite heights (`H = 2` refuted, `H = 2m ≥ 4` White wins)
    2. Three canonical `H = 8` roots lifted to all even `H = 2m ≥ 8`
    3. Ceiling-free infinite strip (`6 × ∞` draw and finite-horizon embedding) -/

example : ¬ PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 2) ∧
    (∀ m : Nat, 2 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos (2 * m))) :=
  PairLeaf180.AllEven.c4w6_all_even_characterization

example : ∀ m : Nat, 2 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos (2 * m)) :=
  PairLeaf180.AllEven.c4w6_all_even_hge4

example : ∀ m : Nat, 4 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.root14 (2 * m)) :=
  PairLeaf180.AllEven.Generated.Witness14.win

example : ∀ m : Nat, 4 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.root22 (2 * m)) :=
  PairLeaf180.AllEven.Generated.Witness22.win

example : ∀ m : Nat, 4 ≤ m → PairLeaf180.SW.WWin false (PairLeaf180.AllEven.root34 (2 * m)) :=
  PairLeaf180.AllEven.Generated.Witness34.win

example : C4W6Inf.IsDrawInf C4W6Inf.emptyBoard6 := C4W6Inf.six_columns_inf_draw

example : (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.black k C4W6Inf.emptyBoard6) ∧
    (¬ ∃ k, C4W6Inf.WinForInf C4W6Inf.Player.white k C4W6Inf.emptyBoard6) :=
  C4W6Inf.six_columns_inf_neither_wins

example : ∀ {H k : Nat} {p : C4W6Inf.Player},
    C4W6Inf.WinForInf p k C4W6Inf.emptyBoard6 → k < H → C4W6Inf.WinForFin H p k C4W6Inf.emptyBoard6 :=
  @C4W6Inf.winForInf_empty_embeds

#print axioms PairLeaf180.AllEven.Generated.Witness14.win
#print axioms PairLeaf180.AllEven.Generated.Witness22.win
#print axioms PairLeaf180.AllEven.Generated.Witness34.win
#print axioms PairLeaf180.AllEven.c4w6_all_even_hge4
#print axioms PairLeaf180.AllEven.c4w6_all_even_characterization
#print axioms C4W6Inf.six_columns_inf_draw
#print axioms C4W6Inf.six_columns_inf_neither_wins
#print axioms C4W6Inf.winForInf_empty_embeds

import MoveTransferBPrime
import SpecSanity

namespace PairLeaf180.AllEven

open SW

private def windowCol (start : Fin 3) (i : Slot) : Col :=
  ⟨start.val + i.val, by omega⟩

private abbrev HorizontalFour (p : Pos) (x : Bool) : Prop :=
  ∃ r : Fin 2, ∃ start : Fin 3, ∀ i : Slot,
    (p.col (windowCol start i)).read (r.val + 1) = .stone x

/-- The six horizontal windows exhaust the winning lines at height two. -/
private theorem four_iff_horizontal {p : Pos} (height : p.h = 2) (x : Bool) :
    Four p x ↔ HorizontalFour p x := by
  constructor
  · rintro ⟨cs, off, base, pat, pos, cells⟩
    have first := (cells 0).1
    have last := (cells 3).1
    rw [height] at first last
    have noUp (dy : ∀ i : Slot, off i = i.val) : False := by
      rw [dy 3] at last
      change base + 3 ≤ 2 at last
      omega
    rcases pat with ⟨_, dy⟩ | ⟨cols, flat | dy | dy⟩
    · exact (noUp dy).elim
    · have endCol := cols 3
      change (cs 3).val = (cs 0).val + 3 at endCol
      let start : Fin 3 := ⟨(cs 0).val, by have := (cs 3).isLt; omega⟩
      rw [flat 0] at first
      refine ⟨⟨base - 1, by omega⟩, start, fun i => ?_⟩
      have colEq : windowCol start i = cs i := Fin.ext (cols i).symm
      have rowEq : base - 1 + 1 = base := by omega
      simpa only [colEq, rowEq, flat i, Nat.add_zero] using (cells i).2
    · exact (noUp dy).elim
    · rw [dy 0] at first
      change base + 3 ≤ 2 at first
      omega
  · rintro ⟨r, start, stones⟩
    refine ⟨windowCol start, fun _ => 0, r.val + 1,
      .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩, by omega, fun i => ?_⟩
    exact ⟨by change r.val + 1 ≤ p.h; omega, stones i⟩

private def middleCol (k : Fin 2) : Col := ⟨2 + k.val, by omega⟩

private abbrev Blocked (p : Pos) : Prop :=
  ∃ k : Fin 2, p.h < (p.col (middleCol k)).top ∧
    ∀ r : Fin 2, (p.col (middleCol k)).read (r.val + 1) = .stone false

private theorem blocked_after {p : Pos} {c : Col} {x : Bool}
    (block : Blocked p) (free : Free p c) : Blocked (play p c x) := by
  obtain ⟨k, full, black⟩ := block
  have ne : middleCol k ≠ c := by
    rintro rfl
    exact Nat.not_le_of_lt full free
  exact ⟨k, by simpa only [play, ite_eq_right ne] using And.intro full black⟩

/-- A full Black central column meets every horizontal window on both rows. -/
private theorem blocked_excludes_win {turn : Bool} {p : Pos} (win : WWin turn p) :
    p.h = 2 → Blocked p → False := by
  induction win with
  | terminal white _ =>
    intro height ⟨k, _, black⟩
    obtain ⟨r, start, stones⟩ := (four_iff_horizontal height true).mp white
    have covers : ∀ (a : Fin 3) (j : Fin 2), ∃ i : Slot, windowCol a i = middleCol j := by decide
    obtain ⟨i, eq⟩ := covers start k
    have stone := stones i
    rw [eq, black r] at stone
    contradiction
  | black live _ ih =>
    intro height block
    obtain ⟨c, free⟩ := live.2.2
    exact ih c free height (blocked_after block free)
  | white _ _ free _ ih =>
    exact fun height block => ih height (blocked_after block free)

/-- Unresolved leaves count for White. Black first tries to fill column 2 or 3.
    If White caps both, Black takes column 1 and threatens a four at 0 and 4. -/
private def possible : Nat → Bool → Pos → Bool
  | 0, _, _ => true
  | n + 1, turn, p =>
    if Blocked p then false
    else if HorizontalFour p false then false
    else if HorizontalFour p true then true
    else if turn then
      decide (∃ c, (p.col c).top ≤ p.h ∧ possible n false (play p c true) = true)
    else
      [2, 3, 1, 4, 0, 5].all fun c =>
        decide ((p.col c).top ≤ p.h → possible n true (play p c false) = true)

private theorem possible_of_wwin (n : Nat) {p : Pos} {turn : Bool}
    (height : p.h = 2) (win : WWin turn p) : possible n turn p = true := by
  induction n generalizing p turn with
  | zero => rfl
  | succ n ih =>
    have noBlock := blocked_excludes_win win height
    have noBlack (black : HorizontalFour p false) : False :=
      wwin_not_of_black_four ((four_iff_horizontal height false).mpr black) win
    rw [possible, ite_eq_right noBlock, ite_eq_right noBlack]
    split
    · rfl
    next noWhite =>
      cases win with
      | terminal white _ => exact (noWhite ((four_iff_horizontal height true).mp white)).elim
      | black _ children =>
        apply List.all_eq_true.mpr
        intro c _
        exact decide_eq_true fun free => ih height (children c free)
      | white _ c free child =>
        exact decide_eq_true ⟨c, free, ih height child⟩

theorem c4w6_empty_6x2_not_wwin : ¬ SW.WWin false (emptyPos 2) := by
  have result : possible 8 false (emptyPos 2) = false := by decide +kernel
  intro win
  exact Bool.noConfusion (result.symm.trans (possible_of_wwin 8 rfl win))

#print axioms c4w6_empty_6x2_not_wwin

end PairLeaf180.AllEven

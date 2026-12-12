import OddOpeningGlue
import Empty6x2Refutation
namespace Landing.Low
open PairLeaf180.SW
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private def windowCol (start : Fin 3) (i : Slot) : Col :=
  ⟨start.val + i.val, by omega⟩

private abbrev HorizontalFour (p : Pos) (x : Bool) : Prop :=
  ∃ r : Fin p.h, ∃ start : Fin 3, ∀ i : Slot,
    (p.col (windowCol start i)).read (r.val + 1) = .stone x

/-- Only horizontal lines survive below height four. -/
private theorem four_iff_horizontal {p : Pos} (height : p.h ≤ 3) (x : Bool) :
    Four p x ↔ HorizontalFour p x := by
  constructor
  · rintro ⟨cs, off, base, pat, pos, cells⟩
    have first := (cells 0).1
    have last := (cells 3).1

    have noUp (dy : ∀ i : Slot, off i = i.val) : False := by
      rw [dy 3] at last
      change base + 3 ≤ p.h at last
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
      change base + 3 ≤ p.h at first
      omega
  · rintro ⟨r, start, stones⟩
    refine ⟨windowCol start, fun _ => 0, r.val + 1,
      .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩, by omega, fun i => ?_⟩
    exact ⟨by change r.val + 1 ≤ p.h; omega, stones i⟩


private abbrev Covered (p : Pos) : Prop :=
  ∀ r : Fin p.h, ∀ a : Fin 3, ∃ i : Slot,
    let s := p.col (windowCol a i)
    r.val + 1 < s.top ∧ s.read (r.val + 1) = .stone false

private theorem covered_next {p : Pos} (cov : Covered p) (c : Col) (x : Bool) :
    Covered (play p c x) := by
  intro r a
  obtain ⟨i, lt, read⟩ := cov r a
  refine ⟨i, ?_⟩
  by_cases eq : windowCol a i = c
  · subst c
    simpa only [play, ite_true, putAxis, ite_eq_right (Nat.ne_of_lt lt)] using
      And.intro (Nat.lt_succ_of_lt lt) read
  · simpa only [play, ite_eq_right eq] using And.intro lt read

private theorem covered_no {p : Pos} {t : Bool} (win : WWin t p) :
    p.h ≤ 3 → Covered p → False := by
  induction win with
  | terminal white _ =>
    intro h cov
    obtain ⟨r,a,stones⟩ := (four_iff_horizontal h true).mp white
    obtain ⟨i,_,black⟩ := cov r a
    have both := stones i
    rw [black] at both
    contradiction
  | black live _ ih =>
    intro h cov
    obtain ⟨c,hc⟩ := live.2.2
    exact ih c hc h (covered_next cov c false)
  | white _ c _ _ ih =>
    exact fun h cov => ih h (covered_next cov c true)

private abbrev Done (p : Pos) : Prop := HorizontalFour p false ∨ Covered p

private theorem no_done {p : Pos} {t : Bool} (h : p.h ≤ 3) (win : WWin t p) : ¬Done p := by
  rintro (black|cover)
  · exact PairLeaf180.AllEven.wwin_not_of_black_four ((four_iff_horizontal h false).mpr black) win
  · exact covered_no win h cover

private inductive Plan where
  | stop
  | put (c : Col) (ts : List Plan)

private def valid : Nat → Pos → Plan → Bool
  | 0, _, _ => false
  | _+1, p, .stop => decide (Done p)
  | n+1, p, .put c ts =>
    let q := play p c false
    decide (¬HorizontalFour p true ∧ (p.col c).top ≤ p.h ∧
      (Done q ∨ (¬HorizontalFour q true ∧ ∀ i : Col, (q.col i).top ≤ q.h →
          valid n (play q i true) (ts.getD i.val .stop) = true)))

private theorem sound (n : Nat) {p : Pos} {t : Plan} (h : p.h ≤ 3)
    (ok : valid n p t = true) : ¬ WWin false p := by
  induction n generalizing p t with
  | zero => cases ok
  | succ n ih =>
    cases t with
    | stop => exact fun w => no_done h w (of_decide_eq_true (by simpa only [valid] using ok))
    | put c ts =>
      rw [valid] at ok
      obtain ⟨nw,f,rest⟩ := of_decide_eq_true ok
      intro w
      cases w with
      | terminal white _ => exact nw ((four_iff_horizontal h true).mp white)
      | black _ all =>
        have child := all c f
        rcases rest with d | ⟨safe,subs⟩
        · exact no_done (p := play p c false) h child d
        · cases child with
          | terminal white _ => exact safe ((four_iff_horizontal (p := play p c false) h true).mp white)
          | white _ i fr _ch => exact ih (p := play (play p c false) i true) h (subs i fr) _ch

private def plan3 : Plan := (.put 2 [(.put 2 [(.put 2 []), (.put 2 []), (.put 3 [(.put 4 [(.put 1 []), (.put 5 []), .stop, (.put 3 []), (.put 1 []), (.put 1 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 5 []), (.put 4 [])]), (.put 0 []), .stop, .stop, (.put 4 []), (.put 0 [])]), (.put 3 []), (.put 3 [])]), .stop, (.put 3 []), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 4 [(.put 4 [(.put 1 [.stop, (.put 1 []), .stop, .stop, .stop, (.put 1 [])]), (.put 1 []), .stop, .stop, .stop, (.put 0 [])]), (.put 1 []), .stop, .stop, (.put 0 [(.put 1 [.stop, (.put 1 [.stop, .stop, .stop, .stop, .stop, (.put 5 [])]), .stop, .stop, .stop, (.put 1 [])]), (.put 1 []), .stop, .stop, .stop, (.put 5 [])]), (.put 5 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 0 []), (.put 4 [])]), (.put 4 [])]), (.put 3 []), (.put 3 [])])]), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 2 [(.put 2 []), (.put 2 []), (.put 3 [(.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 5 []), (.put 4 [])]), (.put 0 []), .stop, .stop, (.put 4 []), (.put 0 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 4 [(.put 5 []), (.put 5 []), .stop, .stop, (.put 5 []), (.put 1 [(.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 5 []), (.put 4 [])]), .stop, .stop, .stop, (.put 4 []), (.put 5 [])])]), (.put 3 []), (.put 3 [])]), .stop, (.put 3 []), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 1 [(.put 4 []), .stop, .stop, .stop, (.put 5 [(.put 0 []), .stop, .stop, .stop, .stop, (.put 5 [])]), (.put 4 [])]), (.put 4 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 0 []), (.put 0 [(.put 0 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 5 [.stop, .stop, .stop, .stop, (.put 4 []), .stop])]), .stop, .stop, .stop, (.put 4 []), (.put 0 [])]), .stop, .stop, (.put 4 []), (.put 1 [(.put 0 []), .stop, .stop, .stop, (.put 4 []), (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 4 []), .stop])])]), (.put 3 []), (.put 3 [])])]), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 3 [(.put 3 [(.put 2 []), (.put 2 []), (.put 3 []), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 3 [(.put 2 []), (.put 2 []), (.put 3 []), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 1 [(.put 4 []), (.put 4 []), .stop, (.put 4 []), (.put 0 []), (.put 4 [])]), (.put 1 [(.put 4 []), (.put 4 []), (.put 4 []), (.put 4 []), (.put 0 []), (.put 4 [])]), (.put 3 [(.put 2 []), (.put 2 []), (.put 3 []), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 1 [(.put 4 []), (.put 4 []), (.put 4 []), (.put 4 []), (.put 0 []), (.put 4 [])])]), (.put 2 [(.put 2 []), (.put 2 []), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 1 [(.put 0 [.stop, (.put 4 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 4 [])]), .stop, .stop, (.put 4 []), (.put 1 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 5 [])])]), (.put 0 []), .stop, .stop, (.put 4 []), (.put 0 [])]), (.put 1 [(.put 4 [(.put 0 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 4 [.stop, .stop, .stop, .stop, (.put 5 []), (.put 4 [])])]), .stop, .stop, .stop, (.put 4 []), (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 5 []), (.put 4 [])])]), .stop, .stop, .stop, (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 5 [(.put 5 []), .stop, .stop, .stop, .stop, (.put 5 [])]), (.put 4 [])]), (.put 5 [(.put 5 []), .stop, .stop, .stop, (.put 4 []), (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 4 []), .stop])])]), .stop, .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 1 [(.put 4 []), .stop, .stop, .stop, (.put 5 [(.put 0 []), .stop, .stop, .stop, .stop, (.put 5 [])]), (.put 4 [])]), (.put 4 [])]), (.put 1 [(.put 0 []), (.put 0 [(.put 0 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 5 [.stop, .stop, .stop, .stop, (.put 4 []), .stop])]), .stop, .stop, .stop, (.put 4 []), (.put 0 [])]), .stop, .stop, (.put 4 []), (.put 1 [(.put 0 []), .stop, .stop, .stop, (.put 4 []), (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 4 []), .stop])])])]), (.put 3 []), (.put 3 [])]), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 2 [(.put 2 []), (.put 2 []), (.put 3 [(.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 4 [(.put 4 [(.put 1 [.stop, (.put 1 []), .stop, .stop, .stop, (.put 1 [])]), (.put 1 []), .stop, .stop, .stop, (.put 0 [])]), (.put 1 []), .stop, .stop, (.put 0 [(.put 1 [.stop, (.put 1 [.stop, .stop, .stop, .stop, .stop, (.put 5 [])]), .stop, .stop, .stop, (.put 1 [])]), (.put 1 []), .stop, .stop, .stop, (.put 5 [])]), (.put 5 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 1 [(.put 4 []), .stop, .stop, .stop, (.put 5 [(.put 0 []), .stop, .stop, .stop, .stop, (.put 5 [])]), (.put 4 [])]), (.put 4 [])]), (.put 3 []), (.put 3 [])]), .stop, (.put 3 []), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 0 [(.put 1 []), (.put 4 [(.put 0 []), (.put 1 []), .stop, .stop, .stop, (.put 0 [(.put 1 []), (.put 1 []), .stop, .stop, .stop, (.put 1 [])])]), .stop, .stop, (.put 1 []), (.put 1 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 0 [(.put 1 []), (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 0 []), (.put 4 [])]), .stop, .stop, (.put 1 []), (.put 1 [])]), (.put 3 []), (.put 3 [])])]), (.put 2 []), (.put 2 []), (.put 2 [])]), (.put 2 [(.put 2 []), (.put 2 []), (.put 3 [(.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 0 []), (.put 4 [])]), (.put 4 [])]), (.put 3 []), (.put 3 [])]), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 1 [(.put 0 []), (.put 0 [(.put 0 [.stop, .stop, .stop, .stop, (.put 4 []), (.put 5 [.stop, .stop, .stop, .stop, (.put 4 []), .stop])]), .stop, .stop, .stop, (.put 4 []), (.put 0 [])]), .stop, .stop, (.put 4 []), (.put 1 [(.put 0 []), .stop, .stop, .stop, (.put 4 []), (.put 4 [(.put 4 []), .stop, .stop, .stop, (.put 4 []), .stop])])]), (.put 3 []), (.put 3 [])]), .stop, (.put 3 []), (.put 3 [(.put 3 []), (.put 3 []), .stop, (.put 0 [(.put 1 []), (.put 1 [(.put 4 []), (.put 4 []), .stop, .stop, (.put 0 []), (.put 4 [])]), .stop, .stop, (.put 1 []), (.put 1 [])]), (.put 3 []), (.put 3 [])]), (.put 1 [(.put 4 []), (.put 4 []), .stop, (.put 3 []), (.put 0 []), (.put 4 [])])]), (.put 2 []), (.put 2 []), (.put 2 [])])])

open C4W6OddWin
theorem draw1 : ¬ BWin false (emptyPos 1) ∧ ¬ WWin false (emptyPos 1) :=
  ⟨not_bwin_empty_of_h_le_3 (by decide),
   sound 1 (t := .put 2 []) (by decide) (by decide +kernel)⟩

theorem draw3 : ¬ BWin false (emptyPos 3) ∧ ¬ WWin false (emptyPos 3) :=
  ⟨not_bwin_empty_of_h_le_3 (by decide),
   sound 10 (t := plan3) (by decide) (by decide +kernel)⟩
end Landing.Low

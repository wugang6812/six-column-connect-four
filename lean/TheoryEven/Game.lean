import GapTransport
import MoveTransferBPrime
import SpecSanity
import Empty6x2Refutation

/-! ## Theory -/

namespace C4EvenTheory

/-- Columns and rows are zero-based. Colours above the stack are ignored. -/
@[ext] structure Board (w : Nat) where
  h : Nat
  ht : Fin w → Nat
  stone : Fin w → Nat → Bool

def empty (w h : Nat) : Board w := ⟨h, fun _ => 0, fun _ _ => false⟩

variable {w : Nat}

def play (b : Board w) (c : Fin w) (x : Bool) : Board w :=
  ⟨b.h, fun j => if j = c then b.ht j + 1 else b.ht j,
    fun j y => if j = c ∧ y = b.ht j then x else b.stone j y⟩

def Free (b : Board w) (c : Fin w) : Prop := b.ht c < b.h

def Pattern (cs : Fin 4 → Fin w) (off : Fin 4 → Nat) : Prop :=
  ((∀ i, cs i = cs 0) ∧ (∀ i, off i = i.val)) ∨
  ((∀ i, (cs i).val = (cs 0).val + i.val) ∧
    ((∀ i, off i = 0) ∨
     (∀ i, off i = i.val) ∨
     (∀ i, off i = 3 - i.val)))

def Four (b : Board w) (x : Bool) : Prop :=
  ∃ (cs : Fin 4 → Fin w) (off : Fin 4 → Nat) (base : Nat),
    Pattern cs off ∧ ∀ i, base + off i < b.h ∧
      base + off i < b.ht (cs i) ∧ b.stone (cs i) (base + off i) = x

def Live (b : Board w) : Prop :=
  ¬ Four b false ∧ ¬ Four b true ∧ ∃ c, Free b c

/-- False is Black to play. A full board without White's four has no constructor. -/
inductive WinFor : Bool → Board w → Prop where
  | terminal {b : Board w} {turn : Bool}
      (white : Four b true) (black : ¬ Four b false) : WinFor turn b
  | black {b : Board w} (live : Live b)
      (reply : ∀ c, Free b c → WinFor true (play b c false)) :
      WinFor false b
  | white {b : Board w} (live : Live b) (c : Fin w) (free : Free b c)
      (child : WinFor false (play b c true)) : WinFor true b

/-! Reflection reverses the slots of a non-vertical line, interchanging the
    two diagonal offsets. A vertical line keeps its slot order. -/

abbrev mirrorCol (c : Fin w) := Fin.rev c

def mirror (b : Board w) : Board w :=
  ⟨b.h, fun j => b.ht (mirrorCol j), fun j => b.stone (mirrorCol j)⟩

@[simp] theorem mirror_mirror (b : Board w) : mirror (mirror b) = b := by
  simp [mirror, mirrorCol]

@[simp] theorem mirror_empty (w h : Nat) : mirror (empty w h) = empty w h := rfl

theorem mirror_play (b : Board w) (c : Fin w) (x : Bool) :
    mirror (play b c x) = play (mirror b) (mirrorCol c) x := by
  have eq (j : Fin w) : mirrorCol j = c ↔ j = mirrorCol c := by
    rw [← Fin.rev_inj (i := mirrorCol j) (j := c)]
    simp [mirrorCol]
  simp only [mirror, play, eq]
  rfl

private theorem reflect_four {b : Board w} {x : Bool} (h : Four b x) :
    Four (mirror b) x := by
  obtain ⟨cs, off, base, pat, cells⟩ := h
  rcases pat with ⟨cols, dy⟩ | ⟨cols, dy⟩
  · refine ⟨fun i => mirrorCol (cs i), off, base,
      .inl ⟨fun i => congrArg mirrorCol (cols i), dy⟩, fun i => ?_⟩
    simpa only [mirror, mirrorCol, Fin.rev_rev] using cells i
  · refine ⟨fun i => mirrorCol (cs i.rev), fun i => off i.rev, base,
      .inr ⟨?_, ?_⟩, fun i => ?_⟩
    · intro i
      simp only [mirrorCol, Fin.val_rev]
      have endCol := cols (Fin.rev 0)
      have atCol := cols i.rev
      simp only [Fin.val_rev, Fin.val_zero] at endCol atCol
      omega
    · rcases dy with flat | up | dn
      · exact .inl fun i => flat _
      · refine .inr (.inr fun i => ?_)
        simp only [up, Fin.val_rev]
        omega
      · refine .inr (.inl fun i => ?_)
        simp only [dn, Fin.val_rev]
        omega
    · simpa only [mirror, mirrorCol, Fin.rev_rev] using cells i.rev

theorem mirror_four (b : Board w) (x : Bool) : Four (mirror b) x ↔ Four b x :=
  ⟨fun h => by simpa only [mirror_mirror] using reflect_four h, reflect_four⟩

theorem mirror_free (b : Board w) (c : Fin w) :
    Free (mirror b) (mirrorCol c) ↔ Free b c := by simp [Free, mirror, mirrorCol]

theorem mirror_live {b : Board w} (live : Live b) : Live (mirror b) := by
  obtain ⟨noB, noW, c, free⟩ := live
  exact ⟨fun h => noB ((mirror_four _ _).mp h), fun h => noW ((mirror_four _ _).mp h),
    mirrorCol c, (mirror_free _ _).mpr free⟩

private theorem reflect_win {b : Board w} {t : Bool} (win : WinFor t b) :
    WinFor t (mirror b) := by
  induction win with
  | terminal four safe => exact .terminal (reflect_four four) fun h => safe ((mirror_four _ _).mp h)
  | black live _ ih =>
    refine .black (mirror_live live) fun c free => ?_
    simpa only [mirror_play, mirrorCol, Fin.rev_rev] using ih (mirrorCol c) free
  | white live c free _ ih =>
    refine .white (mirror_live live) (mirrorCol c) ((mirror_free _ _).mpr free) ?_
    rwa [← mirror_play]

theorem mirror_win (t : Bool) (b : Board w) : WinFor t (mirror b) ↔ WinFor t b :=
  ⟨fun h => by simpa only [mirror_mirror] using reflect_win h, reflect_win⟩

/-! Exact bridge to the six-column, one-based formulation. -/
open PairLeaf180

def toSW (b : Board 6) : SW.Pos :=
  ⟨b.h, fun c => ⟨b.ht c + 1, fun r => match r with
    | 0 => .floor
    | y + 1 => if y < b.ht c then .stone (b.stone c y) else .air⟩⟩

theorem toSW_empty (h : Nat) : toSW (empty 6 h) = AllEven.emptyPos h := by
  refine SW.Pos.ext rfl (funext fun c => SW.Axis.ext rfl (funext fun r => ?_))
  cases r <;> simp [toSW, empty, AllEven.emptyPos, AllEven.emptyAxis]

theorem toSW_play (b : Board 6) (c : Fin 6) (x : Bool) :
    toSW (play b c x) = SW.play (toSW b) c x := by
  refine SW.Pos.ext rfl (funext fun j => ?_)
  by_cases e : j = c
  · subst j
    refine SW.Axis.ext ?_ (funext fun r => ?_)
    · simp [SW.play, SW.putAxis, toSW, play]
    cases r with
    | zero => simp [SW.play, SW.putAxis, toSW, play]
    | succ y =>
      simp [SW.play, SW.putAxis, toSW, play]
      split <;> split <;> simp_all <;> omega
  · simp [SW.play, toSW, play, e]

theorem toSW_free (b : Board 6) (c : Fin 6) : Free b c ↔ SW.Free (toSW b) c :=
  Iff.rfl

private theorem read_succ (b : Board 6) (c : Fin 6) (y : Nat) (x : Bool) :
    (toSW b |>.col c).read (y + 1) = .stone x ↔ y < b.ht c ∧ b.stone c y = x := by
  by_cases h : y < b.ht c <;> simp [toSW, h]

theorem toSW_four (b : Board 6) (x : Bool) : Four b x ↔ SW.Four (toSW b) x := by
  constructor
  · rintro ⟨cs, off, base, pat, cells⟩
    refine ⟨cs, off, base + 1, pat, by omega, fun i => ?_⟩
    rw [show base + 1 + off i = base + off i + 1 by omega, read_succ]
    exact cells i
  · rintro ⟨cs, off, base, pat, pos, cells⟩
    refine ⟨cs, off, base - 1, pat, fun i => ?_⟩
    have h := cells i
    rw [show base + off i = base - 1 + off i + 1 by omega, read_succ] at h
    exact h

theorem toSW_live (b : Board 6) : Live b ↔ SW.Live (toSW b) := by
  simp only [Live, SW.Live, toSW_four, toSW_free]

theorem win_iff (t : Bool) (b : Board 6) : WinFor t b ↔ SW.WWin t (toSW b) := by
  constructor
  · intro win
    induction win with
    | terminal four safe =>
      exact .terminal ((toSW_four _ _).mp four) fun h => safe ((toSW_four _ _).mpr h)
    | black live _ ih =>
      refine .black ((toSW_live _).mp live) fun c free => ?_
      rw [← toSW_play]
      exact ih c free
    | white live c free _ ih =>
      refine .white ((toSW_live _).mp live) c free ?_
      rwa [← toSW_play]
  · generalize eq : toSW b = p
    intro win
    induction win generalizing b with
    | terminal four safe =>
      subst eq
      exact .terminal ((toSW_four _ _).mpr four) fun h => safe ((toSW_four _ _).mp h)
    | black live _ ih =>
      subst eq
      exact .black ((toSW_live _).mpr live) fun c free =>
        ih c free _ (toSW_play b c false)
    | white live c free _ ih =>
      subst eq
      exact .white ((toSW_live _).mpr live) c free (ih _ (toSW_play b c true))

theorem empty_iff (h : Nat) :
    WinFor false (empty 6 h) ↔ SW.WWin false (AllEven.emptyPos h) := by
  rw [win_iff, toSW_empty]

end C4EvenTheory

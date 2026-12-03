import MidCutImage

/-!
# Middle-cut transfer, part 3: the level-`j` image of a position and the move correspondence

A cut state `cs : CutState` gives every column either `none` (cut not declared) or `some (r, p0, p1)`
(cut row `r`, inserted pair with lower cell `p0`).  A column with a declared cut is *parked* when its top
stone is exactly row `r` (`top = r + 1`) and *passed* when it is higher.  At level `j` a parked column
carries `m c` filled virtual pairs, a passed column `j` pairs, an undeclared column none.

Move correspondence on the real board `img j Q cs m` (Black = `false`):
* `img_play`        : a regular move (undeclared column, passed column, or a parked column whose `j` pairs
                      are all filled) is the image of the level-0 move;
* `img_block`       : Black on the lower cell and White on the upper cell of a parked column fill one pair;
* `img_freeze`      : White's FREEZE answer: Black's stone and White's claim form the first pair of a cut
                      declared at the current height;
* `img_topfreeze`   : declaring a cut at the top of a column changes nothing on the real board;
* `img_black_mono`  : every Black stone of a partial fill is a Black stone of the completion
                      (all parked columns filled to `j`), for cuts whose lower cell is Black.
-/

namespace PairLeaf180.MidCut

open SW

abbrev CutState := Col → Option (Nat × Bool × Bool)

/-- number of virtual pairs carried by column `c` at level `j` -/
def fillOf (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (c : Col) : Nat :=
  match cs c with
  | none => 0
  | some (r, _, _) => if (Q.col c).top = r + 1 then m c else j

def imgCol (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (c : Col) : Axis :=
  match cs c with
  | none => Q.col c
  | some (r, p0, p1) => imgAxis (Q.col c) r p0 p1 (fillOf j Q cs m c)

def img (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) : Pos :=
  ⟨Q.h + 2 * j, fun c => imgCol j Q cs m c⟩

/-- A cut never lies above the column top. -/
def CutsBelow (Q : Pos) (cs : CutState) : Prop :=
  ∀ c r p0 p1, cs c = some (r, p0, p1) → r < (Q.col c).top

def Parked (Q : Pos) (cs : CutState) (c : Col) : Prop :=
  ∃ r p0 p1, cs c = some (r, p0, p1) ∧ (Q.col c).top = r + 1

theorem play_col_self (p : Pos) (c : Col) (x : Bool) : (play p c x).col c = putAxis (p.col c) x := by
  simp [play]

theorem play_col_other (p : Pos) {c d : Col} (h : d ≠ c) (x : Bool) : (play p c x).col d = p.col d := by
  simp [play, h]

/-- pointwise update of a column-indexed function (core Lean has no `Function.update`) -/
def upd {α : Type} (f : Col → α) (c : Col) (v : α) : Col → α := fun d => if d = c then v else f d

@[simp] theorem upd_self {α : Type} (f : Col → α) (c : Col) (v : α) : upd f c v c = v := by simp [upd]

theorem upd_ne {α : Type} (f : Col → α) {c d : Col} (h : d ≠ c) (v : α) : upd f c v d = f d := by
  simp [upd, h]

theorem imgCol_congr {j : Nat} {Q Q' : Pos} {cs : CutState} {m : Col → Nat} {d : Col}
    (h : Q.col d = Q'.col d) : imgCol j Q cs m d = imgCol j Q' cs m d := by
  unfold imgCol fillOf; rw [h]

theorem img_col (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (d : Col) :
    (img j Q cs m).col d = imgCol j Q cs m d := rfl

/-- Regular move: the real move is the image of the level-0 move. -/
theorem img_play {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (below : CutsBelow Q cs) (full : Parked Q cs c → m c = j) :
    play (img j Q cs m) c x = img j (play Q c x) cs m := by
  apply Pos.ext
  · rfl
  · funext d
    rw [img_col]
    by_cases e : d = c
    · subst e
      rw [play_col_self, img_col]
      unfold imgCol fillOf
      rw [play_col_self]
      cases h : cs d with
      | none => rfl
      | some t =>
        obtain ⟨r, p0, p1⟩ := t
        have hr := below d r p0 p1 h
        simp only
        have top1 : ¬ (putAxis (Q.col d) x).top = r + 1 := by simp [putAxis]; omega
        rw [if_neg top1]
        by_cases pk : (Q.col d).top = r + 1
        · rw [if_pos pk, full ⟨r, p0, p1, h, pk⟩]
          exact (put_imgAxis hr p0 p1 j x).symm
        · rw [if_neg pk]
          exact (put_imgAxis hr p0 p1 j x).symm
    · rw [play_col_other _ e, img_col]
      exact imgCol_congr (play_col_other Q e x).symm

/-- Block entry on a parked column. -/
theorem img_block {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {r : Nat} {p0 p1 : Bool}
    (hc : cs c = some (r, p0, p1)) (park : (Q.col c).top = r + 1) (st : Stack (Q.col c)) :
    play (play (img j Q cs m) c p0) c p1 = img j Q cs (upd m c (m c + 1)) := by
  apply Pos.ext
  · rfl
  · funext d
    rw [img_col]
    by_cases e : d = c
    · subst e
      rw [play_col_self, play_col_self, img_col]
      unfold imgCol fillOf
      rw [hc]
      simp only
      rw [if_pos park, if_pos park, upd_self]
      exact block_entry park.symm st p0 p1 (m d)
    · rw [play_col_other _ e, play_col_other _ e, img_col]
      unfold imgCol fillOf
      rw [upd_ne _ e]

/-- FREEZE: declare the cut of an undeclared column at its current height; the Black stone and White's claim
    become its first virtual pair. -/
theorem img_freeze {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : cs c = none) (st : Stack (Q.col c)) (p0 p1 : Bool) :
    play (play (img j Q cs m) c p0) c p1 =
      img j Q (upd cs c (some ((Q.col c).top - 1, p0, p1))) (upd m c 1) := by
  have pos := st.positive
  apply Pos.ext
  · rfl
  · funext d
    rw [img_col]
    by_cases e : d = c
    · subst e
      have t : (Q.col d).top = (Q.col d).top - 1 + 1 := by omega
      rw [play_col_self, play_col_self, img_col]
      unfold imgCol fillOf
      rw [hc, upd_self]
      simp only
      rw [if_pos t, upd_self]
      exact freeze_entry st p0 p1
    · rw [play_col_other _ e, play_col_other _ e, img_col]
      unfold imgCol fillOf
      rw [upd_ne _ e, upd_ne _ e]

/-- Declaring a cut at the top of a column (no pairs yet) leaves the real board unchanged. -/
theorem img_topfreeze {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : cs c = none) (st : Stack (Q.col c)) (p0 p1 : Bool) :
    img j Q (upd cs c (some ((Q.col c).top - 1, p0, p1))) (upd m c 0) = img j Q cs m := by
  have pos := st.positive
  apply Pos.ext
  · rfl
  · funext d
    rw [img_col, img_col]
    by_cases e : d = c
    · subst e
      have t : (Q.col d).top = (Q.col d).top - 1 + 1 := by omega
      unfold imgCol fillOf
      rw [hc, upd_self]
      simp only
      rw [if_pos t, upd_self, imgAxis_zero]
    · unfold imgCol fillOf
      rw [upd_ne _ e, upd_ne _ e]

/-- completion fill: every parked column filled to `j` -/
def fullFill (j : Nat) : Col → Nat := fun _ => j

/-- Black stones of any partial fill are Black stones of the completion (lower cells Black). -/
theorem img_black_mono {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (below : CutsBelow Q cs) (st : ∀ c, Stack (Q.col c))
    (low : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false)
    (mj : ∀ c, Parked Q cs c → m c ≤ j) (c : Col) (y : Nat) :
    ((img j Q cs m).col c).read y = .stone false → ((img j Q cs (fullFill j)).col c).read y = .stone false := by
  rw [img_col, img_col]
  unfold imgCol fillOf
  cases h : cs c with
  | none => exact id
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    by_cases pk : (Q.col c).top = r + 1
    · rw [if_pos pk, if_pos pk]
      have p0f := low c r p0 p1 h pk
      subst p0f
      exact black_stone_prefix pk.symm (st c) p1 (mj c ⟨r, false, p1, h, pk⟩) y
    · rw [if_neg pk, if_neg pk]; exact id

/-- Hence a Black four in any partial fill is a Black four of the completion. -/
theorem img_four_black {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (below : CutsBelow Q cs) (st : ∀ c, Stack (Q.col c))
    (low : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false)
    (mj : ∀ c, Parked Q cs c → m c ≤ j) :
    Four (img j Q cs m) false → Four (img j Q cs (fullFill j)) false :=
  four_black_mono (Nat.le_refl _) (img_black_mono below st low mj)

end PairLeaf180.MidCut

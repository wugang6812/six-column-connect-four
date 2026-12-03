import MidCutTransfer

/-!
# Two-dimensional middle-cut transfer, part 1: the image at a lattice point `(i, j)`

A rank-two root `ℓ` has two allowed shapes `a ≤ b`; its official cone is the lattice `lattice2D ℓ a b i j`
(milestone 26, `TaskD.cone_eq_lattice2D`).  At the lattice point `(i, j)` every column of the real board is

  `sta S i j c (imgCol (lev S i j c) Q cs m c)`:

* the **dynamic part** is the one-dimensional middle-cut image of the column at its own level `lev S i j c`
  (lazy freezes, parked columns, block entries — as in the one-dimensional theory);
* the **static part** inserts `i` pairs at the column's `a`-cut and `j` pairs at its `b`-cut; static cuts lie below
  the column top at every certificate position.

A column with an `a`-cut has no `i` in its dynamic level, a column with a `b`-cut no `j`, so in every column
static pairs + dynamic level = `i + j`, and the board height is `Q.h + 2 (i + j)`.  Column types of the rank-two
roots: `N` (no static cut, level `i + j`), `S` (declared one-dimensional cut, level `i + j`), `A` (`a`-cut, level
`j`), `T` (tower: `a`-cut and `b`-cut, level `0`).
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut

abbrev Cut := Option (Nat × Bool × Bool)

/-- static cuts of a rank-two root: `sa` carries `i` pairs, `sb` carries `j` pairs -/
structure Static2 where
  sa : Col → Cut
  sb : Col → Cut

def insOpt : Cut → Nat → Axis → Axis
  | none, _, s => s
  | some (r, p0, p1), k, s => imgAxis s r p0 p1 k

/-- static pairs of one optional cut at count `k` -/
def scnt : Cut → Nat → Nat
  | none, _ => 0
  | some _, k => k

/-- dynamic share of one direction: `k` when the column has no static cut in that direction -/
def dcnt : Cut → Nat → Nat
  | none, k => k
  | some _, _ => 0

theorem scnt_dcnt (o : Cut) (k : Nat) : scnt o k + dcnt o k = k := by
  cases o <;> simp [scnt, dcnt]

def sta (S : Static2) (i j : Nat) (c : Col) (s : Axis) : Axis := insOpt (S.sa c) i (insOpt (S.sb c) j s)

def lev (S : Static2) (i j : Nat) (c : Col) : Nat := dcnt (S.sa c) i + dcnt (S.sb c) j

def stc (S : Static2) (i j : Nat) (c : Col) : Nat := scnt (S.sa c) i + scnt (S.sb c) j

theorem lev_stc (S : Static2) (i j : Nat) (c : Col) : lev S i j c + stc S i j c = i + j := by
  unfold lev stc
  have := scnt_dcnt (S.sa c) i
  have := scnt_dcnt (S.sb c) j
  omega

def img2 (S : Static2) (i j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) : Pos :=
  ⟨Q.h + 2 * (i + j), fun c => sta S i j c (imgCol (lev S i j c) Q cs m c)⟩

theorem img2_col (S : Static2) (i j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (c : Col) :
    (img2 S i j Q cs m).col c = sta S i j c (imgCol (lev S i j c) Q cs m c) := rfl

theorem img2_h (S : Static2) (i j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) :
    (img2 S i j Q cs m).h = Q.h + 2 * (i + j) := rfl

/-! ## Static insertions -/

def CutBelow (o : Cut) (s : Axis) : Prop := ∀ r p0 p1, o = some (r, p0, p1) → r < s.top

/-- every static cut lies below the column top -/
def StaticBelow (S : Static2) (Q : Pos) : Prop := ∀ c, CutBelow (S.sa c) (Q.col c) ∧ CutBelow (S.sb c) (Q.col c)

theorem cutBelow_mono {o : Cut} {s s' : Axis} (h : CutBelow o s) (le : s.top ≤ s'.top) : CutBelow o s' :=
  fun r p0 p1 e => Nat.lt_of_lt_of_le (h r p0 p1 e) le

theorem insOpt_top (o : Cut) (k : Nat) (s : Axis) : (insOpt o k s).top = s.top + 2 * scnt o k := by
  cases o with
  | none => simp [insOpt, scnt]
  | some t => obtain ⟨r, p0, p1⟩ := t; simp [insOpt, scnt, imgAxis]

theorem put_insOpt {o : Cut} {s : Axis} (h : CutBelow o s) (k : Nat) (x : Bool) :
    putAxis (insOpt o k s) x = insOpt o k (putAxis s x) := by
  cases o with
  | none => rfl
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    exact (put_imgAxis (h r p0 p1 rfl) p0 p1 k x).symm

theorem insOpt_black_mono (o : Cut) (k : Nat) {s s' : Axis}
    (hb : ∀ y, s.read y = .stone false → s'.read y = .stone false) :
    ∀ y, (insOpt o k s).read y = .stone false → (insOpt o k s').read y = .stone false := by
  cases o with
  | none => exact hb
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    intro y
    simp only [insOpt, imgAxis]
    by_cases a : y ≤ r
    · rw [if_pos a, if_pos a]; exact hb y
    · rw [if_neg a, if_neg a]
      by_cases b : y ≤ r + 2 * k
      · rw [if_pos b, if_pos b]; exact id
      · rw [if_neg b, if_neg b]; exact hb _

theorem sta_top (S : Static2) (i j : Nat) (c : Col) (s : Axis) :
    (sta S i j c s).top = s.top + 2 * stc S i j c := by
  unfold sta stc
  rw [insOpt_top, insOpt_top]; omega

theorem put_sta {S : Static2} {i j : Nat} {c : Col} {s : Axis}
    (ha : CutBelow (S.sa c) s) (hb : CutBelow (S.sb c) s) (x : Bool) :
    putAxis (sta S i j c s) x = sta S i j c (putAxis s x) := by
  unfold sta
  have ha' : CutBelow (S.sa c) (insOpt (S.sb c) j s) := cutBelow_mono ha (by rw [insOpt_top]; omega)
  rw [put_insOpt ha' i x, put_insOpt hb j x]

theorem sta_black_mono (S : Static2) (i j : Nat) (c : Col) {s s' : Axis}
    (hb : ∀ y, s.read y = .stone false → s'.read y = .stone false) :
    ∀ y, (sta S i j c s).read y = .stone false → (sta S i j c s').read y = .stone false :=
  insOpt_black_mono _ _ (insOpt_black_mono _ _ hb)

/-! ## Admissible fills at `(i, j)` -/

structure FillOK2 (S : Static2) (i j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) : Prop where
  le : ∀ c, Parked Q cs c → m c ≤ lev S i j c
  undeclared : ∀ c, cs c = none → m c = 0

/-- completion: every parked column filled to its level -/
def full2 (S : Static2) (i j : Nat) : Col → Nat := fun c => lev S i j c

/-! ## Column-local facts about the one-dimensional column image -/

theorem fillOf_le_loc {k : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hle : Parked Q cs c → m c ≤ k) : fillOf k Q cs m c ≤ k := by
  unfold fillOf
  cases h : cs c with
  | none => simp
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    by_cases pk : (Q.col c).top = r + 1
    · rw [if_pos pk]; exact hle ⟨r, p0, p1, h, pk⟩
    · rw [if_neg pk]; exact Nat.le_refl _

/-- a regular move in column `c` commutes with the column image at any level -/
theorem imgCol_play {k : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (below : CutsBelow Q cs) (full : Parked Q cs c → m c = k) :
    putAxis (imgCol k Q cs m c) x = imgCol k (play Q c x) cs m c := by
  unfold imgCol fillOf
  rw [play_col_self]
  cases h : cs c with
  | none => rfl
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    have hr := below c r p0 p1 h
    simp only
    have top1 : ¬ (putAxis (Q.col c) x).top = r + 1 := by simp [putAxis]; omega
    rw [if_neg top1]
    by_cases pk : (Q.col c).top = r + 1
    · rw [if_pos pk, full ⟨r, p0, p1, h, pk⟩]
      exact (put_imgAxis hr p0 p1 k x).symm
    · rw [if_neg pk]
      exact (put_imgAxis hr p0 p1 k x).symm

theorem imgCol_other {k : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c d : Col} (e : d ≠ c) (x : Bool) :
    imgCol k (play Q c x) cs m d = imgCol k Q cs m d :=
  imgCol_congr (play_col_other Q e x)

theorem staticBelow_play {S : Static2} {Q : Pos} (h : StaticBelow S Q) (c : Col) (x : Bool) :
    StaticBelow S (play Q c x) := by
  intro d
  by_cases e : d = c
  · subst e
    rw [play_col_self]
    exact ⟨cutBelow_mono (h d).1 (by simp [putAxis]), cutBelow_mono (h d).2 (by simp [putAxis])⟩
  · rw [play_col_other Q e]; exact h d

/-! ## Moves on the two-dimensional image -/

theorem img2_play {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (below : CutsBelow Q cs) (sb : StaticBelow S Q) (full : Parked Q cs c → m c = lev S i j c) :
    play (img2 S i j Q cs m) c x = img2 S i j (play Q c x) cs m := by
  apply Pos.ext
  · rfl
  · funext d
    by_cases e : d = c
    · subst e
      rw [play_col_self, img2_col, img2_col]
      have ha : CutBelow (S.sa d) (imgCol (lev S i j d) Q cs m d) :=
        cutBelow_mono (sb d).1 (by rw [imgCol_top]; omega)
      have hb : CutBelow (S.sb d) (imgCol (lev S i j d) Q cs m d) :=
        cutBelow_mono (sb d).2 (by rw [imgCol_top]; omega)
      rw [put_sta ha hb, imgCol_play x below full]
    · rw [play_col_other _ e, img2_col, img2_col, imgCol_other e]

theorem img2_block {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {r : Nat}
    {p0 p1 : Bool} (sb : StaticBelow S Q)
    (hc : cs c = some (r, p0, p1)) (park : (Q.col c).top = r + 1) (st : Stack (Q.col c)) :
    play (play (img2 S i j Q cs m) c p0) c p1 = img2 S i j Q cs (upd m c (m c + 1)) := by
  apply Pos.ext
  · rfl
  · funext d
    by_cases e : d = c
    · subst e
      rw [play_col_self, play_col_self, img2_col, img2_col]
      have t0 := imgCol_top (lev S i j d) Q cs m d
      have ha : CutBelow (S.sa d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).1 (by omega)
      have hb : CutBelow (S.sb d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).2 (by omega)
      have ha2 : CutBelow (S.sa d) (putAxis (imgCol (lev S i j d) Q cs m d) p0) :=
        cutBelow_mono ha (by simp [putAxis])
      have hb2 : CutBelow (S.sb d) (putAxis (imgCol (lev S i j d) Q cs m d) p0) :=
        cutBelow_mono hb (by simp [putAxis])
      rw [put_sta ha hb, put_sta ha2 hb2]
      congr 1
      unfold imgCol fillOf
      rw [hc]
      simp only
      rw [if_pos park, if_pos park, upd_self]
      exact block_entry park.symm st p0 p1 (m d)
    · rw [play_col_other _ e, play_col_other _ e, img2_col, img2_col]
      congr 1
      unfold imgCol fillOf
      rw [upd_ne _ e]

theorem img2_freeze {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (sb : StaticBelow S Q) (hc : cs c = none) (st : Stack (Q.col c)) (p0 p1 : Bool) :
    play (play (img2 S i j Q cs m) c p0) c p1 =
      img2 S i j Q (upd cs c (some ((Q.col c).top - 1, p0, p1))) (upd m c 1) := by
  have pos := st.positive
  apply Pos.ext
  · rfl
  · funext d
    by_cases e : d = c
    · subst e
      have t : (Q.col d).top = (Q.col d).top - 1 + 1 := by omega
      rw [play_col_self, play_col_self, img2_col, img2_col]
      have t0 := imgCol_top (lev S i j d) Q cs m d
      have ha : CutBelow (S.sa d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).1 (by omega)
      have hb : CutBelow (S.sb d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).2 (by omega)
      have ha2 : CutBelow (S.sa d) (putAxis (imgCol (lev S i j d) Q cs m d) p0) :=
        cutBelow_mono ha (by simp [putAxis])
      have hb2 : CutBelow (S.sb d) (putAxis (imgCol (lev S i j d) Q cs m d) p0) :=
        cutBelow_mono hb (by simp [putAxis])
      rw [put_sta ha hb, put_sta ha2 hb2]
      congr 1
      unfold imgCol fillOf
      rw [hc, upd_self]
      simp only
      rw [if_pos t, upd_self]
      exact freeze_entry st p0 p1
    · rw [play_col_other _ e, play_col_other _ e, img2_col, img2_col]
      congr 1
      unfold imgCol fillOf
      rw [upd_ne _ e, upd_ne _ e]

theorem img2_topfreeze {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : cs c = none) (pos : 0 < (Q.col c).top) (p0 p1 : Bool) :
    img2 S i j Q (upd cs c (some ((Q.col c).top - 1, p0, p1))) (upd m c 0) = img2 S i j Q cs m := by
  apply Pos.ext
  · rfl
  · funext d
    rw [img2_col, img2_col]
    congr 1
    by_cases e : d = c
    · subst e
      have t : (Q.col d).top = (Q.col d).top - 1 + 1 := by omega
      unfold imgCol fillOf
      rw [hc, upd_self]
      simp only
      rw [if_pos t, upd_self, imgAxis_zero]
    · unfold imgCol fillOf
      rw [upd_ne _ e, upd_ne _ e]

/-- Black stones of any admissible fill are Black stones of the completion. -/
theorem img2_black_mono {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (st : ∀ c, Stack (Q.col c))
    (low : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false)
    (mj : ∀ c, Parked Q cs c → m c ≤ lev S i j c) (c : Col) (y : Nat) :
    ((img2 S i j Q cs m).col c).read y = .stone false →
      ((img2 S i j Q cs (full2 S i j)).col c).read y = .stone false := by
  rw [img2_col, img2_col]
  apply sta_black_mono
  intro y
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

theorem img2_four_black {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (st : ∀ c, Stack (Q.col c))
    (low : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false)
    (mj : ∀ c, Parked Q cs c → m c ≤ lev S i j c) :
    Four (img2 S i j Q cs m) false → Four (img2 S i j Q cs (full2 S i j)) false :=
  four_black_mono (Nat.le_refl _) (img2_black_mono st low mj)

end PairLeaf180.MidCut2

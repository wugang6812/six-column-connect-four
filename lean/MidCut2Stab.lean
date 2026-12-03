import MidCut2Transfer
import MidCutLeaf

/-!
# Two-dimensional middle-cut transfer, part 3: all lattice points from finitely many

`lattice2_cone`: a family `F i j` of positions with official one-step stretches along `a` (for `i ≥ Ja`, shape
`xa`) and along `b` (for `i ≤ Ja`, `j ≥ Jb`, shape `xb i`) puts every point either in the box `[0, Ja] × [0, Jb]`
or into the official cone of a frontier point (`i0 = Ja` or `j0 = Jb`).  `Allowed` is checked only on the frontier;
in the corner region the `a`-shape is carried along the `b`-chain by `lift_allowed` because `xa ≤ xb Ja`
(`imageRank (xb Ja) xa = xa`).

The image-specific part shows that completion images (K1a) and zero-fill images (K1b, K4) of `img2` satisfy the
step equations, with canonical rows `canonA` / `canonB` (inside the inserted bands, or air) and checked shapes that
may sit lower inside a periodic run (`ShiftOK`).
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut

/-! ## The two-dimensional lattice of official stretches -/

theorem lattice2_cone {F : Nat → Nat → Pos} {Ja Jb : Nat} {xa : Rank} {xb : Nat → Rank}
    (stepA : ∀ i j, Ja ≤ i → stretch (F i j) xa = F (i + 1) j)
    (stepB : ∀ i j, i ≤ Ja → Jb ≤ j → stretch (F i j) (xb i) = F i (j + 1))
    (allowA : ∀ j, j ≤ Jb → Allowed (F Ja j) xa)
    (allowB : ∀ i, i ≤ Ja → Allowed (F i Jb) (xb i))
    (order : imageRank (xb Ja) xa = xa) :
    ∀ i j, (i ≤ Ja ∧ j ≤ Jb) ∨
      ∃ i0 j0, (i0 = Ja ∨ j0 = Jb) ∧ i0 ≤ Ja ∧ j0 ≤ Jb ∧ Cone (F i0 j0) (F i j) := by
  have chA : ∀ j, Allowed (F Ja j) xa → ∀ n, Cone (F Ja j) (F (Ja + n) j) ∧ Allowed (F (Ja + n) j) xa := by
    intro j h n
    induction n with
    | zero => exact ⟨.base _, h⟩
    | succ n ih =>
      obtain ⟨cn, al⟩ := ih
      have st := stepA (Ja + n) j (by omega)
      have al' := lift_allowed al al
      rw [imageRank_self, st] at al'
      have e : Ja + (n + 1) = Ja + n + 1 := by omega
      rw [e]
      exact ⟨cone_trans cn (.step xa al (by rw [st]; exact .base _)), al'⟩
  have chB : ∀ i, i ≤ Ja → ∀ n, Cone (F i Jb) (F i (Jb + n)) ∧ Allowed (F i (Jb + n)) (xb i) := by
    intro i hi n
    induction n with
    | zero => exact ⟨.base _, allowB i hi⟩
    | succ n ih =>
      obtain ⟨cn, al⟩ := ih
      have st := stepB i (Jb + n) hi (by omega)
      have al' := lift_allowed al al
      rw [imageRank_self, st] at al'
      have e : Jb + (n + 1) = Jb + n + 1 := by omega
      rw [e]
      exact ⟨cone_trans cn (.step (xb i) al (by rw [st]; exact .base _)), al'⟩
  have tr : ∀ n, Allowed (F Ja (Jb + n)) xa := by
    intro n
    induction n with
    | zero => exact allowA Jb (Nat.le_refl _)
    | succ n ih =>
      have hb := (chB Ja (Nat.le_refl _) n).2
      have h := lift_allowed hb ih
      rw [order, stepB Ja (Jb + n) (Nat.le_refl _) (by omega)] at h
      have e : Jb + (n + 1) = Jb + n + 1 := by omega
      rw [e]; exact h
  intro i j
  by_cases hi : i ≤ Ja
  · by_cases hj : j ≤ Jb
    · exact .inl ⟨hi, hj⟩
    · right
      obtain ⟨n, rfl⟩ : ∃ n, j = Jb + n := ⟨j - Jb, by omega⟩
      exact ⟨i, Jb, .inr rfl, hi, Nat.le_refl _, (chB i hi n).1⟩
  · right
    obtain ⟨n, rfl⟩ : ∃ n, i = Ja + n := ⟨i - Ja, by omega⟩
    by_cases hj : j ≤ Jb
    · exact ⟨Ja, j, .inl rfl, Nat.le_refl _, hj, (chA j (allowA j hj) n).1⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = Jb + k := ⟨j - Jb, by omega⟩
      exact ⟨Ja, Jb, .inl rfl, Nat.le_refl _, Nat.le_refl _,
        cone_trans (chB Ja (Nat.le_refl _) k).1 (chA (Jb + k) (tr k) n).1⟩

/-! ## Axis lemmas -/

/-- Cutting above an inserted band commutes with the insertion. -/
theorem cut_above {Y : Axis} {r z : Nat} (h : r + 2 ≤ z) (p0 p1 : Bool) (k : Nat) :
    cutAxis (imgAxis Y r p0 p1 k) (z + 2 * k) = imgAxis (cutAxis Y z) r p0 p1 k := by
  apply Axis.ext
  · show up (z + 2 * k) (Y.top + 2 * k) = up z Y.top + 2 * k
    unfold up
    by_cases hh : Y.top ≤ z
    · rw [if_pos (by omega : Y.top + 2 * k ≤ z + 2 * k), if_pos hh]
    · rw [if_neg (by omega : ¬ Y.top + 2 * k ≤ z + 2 * k), if_neg hh]; omega
  · funext y
    simp only [cutAxis, imgAxis, down, pairCell]
    by_cases a : y ≤ z + 2 * k
    · rw [if_pos a]
      by_cases b : y ≤ r
      · have : y ≤ z := by omega
        rw [if_pos b, if_pos b, if_pos this]
      · rw [if_neg b, if_neg b]
        by_cases c : y ≤ r + 2 * k
        · rw [if_pos c, if_pos c]
        · have : y - 2 * k ≤ z := by omega
          rw [if_neg c, if_neg c, if_pos this]
    · rw [if_neg a]
      have b1 : ¬ y - 2 ≤ r := by omega
      have b2 : ¬ y ≤ r := by omega
      have c1 : ¬ y - 2 ≤ r + 2 * k := by omega
      have c2 : ¬ y ≤ r + 2 * k := by omega
      have d : ¬ y - 2 * k ≤ z := by omega
      rw [if_neg b1, if_neg b2, if_neg c1, if_neg c2, if_neg d]
      congr 1; omega

/-- Inserting at a lower row commutes with inserting at a higher row. -/
theorem ins_comm {s : Axis} {ra r : Nat} (h : ra ≤ r) (q0 q1 p0 p1 : Bool) (k m : Nat) :
    imgAxis (imgAxis s r p0 p1 m) ra q0 q1 k = imgAxis (imgAxis s ra q0 q1 k) (r + 2 * k) p0 p1 m := by
  apply Axis.ext
  · simp only [imgAxis]; omega
  · funext y
    simp only [imgAxis, pairCell]
    (repeat' split) <;> first | rfl | (exfalso; omega) | (congr 1; omega) | (congr 2; omega)


theorem insOpt_some (r : Nat) (p0 p1 : Bool) (k : Nat) (s : Axis) :
    insOpt (some (r, p0, p1)) k s = imgAxis s r p0 p1 k := rfl

theorem insOpt_none (k : Nat) (s : Axis) : insOpt none k s = s := rfl

/-! ## Dynamic columns -/

/-- dynamic column at level `k` with parked fill `f` -/
def dcol (k f : Nat) (Q : Pos) (cs : CutState) (c : Col) : Axis := imgCol k Q cs (fun _ => f) c

theorem imgCol_dcol (k : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (c : Col) :
    imgCol k Q cs m c = dcol k (m c) Q cs c := by
  unfold dcol imgCol fillOf; rfl

/-- fill of a mode: completion (`full = true`, parked columns filled to the level) or zero fill -/
def fl (full : Bool) (k : Nat) : Nat := if full then k else 0

def dynRow (Q : Pos) (cs : CutState) (c : Col) : Nat :=
  match cs c with
  | none => (Q.col c).top + 1
  | some (r, _, _) => r + 2

theorem dcol_top (k f : Nat) (Q : Pos) (cs : CutState) (c : Col) :
    (Q.col c).top ≤ (dcol k f Q cs c).top := by
  unfold dcol; rw [imgCol_top]; omega

theorem dcol_step {Q : Pos} {cs : CutState} (g : Good Q cs) (full : Bool) {k : Nat} (hk : 1 ≤ k) (c : Col) :
    cutAxis (dcol k (fl full k) Q cs c) (dynRow Q cs c) = dcol (k + 1) (fl full (k + 1)) Q cs c := by
  unfold dcol dynRow
  cases h : cs c with
  | none =>
    simp only
    rw [imgCol_none h, imgCol_none h]
    exact air_cut_eq (fun y hy => (g.stack c).air y hy)
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    have hr := g.below c r p0 p1 h
    by_cases top : (Q.col c).top = r + 1
    · rw [imgCol_parked h top, imgCol_parked h top]
      cases full with
      | true => simp only [fl, if_true]; exact cut_img hr p0 p1 hk
      | false =>
        simp only [fl, Bool.false_eq_true, if_false, imgAxis_zero]
        have e : r + 2 = (Q.col c).top + 1 := by omega
        rw [e]
        exact air_cut_eq (fun y hy => (g.stack c).air y hy)
    · rw [imgCol_passed h top, imgCol_passed h top]
      exact cut_img hr p0 p1 hk

/-- rows up to the canonical dynamic row do not depend on the level `≥ 1` -/
theorem dcol_low {Q : Pos} {cs : CutState} (full : Bool) {k k' : Nat} (hk : 1 ≤ k) (hk' : 1 ≤ k') (c : Col)
    {y : Nat} (hy : y ≤ dynRow Q cs c) :
    (dcol k (fl full k) Q cs c).read y = (dcol k' (fl full k') Q cs c).read y := by
  unfold dcol
  unfold dynRow at hy
  cases h : cs c with
  | none => rw [imgCol_none h, imgCol_none h]
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [h] at hy; simp only at hy
    by_cases top : (Q.col c).top = r + 1
    · rw [imgCol_parked h top, imgCol_parked h top]
      cases full with
      | true => simp only [fl, if_true]; exact img_low_rows p0 p1 hk hk' hy
      | false => simp only [fl, Bool.false_eq_true, if_false]
    · rw [imgCol_passed h top, imgCol_passed h top]
      exact img_low_rows p0 p1 hk hk' hy

/-- rows at or below a row under the dynamic cut are base rows -/
theorem dcol_base {Q : Pos} {cs : CutState} {k f : Nat} {c : Col} {ra : Nat}
    (hdy : ∀ r q0 q1, cs c = some (r, q0, q1) → ra ≤ r) {y : Nat} (hy : y ≤ ra) :
    (dcol k f Q cs c).read y = (Q.col c).read y := by
  unfold dcol imgCol fillOf
  cases h : cs c with
  | none => rfl
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    have := hdy r p0 p1 h
    simp only [imgAxis]
    rw [if_pos (by omega)]

/-! ## Structural conditions and canonical rows -/

structure Wf2 (S : Static2) (Q : Pos) (cs : CutState) : Prop where
  bimp : ∀ c, S.sb c ≠ none → S.sa c ≠ none
  ab : ∀ c ra p0 p1 rb q0 q1, S.sa c = some (ra, p0, p1) → S.sb c = some (rb, q0, q1) → ra ≤ rb
  adyn : ∀ c ra p0 p1 r q0 q1, S.sa c = some (ra, p0, p1) → cs c = some (r, q0, q1) → ra ≤ r
  stat : StaticBelow S Q

def canonA (S : Static2) (Q : Pos) (cs : CutState) (c : Col) : Nat :=
  match S.sa c with
  | some (ra, _, _) => ra + 2
  | none => dynRow Q cs c

def canonB (S : Static2) (i : Nat) (Q : Pos) (cs : CutState) (c : Col) : Nat :=
  (match S.sb c with
   | some (rb, _, _) => rb + 2
   | none => dynRow Q cs c) + 2 * scnt (S.sa c) i

/-- two-dimensional image in a fill mode -/
def F2 (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (i j : Nat) : Pos :=
  img2 S i j Q cs (fun c => fl full (lev S i j c))

theorem F2_col (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (i j : Nat) (c : Col) :
    (F2 S Q cs full i j).col c = sta S i j c (dcol (lev S i j c) (fl full (lev S i j c)) Q cs c) := by
  show sta S i j c (imgCol (lev S i j c) Q cs (fun c => fl full (lev S i j c)) c) = _
  rw [imgCol_dcol]

theorem F2_full (S : Static2) (Q : Pos) (cs : CutState) (i j : Nat) :
    F2 S Q cs true i j = img2 S i j Q cs (full2 S i j) := rfl

theorem F2_zero (S : Static2) (Q : Pos) (cs : CutState) (i j : Nat) :
    F2 S Q cs false i j = img2 S i j Q cs zeroFill := rfl

theorem lev_sa {S : Static2} {c : Col} {ra : Nat} {p0 p1 : Bool} (h : S.sa c = some (ra, p0, p1)) (i j : Nat) :
    lev S i j c = dcnt (S.sb c) j := by
  simp [lev, dcnt, h]

theorem lev_none {S : Static2} {c : Col} (ha : S.sa c = none) (hb : S.sb c = none) (i j : Nat) :
    lev S i j c = i + j := by
  simp [lev, dcnt, ha, hb]

theorem sb_none_of {S : Static2} {Q : Pos} {cs : CutState} (w : Wf2 S Q cs) {c : Col} (ha : S.sa c = none) :
    S.sb c = none := by
  cases hb : S.sb c with
  | none => rfl
  | some t => exact absurd ha (w.bimp c (by rw [hb]; simp))

/-! ## One-step stretches of a column -/

theorem colA {S : Static2} {Q : Pos} {cs : CutState} (g : Good Q cs) (w : Wf2 S Q cs) (full : Bool)
    {i j : Nat} (hi : 1 ≤ i) (c : Col) :
    cutAxis ((F2 S Q cs full i j).col c) (canonA S Q cs c) = (F2 S Q cs full (i + 1) j).col c := by
  rw [F2_col, F2_col]
  unfold canonA
  cases ha : S.sa c with
  | some t =>
    obtain ⟨ra, p0, p1⟩ := t
    simp only
    rw [lev_sa ha i j, lev_sa ha (i + 1) j]
    unfold sta; rw [ha, insOpt_some, insOpt_some]
    have hra := ((w.stat c).1 ra p0 p1 ha)
    apply cut_img _ p0 p1 hi
    rw [insOpt_top]
    have := dcol_top (dcnt (S.sb c) j) (fl full (dcnt (S.sb c) j)) Q cs c
    omega
  | none =>
    simp only
    have hb := sb_none_of w ha
    rw [lev_none ha hb, lev_none ha hb]
    unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
    have e : i + 1 + j = i + j + 1 := by omega
    rw [e]
    exact dcol_step g full (by omega) c

theorem colB {S : Static2} {Q : Pos} {cs : CutState} (g : Good Q cs) (w : Wf2 S Q cs) (full : Bool)
    {i j : Nat} (hj : 1 ≤ j) (c : Col) :
    cutAxis ((F2 S Q cs full i j).col c) (canonB S i Q cs c) = (F2 S Q cs full i (j + 1)).col c := by
  rw [F2_col, F2_col]
  unfold canonB
  cases hb : S.sb c with
  | some t =>
    obtain ⟨rb, q0, q1⟩ := t
    cases ha : S.sa c with
    | none => exact absurd ha (w.bimp c (by rw [hb]; simp))
    | some u =>
      obtain ⟨ra, p0, p1⟩ := u
      simp only [scnt]
      rw [lev_sa ha i j, lev_sa ha i (j + 1), hb]
      simp only [dcnt]
      unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_some, insOpt_some]
      have hab := w.ab c ra p0 p1 rb q0 q1 ha hb
      rw [cut_above (by omega) p0 p1 i]
      congr 1
      have hrb := ((w.stat c).2 rb q0 q1 hb)
      apply cut_img _ q0 q1 hj
      have := dcol_top 0 (fl full 0) Q cs c
      omega
  | none =>
    cases ha : S.sa c with
    | some u =>
      obtain ⟨ra, p0, p1⟩ := u
      simp only [scnt]
      rw [lev_sa ha i j, lev_sa ha i (j + 1), hb]
      simp only [dcnt]
      unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_none, insOpt_none]
      have hdr : ra + 2 ≤ dynRow Q cs c := by
        unfold dynRow
        cases h : cs c with
        | none => have := (w.stat c).1 ra p0 p1 ha; simp only; omega
        | some t => obtain ⟨r, q0, q1⟩ := t; have := w.adyn c ra p0 p1 r q0 q1 ha h; simp only; omega
      rw [cut_above hdr p0 p1 i]
      congr 1
      exact dcol_step g full hj c
    | none =>
      simp only [scnt]
      rw [lev_none ha hb, lev_none ha hb]
      unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
      have e : i + (j + 1) = i + j + 1 := by omega
      rw [e, Nat.mul_zero, Nat.add_zero]
      exact dcol_step g full (by omega) c

/-! ## Checked shapes below the canonical rows -/

/-- the checked row `x` equals the canonical row `a`, or lies lower inside a period-2 run ending at `a < top` -/
def ShiftOK (t : Axis) (x a : Nat) : Prop :=
  x = a ∨ (x < a ∧ a < t.top ∧ ∀ y, x < y → y ≤ a → t.read y = t.read (y - 2))

theorem cut_shift {t : Axis} {x a : Nat} (h : ShiftOK t x a) : cutAxis t x = cutAxis t a := by
  rcases h with rfl | ⟨lt, ha, per⟩
  · rfl
  · exact cut_periodic (Nat.le_of_lt lt) ha per

theorem shiftOK_transfer {t t' : Axis} {x a : Nat} (h : ShiftOK t x a) (top : t.top ≤ t'.top)
    (rows : ∀ y, y ≤ a → t.read y = t'.read y) : ShiftOK t' x a := by
  rcases h with e | ⟨lt, ha, per⟩
  · exact .inl e
  · refine .inr ⟨lt, by omega, fun y h1 h2 => ?_⟩
    rw [← rows y h2, ← rows (y - 2) (by omega)]
    exact per y h1 h2

theorem stepA2 {S : Static2} {Q : Pos} {cs : CutState} (g : Good Q cs) (w : Wf2 S Q cs) (full : Bool)
    {i j : Nat} (hi : 1 ≤ i) {x : Rank}
    (ok : ∀ c, ShiftOK ((F2 S Q cs full i j).col c) (x c) (canonA S Q cs c)) :
    stretch (F2 S Q cs full i j) x = F2 S Q cs full (i + 1) j := by
  apply Pos.ext
  · show Q.h + 2 * (i + j) + 2 = Q.h + 2 * (i + 1 + j); omega
  · funext c
    show cutAxis ((F2 S Q cs full i j).col c) (x c) = (F2 S Q cs full (i + 1) j).col c
    rw [cut_shift (ok c)]
    exact colA g w full hi c

theorem stepB2 {S : Static2} {Q : Pos} {cs : CutState} (g : Good Q cs) (w : Wf2 S Q cs) (full : Bool)
    {i j : Nat} (hj : 1 ≤ j) {x : Rank}
    (ok : ∀ c, ShiftOK ((F2 S Q cs full i j).col c) (x c) (canonB S i Q cs c)) :
    stretch (F2 S Q cs full i j) x = F2 S Q cs full i (j + 1) := by
  apply Pos.ext
  · show Q.h + 2 * (i + j) + 2 = Q.h + 2 * (i + (j + 1)); omega
  · funext c
    show cutAxis ((F2 S Q cs full i j).col c) (x c) = (F2 S Q cs full i (j + 1)).col c
    rw [cut_shift (ok c)]
    exact colB g w full hj c

/-! ## Rows below the canonical rows and column tops along the chains -/

theorem insOpt_low {o : Cut} {ra : Nat} (h : ∀ rb q0 q1, o = some (rb, q0, q1) → ra ≤ rb) (k : Nat) (s : Axis)
    {y : Nat} (hy : y ≤ ra) : (insOpt o k s).read y = s.read y := by
  cases o with
  | none => rfl
  | some t =>
    obtain ⟨rb, q0, q1⟩ := t
    have := h rb q0 q1 rfl
    simp only [insOpt, imgAxis]
    rw [if_pos (by omega)]

theorem rowsA {S : Static2} {Q : Pos} {cs : CutState} (w : Wf2 S Q cs) (full : Bool) {i j i' j' : Nat}
    (hi : 1 ≤ i) (hi' : 1 ≤ i') (c : Col) {y : Nat} (hy : y ≤ canonA S Q cs c) :
    ((F2 S Q cs full i j).col c).read y = ((F2 S Q cs full i' j').col c).read y := by
  rw [F2_col, F2_col]
  unfold canonA at hy
  cases ha : S.sa c with
  | some t =>
    obtain ⟨ra, p0, p1⟩ := t
    rw [ha] at hy; simp only at hy
    unfold sta; rw [ha, insOpt_some, insOpt_some]
    have hsb : ∀ rb q0 q1, S.sb c = some (rb, q0, q1) → ra ≤ rb := fun rb q0 q1 h => w.ab c ra p0 p1 rb q0 q1 ha h
    have hdy : ∀ r q0 q1, cs c = some (r, q0, q1) → ra ≤ r := fun r q0 q1 h => w.adyn c ra p0 p1 r q0 q1 ha h
    simp only [imgAxis]
    by_cases b : y ≤ ra
    · rw [if_pos b, if_pos b, insOpt_low hsb _ _ b, insOpt_low hsb _ _ b, dcol_base hdy b, dcol_base hdy b]
    · rw [if_neg b, if_neg b, if_pos (by omega), if_pos (by omega)]
  | none =>
    have hb := sb_none_of w ha
    rw [ha] at hy; simp only at hy
    unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
    rw [lev_none ha hb, lev_none ha hb]
    exact dcol_low full (by omega) (by omega) c hy

theorem rowsB {S : Static2} {Q : Pos} {cs : CutState} (w : Wf2 S Q cs) (full : Bool) {i j j' : Nat}
    (hj : 1 ≤ j) (hj' : 1 ≤ j') (c : Col) {y : Nat} (hy : y ≤ canonB S i Q cs c) :
    ((F2 S Q cs full i j).col c).read y = ((F2 S Q cs full i j').col c).read y := by
  rw [F2_col, F2_col]
  unfold canonB at hy
  cases hb : S.sb c with
  | some t =>
    obtain ⟨rb, q0, q1⟩ := t
    cases ha : S.sa c with
    | none => exact absurd ha (w.bimp c (by rw [hb]; simp))
    | some u =>
      obtain ⟨ra, p0, p1⟩ := u
      rw [hb, ha] at hy; simp only [scnt] at hy
      rw [lev_sa ha i j, lev_sa ha i j', hb]
      simp only [dcnt]
      unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_some, insOpt_some]
      have hab := w.ab c ra p0 p1 rb q0 q1 ha hb
      simp only [imgAxis]
      by_cases b : y ≤ ra
      · rw [if_pos b, if_pos b, if_pos (by omega), if_pos (by omega)]
      · rw [if_neg b, if_neg b]
        by_cases c2 : y ≤ ra + 2 * i
        · rw [if_pos c2, if_pos c2]
        · rw [if_neg c2, if_neg c2]
          by_cases d : y - 2 * i ≤ rb
          · rw [if_pos d, if_pos d]
          · rw [if_neg d, if_neg d, if_pos (by omega), if_pos (by omega)]
  | none =>
    cases ha : S.sa c with
    | some u =>
      obtain ⟨ra, p0, p1⟩ := u
      rw [hb, ha] at hy; simp only [scnt] at hy
      rw [lev_sa ha i j, lev_sa ha i j', hb]
      simp only [dcnt]
      unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_none, insOpt_none]
      have hdy : ∀ r q0 q1, cs c = some (r, q0, q1) → ra ≤ r := fun r q0 q1 h => w.adyn c ra p0 p1 r q0 q1 ha h
      simp only [imgAxis]
      by_cases b : y ≤ ra
      · rw [if_pos b, if_pos b, dcol_base hdy b, dcol_base hdy b]
      · rw [if_neg b, if_neg b]
        by_cases c2 : y ≤ ra + 2 * i
        · rw [if_pos c2, if_pos c2]
        · rw [if_neg c2, if_neg c2]
          exact dcol_low full hj hj' c (by omega)
    | none =>
      rw [hb, ha] at hy; simp only [scnt] at hy
      unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
      rw [lev_none ha hb, lev_none ha hb]
      exact dcol_low full (by omega) (by omega) c (by omega)

theorem F2_top_mono (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) {i j i' j' : Nat}
    (hi : i ≤ i') (hj : j ≤ j') (c : Col) :
    ((F2 S Q cs full i j).col c).top ≤ ((F2 S Q cs full i' j').col c).top := by
  rw [F2_col, F2_col, sta_top, sta_top]
  unfold dcol
  rw [imgCol_top, imgCol_top]
  have hl : lev S i j c ≤ lev S i' j' c := by
    unfold lev dcnt; cases S.sa c <;> cases S.sb c <;> simp <;> omega
  have hs : stc S i j c ≤ stc S i' j' c := by
    unfold stc scnt; cases S.sa c <;> cases S.sb c <;> simp <;> omega
  have hf : fillOf (lev S i j c) Q cs (fun _ => fl full (lev S i j c)) c ≤
      fillOf (lev S i' j' c) Q cs (fun _ => fl full (lev S i' j' c)) c := by
    unfold fillOf
    cases cs c with
    | none => exact Nat.le_refl _
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      simp only
      split
      · cases full <;> simp [fl] <;> omega
      · exact hl
  omega

/-! ## Finite chain data and the cone conclusion -/

/-- chain data of a state for the box `[0, Ja] × [0, Jb]` -/
structure Chain2 (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja Jb : Nat) (xa : Rank)
    (xb : Nat → Rank) : Prop where
  ja : 1 ≤ Ja
  jb : 1 ≤ Jb
  allowA : ∀ j, j ≤ Jb → Allowed (F2 S Q cs full Ja j) xa
  allowB : ∀ i, i ≤ Ja → Allowed (F2 S Q cs full i Jb) (xb i)
  shiftA : ∀ c, ShiftOK ((F2 S Q cs full Ja 0).col c) (xa c) (canonA S Q cs c)
  shiftB : ∀ i, i ≤ Ja → ∀ c, ShiftOK ((F2 S Q cs full i Jb).col c) (xb i c) (canonB S i Q cs c)
  order : ∀ c, xa c ≤ xb Ja c

theorem chain2_cone {S : Static2} {Q : Pos} {cs : CutState} {full : Bool} {Ja Jb : Nat} {xa : Rank}
    {xb : Nat → Rank} (g : Good Q cs) (w : Wf2 S Q cs) (ch : Chain2 S Q cs full Ja Jb xa xb) :
    ∀ i j, (i ≤ Ja ∧ j ≤ Jb) ∨
      ∃ i0 j0, (i0 = Ja ∨ j0 = Jb) ∧ i0 ≤ Ja ∧ j0 ≤ Jb ∧ Cone (F2 S Q cs full i0 j0) (F2 S Q cs full i j) := by
  apply lattice2_cone
  · intro i j hi
    apply stepA2 g w full (by have := ch.ja; omega)
    intro c
    exact shiftOK_transfer (ch.shiftA c) (F2_top_mono S Q cs full hi (Nat.zero_le _) c)
      (fun y hy => rowsA w full ch.ja (by have := ch.ja; omega) c hy)
  · intro i j hi hj
    apply stepB2 g w full (by have := ch.jb; omega)
    intro c
    exact shiftOK_transfer (ch.shiftB i hi c) (F2_top_mono S Q cs full (Nat.le_refl _) hj c)
      (fun y hy => rowsB w full ch.jb (by have := ch.jb; omega) c hy)
  · exact ch.allowA
  · exact ch.allowB
  · funext c
    unfold imageRank up
    rw [if_pos (ch.order c)]

/-- Four status everywhere from the box and the chain. -/
theorem four2_all {S : Static2} {Q : Pos} {cs : CutState} {full : Bool} {Ja Jb : Nat} {xa : Rank}
    {xb : Nat → Rank} (g : Good Q cs) (w : Wf2 S Q cs) (ch : Chain2 S Q cs full Ja Jb xa xb) (x : Bool)
    {P : Prop} (box : ∀ i j, i ≤ Ja → j ≤ Jb → (Four (F2 S Q cs full i j) x ↔ P)) :
    ∀ i j, Four (F2 S Q cs full i j) x ↔ P := by
  intro i j
  rcases chain2_cone g w ch i j with ⟨hi, hj⟩ | ⟨i0, j0, _, hi0, hj0, cone⟩
  · exact box i j hi hj
  · rw [four_cone cone x]; exact box i0 j0 hi0 hj0

end PairLeaf180.MidCut2

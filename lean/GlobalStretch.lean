/-
  GlobalStretch.lean
  Lean 4 (v4.34.0-rc2) formalization of Global-Stretch (G-mode, D = 2) theory:
  1. Global clear-cut landmarks (`IsLandmarkG`, `IsClearG`) and uniform stretching (`stretchBoardG`).
  2. Global Lemma A (`global_lemma_A`): `GHasFour B who ↔ GHasFour (stretchBoardG B r hC) who`.
  3. Global Lemma B (`variantsG` commutators & pre-stretch repair):
     - `clearG_after_play_of_ne` & `play_stretch_commute`: every clear cut `r ≠ (B.cols c).length + 3`
       remains clear and commutes with playing in column `c`.
     - `clearG_after_prestretch_play`: if `r* = (B.cols c).length + 3` is clear, pre-stretching at `r*`
       and playing in `c` makes `r* + 1` clear on the resulting board.
  4. Bridge `ConeG ⊆ ConeC`: `clearG_no_marks_in_band` + `global_shape_envelope_valid` showing every
     global clear cut `r` induces a valid C-mode `ValidShape` (`l_c ≤ r - 1` and `r + 4 ≤ u_c`).
-/

import ShapeLattice

namespace PairLeaf180

/-- A global board of height `h` and 6 bottom-up column stone strings (`true = B`, `false = W`). -/
structure GBoard where
  h : Nat
  cols : Fin 6 → List Bool
  hLe : ∀ c : Fin 6, (cols c).length ≤ h

theorem GBoard.ext_cols {A B : GBoard} (hh : A.h = B.h) (hc : ∀ c : Fin 6, A.cols c = B.cols c) : A = B := by
  cases A; cases B; simp only at hh; subst hh
  have : _ = _ := funext hc
  congr

/-- Safe 0-based cell lookup (`List.getElem?`). -/
abbrev cellAt (s : List Bool) (y : Nat) : Option Bool := s[y]?

theorem cellAt_some_iff {s : List Bool} {y : Nat} {b : Bool} :
    cellAt s y = some b → y < s.length := by
  intro h
  by_cases hy : y < s.length
  · exact hy
  · simp [cellAt, List.getElem?_eq_none (Nat.le_of_not_lt hy)] at h

theorem cellAt_eq_of_ge {s : List Bool} {y : Nat} (hy : s.length ≤ y) :
    cellAt s y = none :=
  List.getElem?_eq_none hy

/-- Extended 1-based color code matching C++ `cval(s, y)`:
    `0` floor `#` (`y1 ≤ 0`), `1` = `B`, `2` = `W`, `3` = `.` empty. -/
def cvalCode (s : List Bool) (y1 : Int) : Nat :=
  if y1 ≤ 0 then 0
  else match cellAt s (y1 - 1).toNat with
    | some true  => 1
    | some false => 2
    | none       => 3

/-- Alternating 1-based mark predicate matching `cper(s, y1)` + ceiling marks `{h + 1, h + 2}`. -/
def isMark1 (h : Nat) (s : List Bool) (y1 : Nat) : Prop :=
  (1 ≤ y1 ∧ y1 ≤ h ∧ cvalCode s (Int.ofNat y1) ≠ cvalCode s (Int.ofNat y1 - 2)) ∨
  y1 = h + 1 ∨ y1 = h + 2

/-- Defect at level `ℓ` (`1 ≤ ℓ < s.length`): adjacent equal stones at 0-based `ℓ - 1` and `ℓ`. -/
def IsDefect (s : List Bool) (ℓ : Nat) : Prop :=
  1 ≤ ℓ ∧ ℓ < s.length ∧ cellAt s (ℓ - 1) = cellAt s ℓ

/-- Global landmarks of `B` (`D = 2`): `0`, `B.h`, column heights, and defect levels. -/
def IsLandmarkG (B : GBoard) (ℓ : Nat) : Prop :=
  ℓ = 0 ∨ ℓ = B.h ∨ (∃ c : Fin 6, ℓ = (B.cols c).length) ∨ (∃ c : Fin 6, IsDefect (B.cols c) ℓ)

/-- `r` is a global clear cut (`D = 2`) iff `r ≤ B.h` and every landmark `ℓ` satisfies `|ℓ - r| > 2`. -/
def IsClearG (B : GBoard) (r : Nat) : Prop :=
  r ≤ B.h ∧ ∀ ℓ : Nat, IsLandmarkG B ℓ → (r + 2 < ℓ ∨ ℓ + 2 < r)

theorem clearG_bounds {B : GBoard} {r : Nat} (hC : IsClearG B r) : 3 ≤ r ∧ r + 3 ≤ B.h := by
  have hle : r ≤ B.h := hC.1
  have h0 := hC.2 0 (Or.inl rfl)
  have hh := hC.2 B.h (Or.inr (Or.inl rfl))
  omega

theorem clearG_col_dichotomy {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6) :
    (B.cols c).length + 3 ≤ r ∨ r + 3 ≤ (B.cols c).length := by
  have hlen := hC.2 (B.cols c).length (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
  omega

/-- Insert `[s[r], s[r-1]]` at index `r` when `1 ≤ r < s.length`. -/
def stretchColG (r : Nat) (s : List Bool) : List Bool :=
  if hr0 : 1 ≤ r then
    if hr : r < s.length then
      s.take r ++ [s[r]'hr, s[r - 1]'(by omega)] ++ s.drop r
    else s
  else s

theorem stretchColG_length_short {r : Nat} {s : List Bool} (hs : s.length ≤ r) :
    (stretchColG r s).length = s.length := by
  unfold stretchColG
  by_cases hr0 : 1 ≤ r
  · have hnot : ¬ (r < s.length) := by omega
    simp [hr0, hnot]
  · simp [hr0]

theorem stretchColG_length_tall {r : Nat} {s : List Bool} (hr0 : 1 ≤ r) (hs : r < s.length) :
    (stretchColG r s).length = s.length + 2 := by
  unfold stretchColG
  simp only [hr0, hs, ↓reduceDIte, List.length_append, List.length_take, List.length_cons,
    List.length_nil, List.length_drop]
  omega

def stretchBoardG (B : GBoard) (r : Nat) (hC : IsClearG B r) : GBoard :=
  { h := B.h + 2
    cols := fun c => stretchColG r (B.cols c)
    hLe := by
      intro c
      have hbounds := clearG_bounds hC
      have hcLe := B.hLe c
      rcases clearG_col_dichotomy hC c with hS | hT
      · rw [stretchColG_length_short (by omega)]; omega
      · rw [stretchColG_length_tall (by omega) (by omega)]; omega }

theorem clearG_tall_alt {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6)
    (hT : r + 3 ≤ (B.cols c).length) {i : Nat} (hi1 : r - 2 ≤ i) (hi2 : i ≤ r + 2) :
    cellAt (B.cols c) (i - 1) ≠ cellAt (B.cols c) i := by
  have hbounds := clearG_bounds hC
  intro heq
  have hdef : IsDefect (B.cols c) i := ⟨by omega, by omega, heq⟩
  have hnot := hC.2 i (Or.inr (Or.inr (Or.inr ⟨c, hdef⟩)))
  omega

theorem clearG_tall_period2 {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6)
    (hT : r + 3 ≤ (B.cols c).length) {i : Nat} (hi1 : r - 1 ≤ i) (hi2 : i ≤ r + 2) :
    cellAt (B.cols c) (i - 2) = cellAt (B.cols c) i := by
  have hbounds := clearG_bounds hC
  have h1 := clearG_tall_alt hC c hT (i := i - 1) (by omega) (by omega)
  have h2 := clearG_tall_alt hC c hT (i := i) (by omega) (by omega)
  have hsub : i - 1 - 1 = i - 2 := by omega
  rw [hsub] at h1
  have hlt0 : i - 2 < (B.cols c).length := by omega
  have hlt1 : i - 1 < (B.cols c).length := by omega
  have hlt2 : i < (B.cols c).length := by omega
  simp only [cellAt, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem hlt2] at h1 h2 ⊢
  cases hA : (B.cols c)[i - 2]'hlt0 <;>
  cases hB : (B.cols c)[i - 1]'hlt1 <;>
  cases hD : (B.cols c)[i]'hlt2 <;>
  simp_all

-- Helper indexing lemmas for `cellAt (s.take r ++ [a, b] ++ s.drop r) y`
private theorem cellAt_stretch_lt {s : List Bool} {r y : Nat}
    (hr0 : 1 ≤ r) (hrlt : r < s.length) (hy : y < r) :
    cellAt (stretchColG r s) y = cellAt s y := by
  unfold stretchColG cellAt
  simp only [hr0, hrlt, ↓reduceDIte]
  have hrle : r ≤ s.length := Nat.le_of_lt hrlt
  have htlen : (s.take r).length = r := List.length_take_of_le hrle
  have h1 : y < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)]).length := by simp [htlen]; omega
  have htot : y < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)] ++ s.drop r).length := by
    simp [htlen, List.length_drop]; omega
  rw [List.getElem?_eq_getElem htot, List.getElem?_eq_getElem (by omega)]
  rw [List.getElem_append_left h1, List.getElem_append_left (by omega), List.getElem_take]

private theorem cellAt_stretch_r {s : List Bool} {r : Nat}
    (hr0 : 1 ≤ r) (hrlt : r < s.length) :
    cellAt (stretchColG r s) r = cellAt s r := by
  unfold stretchColG cellAt
  simp only [hr0, hrlt, ↓reduceDIte]
  have hrle : r ≤ s.length := Nat.le_of_lt hrlt
  have htlen : (s.take r).length = r := List.length_take_of_le hrle
  have h1 : r < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)]).length := by simp [htlen]
  have htot : r < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)] ++ s.drop r).length := by
    simp [htlen, List.length_drop]
  rw [List.getElem?_eq_getElem htot, List.getElem?_eq_getElem hrlt]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [htlen]

private theorem cellAt_stretch_r1 {s : List Bool} {r : Nat}
    (hr0 : 1 ≤ r) (hrlt : r < s.length) :
    cellAt (stretchColG r s) (r + 1) = cellAt s (r - 1) := by
  unfold stretchColG cellAt
  simp only [hr0, hrlt, ↓reduceDIte]
  have hrle : r ≤ s.length := Nat.le_of_lt hrlt
  have htlen : (s.take r).length = r := List.length_take_of_le hrle
  have h1 : r + 1 < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)]).length := by simp [htlen]
  have htot : r + 1 < (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)] ++ s.drop r).length := by
    simp [htlen, List.length_drop]
  rw [List.getElem?_eq_getElem htot, List.getElem?_eq_getElem (by omega)]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [htlen]

private theorem cellAt_stretch_ge {s : List Bool} {r y : Nat}
    (hr0 : 1 ≤ r) (hrlt : r < s.length) (hy : r + 2 ≤ y) :
    cellAt (stretchColG r s) y = cellAt s (y - 2) := by
  unfold stretchColG cellAt
  simp only [hr0, hrlt, ↓reduceDIte]
  have hrle : r ≤ s.length := Nat.le_of_lt hrlt
  have htlen : (s.take r).length = r := List.length_take_of_le hrle
  have hmlen : (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)]).length = r + 2 := by simp [htlen]
  have hlenT : (s.take r ++ [s[r]'hrlt, s[r - 1]'(by omega)] ++ s.drop r).length = s.length + 2 := by
    simp [htlen, List.length_drop]; omega
  by_cases hylt : y < s.length + 2
  · rw [List.getElem?_eq_getElem (by rw [hlenT]; exact hylt), List.getElem?_eq_getElem (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [hmlen, List.getElem_drop]
    congr 2; omega
  · rw [List.getElem?_eq_none (by rw [hlenT]; omega), List.getElem?_eq_none (by omega)]

/-- Key fact (a): For `y ≤ r + 2` (0-based), `stretchColG r s` matches `s` at `y`. -/
theorem stretchColG_low_eq {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6)
    {y : Nat} (hy : y ≤ r + 2) :
    cellAt (stretchColG r (B.cols c)) y = cellAt (B.cols c) y := by
  have hbounds := clearG_bounds hC
  have hr0 : 1 ≤ r := by omega
  rcases clearG_col_dichotomy hC c with hS | hT
  · unfold stretchColG
    have hnot : ¬ (r < (B.cols c).length) := by omega
    simp [hr0, hnot]
  · have hrlt : r < (B.cols c).length := by omega
    rcases Nat.lt_trichotomy y r with hlt | rfl | hgt
    · exact cellAt_stretch_lt hr0 hrlt hlt
    · exact cellAt_stretch_r hr0 hrlt
    · by_cases hy1 : y = r + 1
      · subst hy1
        rw [cellAt_stretch_r1 hr0 hrlt]
        have hp := clearG_tall_period2 hC c hT (i := r + 1) (by omega) (by omega)
        simpa [show r + 1 - 2 = r - 1 by omega] using hp
      · have hy2 : y = r + 2 := by omega
        subst hy2
        rw [cellAt_stretch_ge hr0 hrlt (by omega)]
        exact clearG_tall_period2 hC c hT (i := r + 2) (by omega) (by omega)

/-- Key fact (b): For `y ≥ r` (0-based), `stretchColG r s` at `y` equals `s` at `y - 2`. -/
theorem stretchColG_high_eq {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6)
    {y : Nat} (hy : r ≤ y) :
    cellAt (stretchColG r (B.cols c)) y = cellAt (B.cols c) (y - 2) := by
  have hbounds := clearG_bounds hC
  have hr0 : 1 ≤ r := by omega
  rcases clearG_col_dichotomy hC c with hS | hT
  · unfold stretchColG
    have hnot : ¬ (r < (B.cols c).length) := by omega
    simp only [hr0, hnot, ↓reduceDIte]
    rw [cellAt_eq_of_ge (by omega), cellAt_eq_of_ge (by omega)]
  · have hrlt : r < (B.cols c).length := by omega
    by_cases hyr : y = r
    · subst hyr
      rw [cellAt_stretch_r hr0 hrlt]
      exact (clearG_tall_period2 hC c hT (i := y) (by omega) (by omega)).symm
    · by_cases hyr1 : y = r + 1
      · subst hyr1
        rw [cellAt_stretch_r1 hr0 hrlt]
        rw [show r + 1 - 2 = r - 1 by omega]
      · exact cellAt_stretch_ge hr0 hrlt (by omega)

def GHasFour (B : GBoard) (who : Bool) : Prop :=
  (∃ (c : Fin 6) (y : Nat),
    cellAt (B.cols c) y = some who ∧
    cellAt (B.cols c) (y + 1) = some who ∧
    cellAt (B.cols c) (y + 2) = some who ∧
    cellAt (B.cols c) (y + 3) = some who) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    cellAt (B.cols ⟨c, by omega⟩) y = some who ∧
    cellAt (B.cols ⟨c + 1, by omega⟩) y = some who ∧
    cellAt (B.cols ⟨c + 2, by omega⟩) y = some who ∧
    cellAt (B.cols ⟨c + 3, by omega⟩) y = some who) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    cellAt (B.cols ⟨c, by omega⟩) y = some who ∧
    cellAt (B.cols ⟨c + 1, by omega⟩) (y + 1) = some who ∧
    cellAt (B.cols ⟨c + 2, by omega⟩) (y + 2) = some who ∧
    cellAt (B.cols ⟨c + 3, by omega⟩) (y + 3) = some who) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    cellAt (B.cols ⟨c, by omega⟩) (y + 3) = some who ∧
    cellAt (B.cols ⟨c + 1, by omega⟩) (y + 2) = some who ∧
    cellAt (B.cols ⟨c + 2, by omega⟩) (y + 1) = some who ∧
    cellAt (B.cols ⟨c + 3, by omega⟩) y = some who)

private theorem four_window_forward {B : GBoard} {r : Nat} (hC : IsClearG B r) (who : Bool)
    {c0 c1 c2 c3 : Fin 6} {y0 y1 y2 y3 : Nat}
    (hspan : max (max y0 y1) (max y2 y3) ≤ min (min y0 y1) (min y2 y3) + 3)
    (h : cellAt (B.cols c0) y0 = some who ∧ cellAt (B.cols c1) y1 = some who ∧
         cellAt (B.cols c2) y2 = some who ∧ cellAt (B.cols c3) y3 = some who) :
    (cellAt (stretchColG r (B.cols c0)) y0 = some who ∧
     cellAt (stretchColG r (B.cols c1)) y1 = some who ∧
     cellAt (stretchColG r (B.cols c2)) y2 = some who ∧
     cellAt (stretchColG r (B.cols c3)) y3 = some who) ∨
    (cellAt (stretchColG r (B.cols c0)) (y0 + 2) = some who ∧
     cellAt (stretchColG r (B.cols c1)) (y1 + 2) = some who ∧
     cellAt (stretchColG r (B.cols c2)) (y2 + 2) = some who ∧
     cellAt (stretchColG r (B.cols c3)) (y3 + 2) = some who) := by
  have hbounds := clearG_bounds hC
  by_cases hlow : max (max y0 y1) (max y2 y3) ≤ r + 2
  · left
    rw [stretchColG_low_eq hC _ (by omega : y0 ≤ r + 2),
        stretchColG_low_eq hC _ (by omega : y1 ≤ r + 2),
        stretchColG_low_eq hC _ (by omega : y2 ≤ r + 2),
        stretchColG_low_eq hC _ (by omega : y3 ≤ r + 2)]
    exact h
  · right
    rw [stretchColG_high_eq hC c0 (by omega : r ≤ y0 + 2),
        stretchColG_high_eq hC c1 (by omega : r ≤ y1 + 2),
        stretchColG_high_eq hC c2 (by omega : r ≤ y2 + 2),
        stretchColG_high_eq hC c3 (by omega : r ≤ y3 + 2)]
    simpa using h

private theorem four_window_backward {B : GBoard} {r : Nat} (hC : IsClearG B r) (who : Bool)
    {c0 c1 c2 c3 : Fin 6} {y0 y1 y2 y3 : Nat}
    (hspan : max (max y0 y1) (max y2 y3) ≤ min (min y0 y1) (min y2 y3) + 3)
    (h : cellAt (stretchColG r (B.cols c0)) y0 = some who ∧
         cellAt (stretchColG r (B.cols c1)) y1 = some who ∧
         cellAt (stretchColG r (B.cols c2)) y2 = some who ∧
         cellAt (stretchColG r (B.cols c3)) y3 = some who) :
    (cellAt (B.cols c0) y0 = some who ∧ cellAt (B.cols c1) y1 = some who ∧
     cellAt (B.cols c2) y2 = some who ∧ cellAt (B.cols c3) y3 = some who) ∨
    (2 ≤ min (min y0 y1) (min y2 y3) ∧
     cellAt (B.cols c0) (y0 - 2) = some who ∧ cellAt (B.cols c1) (y1 - 2) = some who ∧
     cellAt (B.cols c2) (y2 - 2) = some who ∧ cellAt (B.cols c3) (y3 - 2) = some who) := by
  have hbounds := clearG_bounds hC
  by_cases hlow : max (max y0 y1) (max y2 y3) ≤ r + 2
  · left
    rw [← stretchColG_low_eq hC c0 (by omega : y0 ≤ r + 2),
        ← stretchColG_low_eq hC c1 (by omega : y1 ≤ r + 2),
        ← stretchColG_low_eq hC c2 (by omega : y2 ≤ r + 2),
        ← stretchColG_low_eq hC c3 (by omega : y3 ≤ r + 2)]
    exact h
  · right
    have hge2 : 2 ≤ min (min y0 y1) (min y2 y3) := by omega
    rw [← stretchColG_high_eq hC c0 (by omega : r ≤ y0),
        ← stretchColG_high_eq hC c1 (by omega : r ≤ y1),
        ← stretchColG_high_eq hC c2 (by omega : r ≤ y2),
        ← stretchColG_high_eq hC c3 (by omega : r ≤ y3)]
    exact ⟨hge2, h⟩

/-- **Global Lemma A (Four-in-a-row preservation)**:
    `GHasFour B who ↔ GHasFour (stretchBoardG B r hC) who`. -/
theorem global_lemma_A {B : GBoard} {r : Nat} (hC : IsClearG B r) (who : Bool) :
    GHasFour B who ↔ GHasFour (stretchBoardG B r hC) who := by
  constructor
  · rintro (⟨c, y, h⟩ | ⟨c, hc, y, h⟩ | ⟨c, hc, y, h⟩ | ⟨c, hc, y, h⟩)
    · rcases four_window_forward hC who (by omega) h with h1 | h2
      · exact Or.inl ⟨c, y, h1⟩
      · exact Or.inl ⟨c, y + 2, h2⟩
    · rcases four_window_forward hC who (by omega) h with h1 | h2
      · exact Or.inr (Or.inl ⟨c, hc, y, h1⟩)
      · exact Or.inr (Or.inl ⟨c, hc, y + 2, h2⟩)
    · rcases four_window_forward hC who (by omega) h with h1 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc, y, h1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc, y + 2, h2⟩))
    · rcases four_window_forward hC who (by omega) h with h1 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨c, hc, y, h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, hc, y + 2, h2⟩))
  · rintro (⟨c, y, h⟩ | ⟨c, hc, y, h⟩ | ⟨c, hc, y, h⟩ | ⟨c, hc, y, h⟩)
    · rcases four_window_backward hC who (by omega) h with h1 | ⟨hm, h2⟩
      · exact Or.inl ⟨c, y, h1⟩
      · refine Or.inl ⟨c, y - 2, ?_⟩
        simpa [show y - 2 + 1 = y + 1 - 2 by omega, show y - 2 + 2 = y + 2 - 2 by omega,
               show y - 2 + 3 = y + 3 - 2 by omega] using h2
    · rcases four_window_backward hC who (by omega) h with h1 | ⟨_, h2⟩
      · exact Or.inr (Or.inl ⟨c, hc, y, h1⟩)
      · exact Or.inr (Or.inl ⟨c, hc, y - 2, h2⟩)
    · rcases four_window_backward hC who (by omega) h with h1 | ⟨hm, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc, y, h1⟩))
      · refine Or.inr (Or.inr (Or.inl ⟨c, hc, y - 2, ?_⟩))
        simpa [show y - 2 + 1 = y + 1 - 2 by omega, show y - 2 + 2 = y + 2 - 2 by omega,
               show y - 2 + 3 = y + 3 - 2 by omega] using h2
    · rcases four_window_backward hC who (by omega) h with h1 | ⟨hm, h2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨c, hc, y, h1⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨c, hc, y - 2, ?_⟩))
        simpa [show y - 2 + 3 = y + 3 - 2 by omega, show y - 2 + 2 = y + 2 - 2 by omega,
               show y - 2 + 1 = y + 1 - 2 by omega] using h2

-- ============================================================================
-- ConeG ⊆ ConeC Bridge
-- ============================================================================

theorem clearG_no_marks_in_band {B : GBoard} {r : Nat} (hC : IsClearG B r) (c : Fin 6)
    (hT : r + 3 ≤ (B.cols c).length) {y1 : Nat} (hy1 : r ≤ y1) (hy2 : y1 ≤ r + 3) :
    ¬ isMark1 B.h (B.cols c) y1 := by
  have hbounds := clearG_bounds hC
  have hcLe := B.hLe c
  rintro (⟨_, _, hneq⟩ | hh1 | hh2)
  · apply hneq
    obtain ⟨y0, rfl⟩ : ∃ y0, y1 = y0 + 3 := ⟨y1 - 3, by omega⟩
    have hper := clearG_tall_period2 hC c hT (i := y0 + 2) (by omega) (by omega)
    have hy1_pos : ¬ ((↑(y0 + 3) : Int) ≤ 0) := by omega
    have hy2_pos : ¬ ((↑(y0 + 3) : Int) - 2 ≤ 0) := by omega
    have h1 : (((y0 + 3 : Nat) : Int) - 1) = ((y0 + 2 : Nat) : Int) := by omega
    have h2 : (((y0 + 3 : Nat) : Int) - 2 - 1) = ((y0 : Nat) : Int) := by omega
    unfold cvalCode
    simp only [Int.ofNat_eq_natCast, hy1_pos, hy2_pos, ↓reduceIte, h1, h2, Int.toNat_natCast]
    rw [show y0 + 2 - 2 = y0 by omega] at hper
    rw [hper]
  · omega
  · omega

theorem global_shape_envelope_valid {r : Nat} (hr : 3 ≤ r) {X : Shape}
    (hEnv : ∀ c : Fin 6, (X c).l ≤ r - 1 ∧ r + 4 ≤ (X c).u) :
    ValidShape X := by
  refine ⟨?_, ?_⟩
  · intro c; have hc := hEnv c; omega
  · intro c1 c2 hlt hdiff; have h1 := hEnv c1; have h2 := hEnv c2; omega

-- ============================================================================
-- Global Play & Global Lemma B (`variantsG` completeness)
-- ============================================================================

def playColG (B : GBoard) (c : Fin 6) (who : Bool) (hLeg : (B.cols c).length < B.h) : GBoard :=
  { h := B.h
    cols := fun i => if i = c then B.cols c ++ [who] else B.cols i
    hLe := by
      intro i
      by_cases hi : i = c
      · subst hi; simp; omega
      · simp [hi, B.hLe i] }

inductive GCone : GBoard → GBoard → Prop where
  | refl (B : GBoard) : GCone B B
  | step {A R : GBoard} (hCone : GCone A R) {r : Nat} (hC : IsClearG R r) :
      GCone A (stretchBoardG R r hC)

private theorem cellAt_append_lt {s : List Bool} {x : Bool} {i : Nat} (hi : i < s.length) :
    cellAt (s ++ [x]) i = cellAt s i := by
  unfold cellAt
  rw [List.getElem?_append_left hi]

theorem clearG_after_play_of_ne {B : GBoard} {r : Nat} (hC : IsClearG B r)
    {c : Fin 6} (hLeg : (B.cols c).length < B.h) (who : Bool)
    (hne : r ≠ (B.cols c).length + 3) :
    IsClearG (playColG B c who hLeg) r := by
  have hbounds := clearG_bounds hC
  have hnotC := hC.2 (B.cols c).length (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
  have hcDich := clearG_col_dichotomy hC c
  refine ⟨hC.1, fun ℓ hL => ?_⟩
  rcases hL with rfl | rfl | ⟨c', hc'⟩ | ⟨c', hdef⟩
  · exact hC.2 0 (Or.inl rfl)
  · exact hC.2 B.h (Or.inr (Or.inl rfl))
  · by_cases heqc : c' = c
    · subst heqc
      unfold playColG at hc'
      simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hc'
      rcases hcDich with hS | hT
      · right; omega
      · left; omega
    · dsimp only [playColG] at hc'
      rw [ite_eq_right heqc] at hc'
      exact hC.2 ℓ (Or.inr (Or.inr (Or.inl ⟨c', hc'⟩)))
  · by_cases heqc : c' = c
    · subst heqc
      unfold playColG IsDefect at hdef
      simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hdef
      rcases hdef with ⟨hℓ1, hlt, heq⟩
      by_cases hlast : ℓ = (B.cols c').length
      · subst hlast
        rcases hcDich with hS | hT
        · right; omega
        · left; omega
      · have hltOrig : ℓ < (B.cols c').length := by omega
        rw [cellAt_append_lt (by omega), cellAt_append_lt hltOrig] at heq
        exact hC.2 ℓ (Or.inr (Or.inr (Or.inr ⟨c', ⟨hℓ1, hltOrig, heq⟩⟩)))
    · dsimp only [playColG, IsDefect] at hdef
      rw [ite_eq_right heqc] at hdef
      exact hC.2 ℓ (Or.inr (Or.inr (Or.inr ⟨c', hdef⟩)))

theorem play_stretch_commute {B : GBoard} {r : Nat} (hC : IsClearG B r)
    {c : Fin 6} (hLeg : (B.cols c).length < B.h) (who : Bool)
    (hne : r ≠ (B.cols c).length + 3) :
    let hC' := clearG_after_play_of_ne hC hLeg who hne
    have hLeg' : (stretchColG r (B.cols c)).length < B.h + 2 := by
      rcases clearG_col_dichotomy hC c with hS | hT
      · rw [stretchColG_length_short (by omega)]; omega
      · rw [stretchColG_length_tall (by have := clearG_bounds hC; omega) (by omega)]; omega
    playColG (stretchBoardG B r hC) c who hLeg' =
      stretchBoardG (playColG B c who hLeg) r hC' := by
  intro hC' hLeg'
  have hbounds := clearG_bounds hC
  have hcDich := clearG_col_dichotomy hC c
  refine GBoard.ext_cols rfl ?_
  intro i
  by_cases hi : i = c
  · subst hi
    simp only [playColG, stretchBoardG, ↓reduceIte]
    rcases hcDich with hS | hT
    · have hnot1 : ¬ (r < (B.cols i).length) := by omega
      have hnot2 : ¬ (r < (B.cols i ++ [who]).length) := by simp; omega
      unfold stretchColG
      rw [dite_eq_left (by omega), dite_eq_right hnot1, dite_eq_left (by omega), dite_eq_right hnot2]
    · have hrlt1 : r < (B.cols i).length := by omega
      have hrlt2 : r < (B.cols i ++ [who]).length := by simp; omega
      unfold stretchColG
      simp only [show 1 ≤ r by omega, hrlt1, hrlt2, ↓reduceDIte]
      have htake : (B.cols i ++ [who]).take r = (B.cols i).take r :=
        List.take_append_of_le_length (by omega)
      have hdrop : (B.cols i ++ [who]).drop r = (B.cols i).drop r ++ [who] :=
        List.drop_append_of_le_length (by omega)
      have he0 : (B.cols i ++ [who])[r]'hrlt2 = (B.cols i)[r]'hrlt1 :=
        List.getElem_append_left hrlt1
      have he1 : (B.cols i ++ [who])[r - 1]'(by simp; omega) = (B.cols i)[r - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [htake, hdrop, he0, he1]
      simp [List.append_assoc]
  · simp only [playColG, stretchBoardG, hi, ↓reduceIte]

theorem clearG_after_prestretch_play {B : GBoard} {c : Fin 6}
    (hLeg : (B.cols c).length < B.h) (who : Bool)
    (hCr : IsClearG B ((B.cols c).length + 3)) :
    let rStar := (B.cols c).length + 3
    let B' := stretchBoardG B rStar hCr
    have hLeg' : (B'.cols c).length < B'.h := by
      dsimp [B', stretchBoardG]
      rw [stretchColG_length_short (by omega)]; omega
    IsClearG (playColG B' c who hLeg') (rStar + 1) := by
  intro rStar B' hLeg'
  have hbounds := clearG_bounds hCr
  have hr0 : 1 ≤ rStar := by omega
  have hB'h : B'.h = B.h + 2 := rfl
  have hcShort : (B'.cols c).length = (B.cols c).length := by
    dsimp [B', stretchBoardG]
    exact stretchColG_length_short (by omega)
  refine ⟨by dsimp [playColG]; omega, fun ℓ hL => ?_⟩
  rcases hL with rfl | rfl | ⟨c', hc'⟩ | ⟨c', hdef⟩
  · right; omega
  · left; simp only [playColG] at *; omega
  · by_cases heqc : c' = c
    · subst heqc
      unfold playColG at hc'
      simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hc'
      rw [hcShort] at hc'
      right; omega
    · unfold playColG at hc'
      simp only [heqc, ↓reduceIte] at hc'
      dsimp [B', stretchBoardG] at hc'
      rcases clearG_col_dichotomy hCr c' with hS | hT
      · rw [stretchColG_length_short (by omega)] at hc'
        have := hCr.2 (B.cols c').length (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩)))
        right; omega
      · rw [stretchColG_length_tall hr0 (by omega)] at hc'
        have := hCr.2 (B.cols c').length (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩)))
        left; omega
  · by_cases heqc : c' = c
    · subst heqc
      unfold playColG IsDefect at hdef
      simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hdef
      rw [hcShort] at hdef
      rcases hdef with ⟨_, _, _⟩
      right; omega
    · unfold playColG IsDefect at hdef
      simp only [heqc, ↓reduceIte] at hdef
      rcases hdef with ⟨hℓ1, hlt, heq⟩
      dsimp [B', stretchBoardG] at hlt heq
      rcases clearG_col_dichotomy hCr c' with hS | hT
      · have hlenS : (stretchColG rStar (B.cols c')).length = (B.cols c').length :=
          stretchColG_length_short (by omega)
        have hltOrig : ℓ < (B.cols c').length := by omega
        have hnot : ¬ (rStar < (B.cols c').length) := by omega
        have hstrEq : stretchColG rStar (B.cols c') = B.cols c' := by
          unfold stretchColG; simp [hr0, hnot]
        rw [hstrEq] at heq
        have := hCr.2 ℓ (Or.inr (Or.inr (Or.inr ⟨c', ⟨hℓ1, hltOrig, heq⟩⟩)))
        right; omega
      · by_cases hLow : ℓ ≤ rStar - 3
        · have hltOrig : ℓ < (B.cols c').length := by omega
          have hrlt : rStar < (B.cols c').length := by omega
          rw [cellAt_stretch_lt hr0 hrlt (by omega), cellAt_stretch_lt hr0 hrlt (by omega)] at heq
          have := hCr.2 ℓ (Or.inr (Or.inr (Or.inr ⟨c', ⟨hℓ1, hltOrig, heq⟩⟩)))
          right; omega
        · by_cases hMid : ℓ ≤ rStar + 2
          · exfalso
            rw [stretchColG_low_eq hCr c' (y := ℓ - 1) (by omega),
                stretchColG_low_eq hCr c' (y := ℓ) (by omega)] at heq
            exact clearG_tall_alt hCr c' hT (i := ℓ) (by omega) (by omega) heq
          · by_cases hR3 : ℓ = rStar + 3
            · exfalso
              subst hR3
              have htmp1 : rStar + 3 - 1 = rStar + 2 := by omega
              have htmp2 : rStar + 3 - 2 = rStar + 1 := by omega
              rw [htmp1] at heq
              rw [stretchColG_low_eq hCr c' (y := rStar + 2) (by omega)] at heq
              rw [stretchColG_high_eq hCr c' (y := rStar + 3) (by omega)] at heq
              rw [htmp2] at heq
              exact clearG_tall_alt hCr c' hT (i := rStar + 2) (by omega) (by omega) heq.symm
            · have hrlt : rStar < (B.cols c').length := by omega
              have hlenT : (stretchColG rStar (B.cols c')).length = (B.cols c').length + 2 :=
                stretchColG_length_tall hr0 hrlt
              have hltOrig : ℓ - 2 < (B.cols c').length := by omega
              rw [stretchColG_high_eq hCr c' (y := ℓ - 1) (by omega),
                  stretchColG_high_eq hCr c' (y := ℓ) (by omega)] at heq
              have hsub : ℓ - 1 - 2 = ℓ - 2 - 1 := by omega
              rw [hsub] at heq
              have := hCr.2 (ℓ - 2) (Or.inr (Or.inr (Or.inr ⟨c', ⟨by omega, hltOrig, heq⟩⟩)))
              left; omega

end PairLeaf180

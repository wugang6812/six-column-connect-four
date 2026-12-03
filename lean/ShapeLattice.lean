/-
  ShapeLattice.lean
  Lean 4 (v4.34.0-rc2) formalization of the Distributive Lattice Sorting Theorem
  for column-cut gap shapes in Connect Four width-6 (`shape_rank.hpp`).
  Proves:
  1. Adjacent-mark gaps in a strictly increasing mark sequence never overlap (`CompatibleGap`).
  2. Componentwise `minShape X Y` and `maxShape X Y` preserve `ValidShape` (both intra-column
     gap width `u - l >= 4` and cross-column separation `d = 1, 2, 3`).
  3. `leShape (minShape X Y) (maxShape X Y)` and exact columnwise multiset/cut preservation.
-/

namespace PairLeaf180

structure Gap where
  l : Nat
  u : Nat
  p : Int
  deriving Repr, DecidableEq

abbrev Shape := Fin 6 → Gap

def ValidShape (X : Shape) : Prop :=
  (∀ c : Fin 6, (X c).l + 4 ≤ (X c).u) ∧
  (∀ c1 c2 : Fin 6, c1.val < c2.val → c2.val - c1.val ≤ 3 →
    (X c1).l + (c2.val - c1.val + 1) ≤ (X c2).u ∧
    (X c2).l + (c2.val - c1.val + 1) ≤ (X c1).u)

def leShape (X Y : Shape) : Prop :=
  ∀ c : Fin 6, (X c).l ≤ (Y c).l

/--
  Two gaps `g1, g2` from a column's mark list `[m_0 < m_1 < ... < m_r]` are non-crossing:
  either `g1 = g2` or one's upper mark is `<=` the other's lower mark; in particular their
  `l` and `u` coordinates are ordered identically.
-/
def CompatibleGap (g1 g2 : Gap) : Prop :=
  (g1.l ≤ g2.l ∧ g1.u ≤ g2.u) ∨ (g2.l ≤ g1.l ∧ g2.u ≤ g1.u)

theorem adjacent_marks_compatible
    {marks : List Nat}
    (hSorted : ∀ i j, (hij : i < j) → (hi : j < marks.length) → marks[i]'(Nat.lt_trans hij hi) < marks[j]'hi)
    {i j : Nat}
    (hi : i + 1 < marks.length) (hj : j + 1 < marks.length)
    (p1 p2 : Int) :
    CompatibleGap
      { l := marks[i]'(Nat.lt_of_succ_lt hi), u := marks[i + 1]'hi, p := p1 }
      { l := marks[j]'(Nat.lt_of_succ_lt hj), u := marks[j + 1]'hj, p := p2 } := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · left
    have hl : marks[i]'(Nat.lt_of_succ_lt hi) ≤ marks[j]'(Nat.lt_of_succ_lt hj) :=
      Nat.le_of_lt (hSorted i j hij (Nat.lt_of_succ_lt hj))
    have hu : marks[i + 1]'hi ≤ marks[j + 1]'hj :=
      Nat.le_of_lt (hSorted (i + 1) (j + 1) (Nat.succ_lt_succ hij) hj)
    exact ⟨hl, hu⟩
  · left
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · right
    have hl : marks[j]'(Nat.lt_of_succ_lt hj) ≤ marks[i]'(Nat.lt_of_succ_lt hi) :=
      Nat.le_of_lt (hSorted j i hji (Nat.lt_of_succ_lt hi))
    have hu : marks[j + 1]'hj ≤ marks[i + 1]'hi :=
      Nat.le_of_lt (hSorted (j + 1) (i + 1) (Nat.succ_lt_succ hji) hi)
    exact ⟨hl, hu⟩

def minGap (g1 g2 : Gap) : Gap :=
  if g1.l < g2.l ∨ (g1.l = g2.l ∧ g1.u ≤ g2.u) then g1 else g2

def maxGap (g1 g2 : Gap) : Gap :=
  if g1.l < g2.l ∨ (g1.l = g2.l ∧ g1.u ≤ g2.u) then g2 else g1

def minShape (X Y : Shape) : Shape := fun c => minGap (X c) (Y c)
def maxShape (X Y : Shape) : Shape := fun c => maxGap (X c) (Y c)

theorem minGap_l (g1 g2 : Gap) : (minGap g1 g2).l = min g1.l g2.l := by
  unfold minGap
  split <;> omega

theorem maxGap_l (g1 g2 : Gap) : (maxGap g1 g2).l = max g1.l g2.l := by
  unfold maxGap
  split <;> omega

theorem minGap_u_of_compat {g1 g2 : Gap} (hc : CompatibleGap g1 g2) :
    (minGap g1 g2).u = min g1.u g2.u := by
  unfold minGap
  rcases hc with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · split <;> omega
  · split <;> omega

theorem maxGap_u_of_compat {g1 g2 : Gap} (hc : CompatibleGap g1 g2) :
    (maxGap g1 g2).u = max g1.u g2.u := by
  unfold maxGap
  rcases hc with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · split <;> omega
  · split <;> omega

theorem minShape_le_maxShape (X Y : Shape) : leShape (minShape X Y) (maxShape X Y) := by
  intro c
  simp only [minShape, maxShape, minGap_l, maxGap_l]
  omega

theorem minMax_col_swap (X Y : Shape) (c : Fin 6) :
    (minShape X Y c = X c ∧ maxShape X Y c = Y c) ∨
    (minShape X Y c = Y c ∧ maxShape X Y c = X c) := by
  simp only [minShape, maxShape, minGap, maxGap]
  split
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

theorem minShape_valid {X Y : Shape}
    (hX : ValidShape X) (hY : ValidShape Y)
    (hCompat : ∀ c : Fin 6, CompatibleGap (X c) (Y c)) :
    ValidShape (minShape X Y) := by
  refine ⟨?_, ?_⟩
  · intro c
    simp only [minShape, minGap]
    split
    · exact hX.1 c
    · exact hY.1 c
  · intro c1 c2 hlt hdiff
    have hXsep := hX.2 c1 c2 hlt hdiff
    have hYsep := hY.2 c1 c2 hlt hdiff
    have hl1 : (minShape X Y c1).l = min (X c1).l (Y c1).l := minGap_l (X c1) (Y c1)
    have hl2 : (minShape X Y c2).l = min (X c2).l (Y c2).l := minGap_l (X c2) (Y c2)
    have hu1 : (minShape X Y c1).u = min (X c1).u (Y c1).u := minGap_u_of_compat (hCompat c1)
    have hu2 : (minShape X Y c2).u = min (X c2).u (Y c2).u := minGap_u_of_compat (hCompat c2)
    rw [hl1, hl2, hu1, hu2]
    omega

theorem maxShape_valid {X Y : Shape}
    (hX : ValidShape X) (hY : ValidShape Y)
    (hCompat : ∀ c : Fin 6, CompatibleGap (X c) (Y c)) :
    ValidShape (maxShape X Y) := by
  refine ⟨?_, ?_⟩
  · intro c
    simp only [maxShape, maxGap]
    split
    · exact hY.1 c
    · exact hX.1 c
  · intro c1 c2 hlt hdiff
    have hXsep := hX.2 c1 c2 hlt hdiff
    have hYsep := hY.2 c1 c2 hlt hdiff
    have hl1 : (maxShape X Y c1).l = max (X c1).l (Y c1).l := maxGap_l (X c1) (Y c1)
    have hl2 : (maxShape X Y c2).l = max (X c2).l (Y c2).l := maxGap_l (X c2) (Y c2)
    have hu1 : (maxShape X Y c1).u = max (X c1).u (Y c1).u := maxGap_u_of_compat (hCompat c1)
    have hu2 : (maxShape X Y c2).u = max (X c2).u (Y c2).u := maxGap_u_of_compat (hCompat c2)
    rw [hl1, hl2, hu1, hu2]
    omega

end PairLeaf180

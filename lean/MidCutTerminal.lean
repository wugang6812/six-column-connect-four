import MidCutStab

/-!
# Middle-cut transfer, part 6: terminal White fours survive at every level (K1b)

A White four window of the level-0 terminal position `N` survives in every image `img j N cs m` (`j ≥ 1`, any
fill) when every cell keeps its colour at its own row (`Keep0`) or every cell keeps its colour after the uniform
shift by `2j` (`Keep2`).  Both rules are finite conditions on `N` (no `j` inside), checked once.
-/

namespace PairLeaf180.MidCut

open SW

def pairColor (p0 p1 : Bool) (t : Nat) : Bool := if t % 2 = 1 then p0 else p1

theorem pairCell_eq (p0 p1 : Bool) (t : Nat) : pairCell p0 p1 t = .stone (pairColor p0 p1 t) := rfl

/-- cell `(c, y)` keeps its row in every image -/
def Keep0 (N : Pos) (cs : CutState) (c : Col) (y : Nat) : Prop :=
  match cs c with
  | none => True
  | some (r, p0, p1) => y ≤ r ∨
      (pairColor p0 p1 (y - r) = true ∧ ∀ t, 1 ≤ t → r + 2 * t < y → (N.col c).read (y - 2 * t) = .stone true)

/-- cell `(c, y)` keeps its colour after the shift by `2j` in every image -/
def Keep2 (N : Pos) (cs : CutState) (c : Col) (y : Nat) : Prop :=
  match cs c with
  | none => False
  | some (r, p0, p1) => r + 1 < (N.col c).top ∧ (r < y ∨
      (pairColor p0 p1 (y + r) = true ∧ ∀ t, 1 ≤ t → y + 2 * t ≤ r → (N.col c).read (y + 2 * t) = .stone true))

theorem keep0_read {j : Nat} (hj : 1 ≤ j) {N : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {y : Nat}
    (g : Good N cs) (hy : (N.col c).read y = .stone true) (hk : Keep0 N cs c y) :
    (imgCol j N cs m c).read y = .stone true := by
  have below_top : y < (N.col c).top := by
    by_cases hh : y < (N.col c).top
    · exact hh
    · exfalso; rw [(g.stack c).air y (by omega)] at hy; cases hy
  unfold imgCol
  unfold Keep0 at hk
  cases h : cs c with
  | none => simpa [h] using hy
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [h] at hk
    simp only at hk ⊢
    simp only [imgAxis]
    by_cases a : y ≤ r
    · rw [if_pos a]; exact hy
    · rw [if_neg a]
      rcases hk with le | ⟨pc, rest⟩
      · exact absurd le a
      · by_cases b : y ≤ r + 2 * fillOf j N cs m c
        · rw [if_pos b, pairCell_eq, pc]
        · rw [if_neg b]
          have f1 : 1 ≤ fillOf j N cs m c := by
            unfold fillOf; rw [h]; simp only
            split
            · -- parked: rows above r are air in `N`, contradiction with the stone at `y`
              rename_i top; omega
            · exact hj
          exact rest _ f1 (by omega)

theorem keep2_read {j : Nat} (hj : 1 ≤ j) {N : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {y : Nat}
    (hy : (N.col c).read y = .stone true) (hk : Keep2 N cs c y) :
    (imgCol j N cs m c).read (y + 2 * j) = .stone true := by
  unfold imgCol
  unfold Keep2 at hk
  cases h : cs c with
  | none => rw [h] at hk; exact hk.elim
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [h] at hk
    simp only at hk ⊢
    obtain ⟨passed, rest⟩ := hk
    have fj : fillOf j N cs m c = j := by
      unfold fillOf; rw [h]; simp only; rw [if_neg (by omega)]
    rw [fj]
    simp only [imgAxis]
    by_cases ry : r < y
    · have a : ¬ y + 2 * j ≤ r := by omega
      have b : ¬ y + 2 * j ≤ r + 2 * j := by omega
      rw [if_neg a, if_neg b]
      have : y + 2 * j - 2 * j = y := by omega
      rw [this]; exact hy
    · rcases rest with up | ⟨pc, low⟩
      · exact absurd up ry
      · by_cases a : y + 2 * j ≤ r
        · rw [if_pos a]
          exact low j hj a
        · have b : y + 2 * j ≤ r + 2 * j := by omega
          rw [if_neg a, if_pos b, pairCell_eq]
          have par : pairColor p0 p1 (y + 2 * j - r) = pairColor p0 p1 (y + r) := by
            unfold pairColor
            have : (y + 2 * j - r) % 2 = (y + r) % 2 := by omega
            rw [this]
          rw [par, pc]

/-- A terminal White four of `N` whose cells all satisfy `Keep0` is a White four of every image. -/
theorem terminal_keep0 {j : Nat} (hj : 1 ≤ j) {N : Pos} {cs : CutState} {m : Col → Nat} (g : Good N cs)
    {wc : Slot → Col} {off : Slot → Nat} {base : Nat} (pat : Pattern wc off) (pos : 0 < base)
    (cells : ∀ i, base + off i ≤ N.h ∧ (N.col (wc i)).read (base + off i) = .stone true)
    (keep : ∀ i, Keep0 N cs (wc i) (base + off i)) : Four (img j N cs m) true :=
  ⟨wc, off, base, pat, pos, fun i => ⟨by
      have := (cells i).1; change base + off i ≤ N.h + 2 * j; omega,
    keep0_read hj g (cells i).2 (keep i)⟩⟩

/-- A terminal White four whose cells all satisfy `Keep2` reappears `2j` rows higher in every image. -/
theorem terminal_keep2 {j : Nat} (hj : 1 ≤ j) {N : Pos} {cs : CutState} {m : Col → Nat}
    {wc : Slot → Col} {off : Slot → Nat} {base : Nat} (pat : Pattern wc off) (pos : 0 < base)
    (cells : ∀ i, base + off i ≤ N.h ∧ (N.col (wc i)).read (base + off i) = .stone true)
    (keep : ∀ i, Keep2 N cs (wc i) (base + off i)) : Four (img j N cs m) true :=
  ⟨wc, off, base + 2 * j, pat, by omega, fun i => ⟨by
      have := (cells i).1; change base + 2 * j + off i ≤ N.h + 2 * j; omega,
    by
      have e : base + 2 * j + off i = base + off i + 2 * j := by omega
      rw [e]; exact keep2_read hj (cells i).2 (keep i)⟩⟩

end PairLeaf180.MidCut

import MidCutChain

/-!
# Middle-cut transfer, part 2: the image of a column and its interaction with moves

`imgAxis s r p0 p1 k` inserts `k` virtual pairs `(p0, p1)` (lower cell `p0`) right above row `r` of the
column `s` (one-based rows).  A column whose cut is undeclared has `k = 0`; a column that already passed its
cut has `k = j` at level `j`; a column parked exactly at its cut (`r + 1 = s.top`) has `k = m`, the number of
virtual pairs filled so far.

Main facts (all for `Stack` columns):
* `imgAxis_zero`        : no pairs, no change;
* `imgAxis_stack`       : the image is again a stack;
* `put_imgAxis`         : a move on top of a column commutes with the insertion (regular moves, also the
                          first move above a full block of a parked column);
* `block_entry`         : on a parked column, Black on the lower cell and White on the upper cell of the next
                          pair turn the `k`-image into the `(k+1)`-image (block entry + claim-even answer);
* `freeze_entry`        : the special case `k = 0`, used when White answers a Black move by declaring the cut;
* `black_stone_prefix`  : on a parked column every Black stone of the `m`-image is a Black stone of the
                          `k`-image for `m ≤ k` when `p0 = false` (Black lower cell): the completion contains
                          all Black stones.
-/

namespace PairLeaf180.MidCut

open SW

/-- Colour of the `t`-th inserted row (`t ≥ 1`): odd `t` is the lower cell `p0`, even `t` the upper `p1`. -/
def pairCell (p0 p1 : Bool) (t : Nat) : Cell := .stone (if t % 2 = 1 then p0 else p1)

def imgAxis (s : Axis) (r : Nat) (p0 p1 : Bool) (k : Nat) : Axis :=
  ⟨s.top + 2 * k, fun y => if y ≤ r then s.read y else if y ≤ r + 2 * k then pairCell p0 p1 (y - r)
    else s.read (y - 2 * k)⟩

theorem imgAxis_zero (s : Axis) (r : Nat) (p0 p1 : Bool) : imgAxis s r p0 p1 0 = s := by
  apply Axis.ext
  · simp [imgAxis]
  · funext y
    simp only [imgAxis, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    by_cases h : y ≤ r <;> simp [h]

theorem imgAxis_stack {s : Axis} (hs : Stack s) {r : Nat} (hr : r < s.top) (p0 p1 : Bool) (k : Nat) :
    Stack (imgAxis s r p0 p1 k) := by
  have pos := hs.positive
  refine ⟨by simp [imgAxis]; omega, ?_, ?_, ?_⟩
  · simp [imgAxis, hs.floor]
  · intro y y0 yt
    simp only [imgAxis] at yt ⊢
    by_cases a : y ≤ r
    · simp only [a, if_true]; exact hs.material y y0 (by omega)
    · by_cases b : y ≤ r + 2 * k
      · simp only [a, b, if_false, if_true, pairCell]; exact ⟨_, rfl⟩
      · simp only [a, b, if_false]; exact hs.material (y - 2 * k) (by omega) (by omega)
  · intro y yt
    simp only [imgAxis] at yt ⊢
    have a : ¬ y ≤ r := by omega
    have b : ¬ y ≤ r + 2 * k := by omega
    simp only [a, b, if_false]
    exact hs.air _ (by omega)

/-- A move on top of the column commutes with the insertion below it. -/
theorem put_imgAxis {s : Axis} {r : Nat} (hr : r < s.top) (p0 p1 : Bool) (k : Nat) (x : Bool) :
    imgAxis (putAxis s x) r p0 p1 k = putAxis (imgAxis s r p0 p1 k) x := by
  apply Axis.ext
  · simp [imgAxis, putAxis]; omega
  · funext y
    simp only [imgAxis, putAxis, pairCell]
    (repeat' split) <;> first | rfl | (exfalso; omega)

/-- Block entry on a parked column: Black's stone on the lower cell, White's claim on the upper cell. -/
theorem block_entry {s : Axis} {r : Nat} (park : r + 1 = s.top) (hs : Stack s) (p0 p1 : Bool) (k : Nat) :
    putAxis (putAxis (imgAxis s r p0 p1 k) p0) p1 = imgAxis s r p0 p1 (k + 1) := by
  apply Axis.ext
  · simp [imgAxis, putAxis]; omega
  · funext y
    dsimp only [imgAxis, putAxis, pairCell]
    by_cases e1 : y = s.top + 2 * k + 1
    · have a : ¬ y ≤ r := by omega
      have b : y ≤ r + 2 * (k + 1) := by omega
      have t : ¬ (y - r) % 2 = 1 := by omega
      rw [if_pos e1, if_neg a, if_pos b, if_neg t]
    · rw [if_neg e1]
      by_cases e0 : y = s.top + 2 * k
      · have a : ¬ y ≤ r := by omega
        have b : y ≤ r + 2 * (k + 1) := by omega
        have t : (y - r) % 2 = 1 := by omega
        rw [if_pos e0, if_neg a, if_pos b, if_pos t]
      · rw [if_neg e0]
        by_cases a : y ≤ r
        · rw [if_pos a, if_pos a]
        · rw [if_neg a, if_neg a]
          by_cases b : y ≤ r + 2 * k
          · have b' : y ≤ r + 2 * (k + 1) := by omega
            rw [if_pos b, if_pos b']
          · have b' : ¬ y ≤ r + 2 * (k + 1) := by omega
            rw [if_neg b, if_neg b', hs.air _ (by omega), hs.air _ (by omega)]

/-- Declaring the cut at the current height turns Black's move and White's claim into the first pair. -/
theorem freeze_entry {s : Axis} (hs : Stack s) (p0 p1 : Bool) :
    putAxis (putAxis s p0) p1 = imgAxis s (s.top - 1) p0 p1 1 := by
  have pos := hs.positive
  have h := block_entry (r := s.top - 1) (by omega) hs p0 p1 0
  simpa [imgAxis_zero] using h

/-- On a parked column with Black lower cell, the Black stones of a partial fill are among those of any
    fuller fill (in particular the completion). -/
theorem black_stone_prefix {s : Axis} {r : Nat} (park : r + 1 = s.top) (hs : Stack s) (p1 : Bool)
    {m k : Nat} (hmk : m ≤ k) (y : Nat) :
    (imgAxis s r false p1 m).read y = .stone false → (imgAxis s r false p1 k).read y = .stone false := by
  simp only [imgAxis]
  intro h
  by_cases a : y ≤ r
  · simpa [a] using h
  · by_cases b : y ≤ r + 2 * m
    · have : y ≤ r + 2 * k := by omega
      simpa [a, b, this] using h
    · have air : s.read (y - 2 * m) = .air := hs.air _ (by omega)
      simp [a, b, air] at h

end PairLeaf180.MidCut

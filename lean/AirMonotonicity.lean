/-
  AirMonotonicity.lean
  Lean 4 (v4.34.0-rc2) formalization of Claude's Air Monotonicity Lemma:
  If `H` is even, every column has height `ht c + 2 <= H`, and matching `M` witnesses
  `PairLeaf` on board `b` at height `H`, then the SAME matching `M` witnesses `PairLeaf`
  on board `b` at height `H + 2`.
-/

namespace PairLeaf180

structure Board6 where
  ht : Fin 6 → Nat
  stoneB : Fin 6 → Nat → Bool

def isWhiteStone (b : Board6) (c : Fin 6) (y : Nat) : Prop :=
  y < b.ht c ∧ b.stoneB c y = false

def isBlackStone (b : Board6) (c : Fin 6) (y : Nat) : Prop :=
  y < b.ht c ∧ b.stoneB c y = true

def isUpperVert (H : Nat) (b : Board6) (c : Fin 6) (y : Nat) : Prop :=
  b.ht c + b.ht c % 2 ≤ y ∧ y < H ∧ y % 2 = 1

def isLowerVert (H : Nat) (b : Board6) (c : Fin 6) (y : Nat) : Prop :=
  b.ht c + b.ht c % 2 ≤ y ∧ y < H ∧ y % 2 = 0

def isCrossCell (b : Board6) (c : Fin 6) (y : Nat) : Prop :=
  b.ht c % 2 = 1 ∧ y = b.ht c

structure CrossPairing (b : Board6) where
  partner : Fin 6 → Fin 6
  partner_invol : ∀ c, b.ht c % 2 = 1 → partner (partner c) = c
  partner_ne : ∀ c, b.ht c % 2 = 1 → partner c ≠ c
  partner_odd : ∀ c, b.ht c % 2 = 1 → b.ht (partner c) % 2 = 1

def ValidOrient (b : Board6) (M : CrossPairing b) (orient : Fin 6 → Bool) : Prop :=
  ∀ c, b.ht c % 2 = 1 → orient (M.partner c) = !(orient c)

def Wfull (H : Nat) (b : Board6) (orient : Fin 6 → Bool) (c : Fin 6) (y : Nat) : Prop :=
  isWhiteStone b c y ∨
  isUpperVert H b c y ∨
  (isCrossCell b c y ∧ orient c = true)

def candB (H : Nat) (b : Board6) (orient : Fin 6 → Bool) (c : Fin 6) (y : Nat) : Prop :=
  isBlackStone b c y ∨
  isLowerVert H b c y ∨
  (isCrossCell b c y ∧ orient c = false)

def hasFourProp (W : Fin 6 → Nat → Prop) : Prop :=
  (∃ (c : Fin 6) (y : Nat),
    W c y ∧ W c (y + 1) ∧ W c (y + 2) ∧ W c (y + 3)) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    W ⟨c, by omega⟩ y ∧ W ⟨c + 1, by omega⟩ y ∧ W ⟨c + 2, by omega⟩ y ∧ W ⟨c + 3, by omega⟩ y) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    W ⟨c, by omega⟩ y ∧ W ⟨c + 1, by omega⟩ (y + 1) ∧ W ⟨c + 2, by omega⟩ (y + 2) ∧ W ⟨c + 3, by omega⟩ (y + 3)) ∨
  (∃ (c : Nat) (hc : c + 3 < 6) (y : Nat),
    W ⟨c, by omega⟩ (y + 3) ∧ W ⟨c + 1, by omega⟩ (y + 2) ∧ W ⟨c + 2, by omega⟩ (y + 1) ∧ W ⟨c + 3, by omega⟩ y)

theorem hasFour_mono {W1 W2 : Fin 6 → Nat → Prop}
    (hSub : ∀ c y, W1 c y → W2 c y) (h4 : hasFourProp W1) : hasFourProp W2 := by
  rcases h4 with
    ⟨c, y, h0, h1, h2, h3⟩ |
    ⟨c, hc, y, h0, h1, h2, h3⟩ |
    ⟨c, hc, y, h0, h1, h2, h3⟩ |
    ⟨c, hc, y, h0, h1, h2, h3⟩
  · exact Or.inl ⟨c, y, hSub _ _ h0, hSub _ _ h1, hSub _ _ h2, hSub _ _ h3⟩
  · exact Or.inr (Or.inl ⟨c, hc, y, hSub _ _ h0, hSub _ _ h1, hSub _ _ h2, hSub _ _ h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, y, hSub _ _ h0, hSub _ _ h1, hSub _ _ h2, hSub _ _ h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, hc, y, hSub _ _ h0, hSub _ _ h1, hSub _ _ h2, hSub _ _ h3⟩))

inductive Dir4 where
  | vert
  | horiz
  | diagUp
  | diagDown

structure Window4 where
  dir : Dir4
  baseC : Nat
  baseY : Nat
  validCol : match dir with
    | .vert => baseC < 6
    | .horiz => baseC + 3 < 6
    | .diagUp => baseC + 3 < 6
    | .diagDown => baseC + 3 < 6

def Window4.col (w : Window4) (k : Fin 4) : Fin 6 :=
  match w with
  | ⟨.vert, bc, _, h⟩ => ⟨bc, h⟩
  | ⟨.horiz, bc, _, h⟩ => ⟨bc + k.val, by omega⟩
  | ⟨.diagUp, bc, _, h⟩ => ⟨bc + k.val, by omega⟩
  | ⟨.diagDown, bc, _, h⟩ => ⟨bc + k.val, by omega⟩

def Window4.row (w : Window4) (k : Fin 4) : Nat :=
  match w.dir with
  | .vert => w.baseY + k.val
  | .horiz => w.baseY
  | .diagUp => w.baseY + k.val
  | .diagDown => w.baseY + (3 - k.val)

def ValidGravityLast (b : Board6) (w : Window4) (last : Fin 4) : Prop :=
  b.ht (w.col last) ≤ w.row last ∧
  ∀ k : Fin 4, b.ht (w.col k) ≤ w.row k → w.col k = w.col last → w.row k ≤ w.row last

/--
  Forced White cells prior to (or triggered by) Black completing window `w` at final move `last`,
  under cross-group orientation `orient`.
  Matches `checkMatching192` lines 216-247 (`PAIRLEAF_THEORY_ZH.md` Section 3).
-/
def forcedWhite (H : Nat) (b : Board6) (M : CrossPairing b) (orient : Fin 6 → Bool)
    (w : Window4) (last : Fin 4) (c : Fin 6) (y : Nat) : Prop :=
  isWhiteStone b c y ∨
  (isUpperVert H b c y ∧
    ∃ k : Fin 4, w.col k = c ∧ b.ht c ≤ w.row k ∧
      (y < w.row k ∨ (k ≠ last ∧ b.ht c + b.ht c % 2 ≤ w.row k ∧ y ≤ w.row k + 1))) ∨
  (isCrossCell b c y ∧ orient c = true ∧
    ∃ k : Fin 4,
      (w.col k = c ∨ w.col k = M.partner c) ∧
      ((b.ht (w.col k) < w.row k) ∨
       (w.row k = b.ht (w.col k) ∧ b.ht (w.col k) % 2 = 1 ∧ k ≠ last)))

def PairLeafProp (H : Nat) (b : Board6) (M : CrossPairing b) : Prop :=
  H % 2 = 0 ∧
  (∀ c : Fin 6, b.ht c ≤ H) ∧
  (∀ orient, ValidOrient b M orient →
    hasFourProp (Wfull H b orient) ∧
    ∀ (w : Window4),
      (∀ k : Fin 4, candB H b orient (w.col k) (w.row k)) →
      (∃ k : Fin 4, b.ht (w.col k) ≤ w.row k) ∧
      ∀ last : Fin 4, ValidGravityLast b w last →
        hasFourProp (forcedWhite H b M orient w last))

private theorem odd_row_not_candB {H : Nat} (hEven : H % 2 = 0) {b : Board6}
    (hHt : ∀ c, b.ht c + 2 ≤ H) (orient : Fin 6 → Bool) (c : Fin 6) {y : Nat}
    (hOdd : y % 2 = 1) (hHigh : H - 1 ≤ y) :
    ¬ candB (H + 2) b orient c y := by
  intro hC
  have hbc := hHt c
  rcases hC with ⟨hlt, _⟩ | ⟨_, _, hev⟩ | ⟨⟨_, heq⟩, _⟩ <;> omega

private theorem upperVert_mono {H : Nat} {b : Board6} {c : Fin 6} {y : Nat}
    (h : isUpperVert H b c y) : isUpperVert (H + 2) b c y :=
  ⟨h.1, Nat.lt_trans h.2.1 (by omega), h.2.2⟩

private theorem candB_lt_of_bound {H : Nat} {b : Board6} {orient : Fin 6 → Bool} {c : Fin 6} {y : Nat}
    (hLt : y < H) (hC : candB (H + 2) b orient c y) : candB H b orient c y := by
  rcases hC with hB | ⟨hl, _, hp⟩ | hX
  · exact Or.inl hB
  · exact Or.inr (Or.inl ⟨hl, hLt, hp⟩)
  · exact Or.inr (Or.inr hX)

private theorem forcedWhite_mono {H : Nat} {b : Board6} {M : CrossPairing b}
    {orient : Fin 6 → Bool} {w : Window4} {last : Fin 4} {c : Fin 6} {y : Nat}
    (h : forcedWhite H b M orient w last c y) :
    forcedWhite (H + 2) b M orient w last c y := by
  rcases h with hW | ⟨hU, k, hk⟩ | hX
  · exact Or.inl hW
  · exact Or.inr (Or.inl ⟨upperVert_mono hU, k, hk⟩)
  · exact Or.inr (Or.inr hX)

private theorem upperVert_Hm1 {H : Nat} (hEven : H % 2 = 0) {b : Board6}
    (hHt : ∀ c, b.ht c + 2 ≤ H) (c : Fin 6) :
    isUpperVert (H + 2) b c (H - 1) := by
  have hbc := hHt c
  refine ⟨?_, ?_, ?_⟩ <;> omega

/--
  Main Theorem (`air_monotonicity`):
  Adding 2 empty air rows above every column preserves `PairLeafProp` with the SAME matching `M`.
-/
theorem air_monotonicity {H : Nat} {b : Board6} {M : CrossPairing b}
    (hHt : ∀ c : Fin 6, b.ht c + 2 ≤ H)
    (hPL : PairLeafProp H b M) :
    PairLeafProp (H + 2) b M := by
  rcases hPL with ⟨hEven, _, hCases⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro c; have := hHt c; omega
  · intro orient hOr
    rcases hCases orient hOr with ⟨hFull, hWins⟩
    refine ⟨?_, ?_⟩
    · exact hasFour_mono (fun c y h => by
        rcases h with hW | hU | hX
        · exact Or.inl hW
        · exact Or.inr (Or.inl (upperVert_mono hU))
        · exact Or.inr (Or.inr hX)) hFull
    · intro w hCand
      -- Distinguish whether all 4 cells of `w` lie strictly below `H` or not
      by_cases hBelow : ∀ k : Fin 4, w.row k < H
      · have hCandH : ∀ k : Fin 4, candB H b orient (w.col k) (w.row k) :=
          fun k => candB_lt_of_bound (hBelow k) (hCand k)
        rcases hWins w hCandH with ⟨hEmpty, hLast⟩
        refine ⟨hEmpty, fun last hGrav => hasFour_mono (fun _ _ => forcedWhite_mono) (hLast last hGrav)⟩
      · -- At least one cell has row >= H; since `H-1` and `H+1` cannot be in `candB`,
        -- `w` MUST be a horizontal window at row `H`!
        have hGe2 : 2 ≤ H := by
          have := hHt ⟨0, by omega⟩
          omega
        have hNotOddHm1 : ∀ c, ¬ candB (H + 2) b orient c (H - 1) :=
          fun c => odd_row_not_candB hEven hHt orient c (by omega) (Nat.le_refl _)
        have hNotOddHp1 : ∀ c, ¬ candB (H + 2) b orient c (H + 1) :=
          fun c => odd_row_not_candB hEven hHt orient c (by omega) (by omega)
        -- Helper: every cell in `candB (H+2)` has row < H + 2
        have rowLtHp2 : ∀ k : Fin 4, w.row k < H + 2 := by
          intro k
          have hk := hCand k
          have hbc := hHt (w.col k)
          rcases hk with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨⟨_, heq⟩, _⟩ <;> omega
        -- Show `w.dir` must be `.horiz` and `w.baseY = H`
        rcases w with ⟨d, bc, by0, hvc⟩
        cases d with
        | vert =>
          exfalso
          have r3 : by0 + 3 < H + 2 := rowLtHp2 ⟨3, by omega⟩
          have geH : H ≤ by0 + 3 :=
            Nat.le_of_not_lt fun hlt => hBelow fun k => by simp only [Window4.row]; omega
          have exK : ∃ k : Fin 4, by0 + k.val = H - 1 := by
            by_cases h1 : by0 + 0 = H - 1
            · exact ⟨⟨0, by omega⟩, h1⟩
            · by_cases h2 : by0 + 1 = H - 1
              · exact ⟨⟨1, by omega⟩, h2⟩
              · by_cases h3 : by0 + 2 = H - 1
                · exact ⟨⟨2, by omega⟩, h3⟩
                · refine ⟨⟨3, by omega⟩, ?_⟩; omega
          rcases exK with ⟨k, hk⟩
          have hc := hCand k
          simp only [Window4.row] at hc
          rw [hk] at hc
          exact hNotOddHm1 (Window4.col ⟨Dir4.vert, bc, by0, hvc⟩ k) hc
        | diagUp =>
          exfalso
          have r3 : by0 + 3 < H + 2 := rowLtHp2 ⟨3, by omega⟩
          have geH : H ≤ by0 + 3 :=
            Nat.le_of_not_lt fun hlt => hBelow fun k => by simp only [Window4.row]; omega
          have exK : ∃ k : Fin 4, by0 + k.val = H - 1 := by
            by_cases h1 : by0 + 0 = H - 1
            · exact ⟨⟨0, by omega⟩, h1⟩
            · by_cases h2 : by0 + 1 = H - 1
              · exact ⟨⟨1, by omega⟩, h2⟩
              · by_cases h3 : by0 + 2 = H - 1
                · exact ⟨⟨2, by omega⟩, h3⟩
                · refine ⟨⟨3, by omega⟩, ?_⟩; omega
          rcases exK with ⟨k, hk⟩
          have hc := hCand k
          simp only [Window4.row] at hc
          rw [hk] at hc
          exact hNotOddHm1 (Window4.col ⟨Dir4.diagUp, bc, by0, hvc⟩ k) hc
        | diagDown =>
          exfalso
          have r0 : by0 + 3 < H + 2 := rowLtHp2 ⟨0, by omega⟩
          have geH : H ≤ by0 + 3 :=
            Nat.le_of_not_lt fun hlt => hBelow fun k => by simp only [Window4.row]; omega
          have exK : ∃ k : Fin 4, by0 + (3 - k.val) = H - 1 := by
            by_cases h0 : by0 + (3 - 0) = H - 1
            · exact ⟨⟨0, by omega⟩, h0⟩
            · by_cases h1 : by0 + (3 - 1) = H - 1
              · exact ⟨⟨1, by omega⟩, h1⟩
              · by_cases h2 : by0 + (3 - 2) = H - 1
                · exact ⟨⟨2, by omega⟩, h2⟩
                · refine ⟨⟨3, by omega⟩, ?_⟩; omega
          rcases exK with ⟨k, hk⟩
          have hc := hCand k
          simp only [Window4.row] at hc
          rw [hk] at hc
          exact hNotOddHm1 (Window4.col ⟨Dir4.diagDown, bc, by0, hvc⟩ k) hc
        | horiz =>
          have r0Lt : by0 < H + 2 := rowLtHp2 ⟨0, by omega⟩
          have r0Ge : H ≤ by0 :=
            Nat.le_of_not_lt fun hlt => hBelow fun _ => by simp only [Window4.row]; exact hlt
          have hBaseY : by0 = H := by
            by_cases heq : by0 = H
            · exact heq
            · have hHp1 : by0 = H + 1 := by omega
              exfalso
              have hc := hCand ⟨0, by omega⟩
              simp only [Window4.row] at hc
              rw [hHp1] at hc
              exact hNotOddHp1 (Window4.col ⟨Dir4.horiz, bc, by0, hvc⟩ ⟨0, by omega⟩) hc
          -- All 4 cells are at row `H`, which is empty in all columns since `ht c + 2 <= H`
          have hEmpty0 : b.ht (Window4.col ⟨Dir4.horiz, bc, by0, hvc⟩ ⟨0, by omega⟩) ≤
              Window4.row ⟨Dir4.horiz, bc, by0, hvc⟩ ⟨0, by omega⟩ := by
            have := hHt (Window4.col ⟨Dir4.horiz, bc, by0, hvc⟩ ⟨0, by omega⟩)
            simp only [Window4.row]
            omega
          refine ⟨⟨⟨0, by omega⟩, hEmpty0⟩, fun last _ => ?_⟩
          -- Forced white contains horizontal 4-in-a-row at row `H - 1` across columns `bc .. bc + 3`
          refine Or.inr (Or.inl ⟨bc, hvc, H - 1, ?_, ?_, ?_, ?_⟩)
          · refine Or.inr (Or.inl ⟨upperVert_Hm1 hEven hHt ⟨bc, by omega⟩, ⟨0, by omega⟩, ?_⟩)
            have hbc := hHt ⟨bc, by omega⟩
            refine ⟨rfl, by simp [Window4.row]; omega, Or.inl (by simp [Window4.row]; omega)⟩
          · refine Or.inr (Or.inl ⟨upperVert_Hm1 hEven hHt ⟨bc + 1, by omega⟩, ⟨1, by omega⟩, ?_⟩)
            have hbc := hHt ⟨bc + 1, by omega⟩
            refine ⟨rfl, by simp [Window4.row]; omega, Or.inl (by simp [Window4.row]; omega)⟩
          · refine Or.inr (Or.inl ⟨upperVert_Hm1 hEven hHt ⟨bc + 2, by omega⟩, ⟨2, by omega⟩, ?_⟩)
            have hbc := hHt ⟨bc + 2, by omega⟩
            refine ⟨rfl, by simp [Window4.row]; omega, Or.inl (by simp [Window4.row]; omega)⟩
          · refine Or.inr (Or.inl ⟨upperVert_Hm1 hEven hHt ⟨bc + 3, by omega⟩, ⟨3, by omega⟩, ?_⟩)
            have hbc := hHt ⟨bc + 3, by omega⟩
            refine ⟨rfl, by simp [Window4.row]; omega, Or.inl (by simp [Window4.row]; omega)⟩

end PairLeaf180

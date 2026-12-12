/-
  OddAirMonotonicity.lean
  Exact Air Monotonicity Theorem for All-Odd-Heights 6-Column Connect Four OddPairLeaf certificates:

  If `H % 2 = 1`, `∀ c, (cols c).length + 4 ≤ H`, and `oddPairLeafCheck H cols spec = true`,
  then for ALL `n : Nat`, `oddPairLeafCheck (H + 2 * n) cols spec = true` with the SAME `spec`.
  Consequently, on any live physical WTM position `p` with `∀ c, (p.col c).top - 1 + 4 ≤ p.h`,
  `oddPairLeafCheck p.h (posToCols p) spec = true` implies `∀ n : Nat, BWin true (airExtendPos p n)`.

  Covers all 3 OddLeafKinds: Kind 1 (MultiCap + Timing), Kind 2A (StackedOddCol odd0/even0),
  and Kind 2B (StackedOddCol even0/odd0). Zero `sorry`, zero custom axioms.
-/

import OddPairLeaf

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

-- ============================================================================
-- 1. Invariance of Static Black Threats & Threat Caps under Air Extension
-- ============================================================================

/-- If every column has at least 4 rows of headroom below `H`, then every static Black threat
    even on height `H + 2` must lie at row `y ≤ H - 4`. -/
theorem staticBlackThreat_le_sub4 {H : Nat} {cols : Col → List Bool} {c : Col} {y : Nat}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (hThr : StaticBlackThreat (H + 2) cols c y) :
    y + 4 ≤ H := by
  obtain ⟨_, _, w, k, _, hrow, hall⟩ := hThr
  obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
  simp only [Encoding.win_row] at hrow
  have hOther (j : Fin 4) (hjk : j ≠ k) : baseY + a.dy j + 5 ≤ H := by
    have hb := hall j hjk
    have hlt := cellIsBlack_lt hb
    simp only [Encoding.win_col, Encoding.win_row] at hlt
    have hr := hRoom (a.col j)
    omega
  cases a with
  | hz c0 =>
    by_cases hk0 : k.val = 0
    · have hj : (⟨1, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨1, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      omega
    · have hj : (⟨0, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨0, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      omega
  | v c0 =>
    by_cases hk3 : k.val = 3
    · have hj : (⟨2, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨2, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      omega
    · have hj : (⟨3, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨3, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      have := k.isLt
      omega
  | up c0 =>
    by_cases hk3 : k.val = 3
    · have hj : (⟨2, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨2, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      omega
    · have hj : (⟨3, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨3, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      have := k.isLt
      omega
  | dn c0 =>
    by_cases hk0 : k.val = 0
    · have hj : (⟨1, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨1, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      omega
    · have hj : (⟨0, by omega⟩ : Fin 4) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 := hOther ⟨0, by omega⟩ hj
      simp only [Line.dy] at h1 hrow
      have := k.isLt
      omega

theorem isStaticBlackThreat_airEq {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) (y : Nat) :
    isStaticBlackThreat (H + 2) cols c y = isStaticBlackThreat H cols c y := by
  apply Bool.eq_iff_iff.mpr
  rw [isStaticBlackThreat_iff, isStaticBlackThreat_iff]
  constructor
  · intro h
    have h4 := staticBlackThreat_le_sub4 hRoom h
    exact ⟨h.1, by omega, h.2.2⟩
  · intro h
    have hlt := h.2.1
    exact ⟨h.1, by omega, h.2.2⟩

theorem firstMatching_airEq {H : Nat} {P₁ P₂ : Nat → Bool}
    (hBound : ∀ y, P₂ y = true → y < H)
    (hEq : ∀ y, y < H → P₁ y = P₂ y) :
    firstMatching (H + 2) P₂ = firstMatching H P₁ := by
  cases h1 : firstMatching H P₁ with
  | none =>
    have hall1 := (firstMatching_none H P₁).mp h1
    apply (firstMatching_none (H + 2) P₂).mpr
    intro y hy
    by_cases hlt : y < H
    · rw [← hEq y hlt]; exact hall1 y hlt
    · exact Bool.eq_false_iff.mpr fun ht => hlt (hBound y ht)
  | some r =>
    obtain ⟨hrLt, hrP1, hrMin⟩ := (firstMatching_some H P₁ r).mp h1
    apply (firstMatching_some (H + 2) P₂ r).mpr
    refine ⟨by omega, ?_, ?_⟩
    · rw [← hEq r hrLt]; exact hrP1
    · intro y hy
      rw [← hEq y (by omega)]
      exact hrMin y hy

theorem capOtherOpt_airEq {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) :
    capOtherOpt (H + 2) cols c = capOtherOpt H cols c := by
  unfold capOtherOpt
  apply firstMatching_airEq
  · intro y hy
    have hthr := (isStaticBlackThreat_iff (H + 2) cols c y).mp (Bool.and_eq_true_iff.mp hy).2
    have := staticBlackThreat_le_sub4 hRoom hthr
    omega
  · intro y _
    rw [isStaticBlackThreat_airEq hRoom]

theorem bstarOpt_airEq {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (cstar : Col) :
    bstarOpt (H + 2) cols cstar = bstarOpt H cols cstar := by
  unfold bstarOpt
  apply firstMatching_airEq
  · intro y hy
    have hthr := (isStaticBlackThreat_iff (H + 2) cols cstar y).mp (Bool.and_eq_true_iff.mp hy).2
    have := staticBlackThreat_le_sub4 hRoom hthr
    omega
  · intro y _
    rw [isStaticBlackThreat_airEq hRoom]

theorem stacked2AOpt_airEq {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (d : Col) :
    stacked2AOpt (H + 2) cols d = stacked2AOpt H cols d := by
  unfold stacked2AOpt
  apply firstMatching_airEq
  · intro y hy
    have hthr := (isStaticBlackThreat_iff (H + 2) cols d (y + 1)).mp (Bool.and_eq_true_iff.mp hy).2
    have := staticBlackThreat_le_sub4 hRoom hthr
    omega
  · intro y _
    rw [isStaticBlackThreat_airEq hRoom, isStaticBlackThreat_airEq hRoom]

theorem stacked2BOpt_airEq {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (d : Col) :
    stacked2BOpt (H + 2) cols d = stacked2BOpt H cols d := by
  unfold stacked2BOpt
  apply firstMatching_airEq
  · intro y hy
    have hthr := (isStaticBlackThreat_iff (H + 2) cols d (y + 1)).mp (Bool.and_eq_true_iff.mp hy).2
    have := staticBlackThreat_le_sub4 hRoom hthr
    omega
  · intro y _
    rw [isStaticBlackThreat_airEq hRoom, isStaticBlackThreat_airEq hRoom]

private theorem capOther_air_cases {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) :
    (capOther H cols c + 4 ≤ H ∧ capOther (H + 2) cols c = capOther H cols c) ∨
    (capOther H cols c = H ∧ capOther (H + 2) cols c = H + 2) := by
  unfold capOther
  rw [capOtherOpt_airEq hRoom c]
  cases h : capOtherOpt H cols c with
  | none =>
    exact Or.inr ⟨rfl, rfl⟩
  | some r =>
    left
    have hspec := ((firstMatching_some H _ r).mp h).2.1
    have hthrH := (isStaticBlackThreat_iff H cols c r).mp (Bool.and_eq_true_iff.mp hspec).2
    have hlt := hthrH.2.1
    have hthr2 : StaticBlackThreat (H + 2) cols c r := ⟨hthrH.1, by omega, hthrH.2.2⟩
    exact ⟨staticBlackThreat_le_sub4 hRoom hthr2, rfl⟩

private theorem baseWOther_air_lt {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) {y : Nat} (hy : y < H) :
    baseWOther (H + 2) cols c y = baseWOther H cols c y := by
  unfold baseWOther
  rcases capOther_air_cases hRoom c with ⟨_, heq⟩ | ⟨h1, h2⟩
  · rw [heq]
  · rw [h1, h2]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem baseBOther_air_mono {H : Nat} {cols : Col → List Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) (y : Nat) :
    baseBOther H cols c y = true → baseBOther (H + 2) cols c y = true := by
  unfold baseBOther
  simp only [decide_eq_true_eq]
  rcases capOther_air_cases hRoom c with ⟨_, heq⟩ | ⟨h1, h2⟩
  · rw [heq]; exact id
  · rw [h1, h2]; intro ⟨hA, hB, hC⟩; exact ⟨hA, by omega, hC⟩

private theorem baseWOther_Hm2 {H : Nat} {cols : Col → List Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    {c : Col} (hUncap : capOther H cols c = H) :
    baseWOther H cols c (H - 2) = true := by
  unfold baseWOther
  rw [decide_eq_true_eq, hUncap]
  have hst : startRow cols c ≤ (cols c).length + 1 := by unfold startRow; split <;> omega
  have hr := hRoom c
  omega

private theorem baseBOther_Hm1 {H : Nat} {cols : Col → List Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    {c : Col} (hUncap : capOther H cols c = H) :
    baseBOther (H + 2) cols c (H - 1) = true := by
  unfold baseBOther
  rw [decide_eq_true_eq]
  have hcap2 : capOther (H + 2) cols c = H + 2 := by
    rcases capOther_air_cases hRoom c with ⟨h4, _⟩ | ⟨_, h2⟩
    · omega
    · exact h2
  rw [hcap2]
  have hst : startRow cols c ≤ (cols c).length + 1 := by unfold startRow; split <;> omega
  have hr := hRoom c
  omega

-- ============================================================================
-- 2. Kind 1 Air Monotonicity (MultiCap + Optional Timing)
-- ============================================================================

private theorem wMaxKind1_air_lt {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) {y : Nat} (hy : y < H) :
    wMaxKind1 (H + 2) cols cstar bstar o c y = wMaxKind1 H cols cstar bstar o c y := by
  unfold wMaxKind1
  rw [baseWOther_air_lt hRoom c hy]

private theorem bMaxKind1_air_mono {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) (y : Nat) :
    bMaxKind1 H cols cstar bstar o c y = true →
    bMaxKind1 (H + 2) cols cstar bstar o c y = true := by
  unfold bMaxKind1
  intro h
  rcases Bool.or_eq_true_iff.mp h with hB | hA
  · simp [hB]
  · simp only [Bool.or_eq_true]; right
    by_cases hcs : c = cstar
    · simpa [hcs] using hA
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hA ⊢
        exact baseBOther_air_mono hRoom c y hA
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hA ⊢
        rcases hA with hCross | hBO
        · exact Or.inl hCross
        · exact Or.inr (baseBOther_air_mono hRoom c y hBO)

private theorem wMaxKind1_high_spec {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (hb4 : bstar + 4 ≤ H) {c : Col} {y : Nat}
    (hyGe : H - 1 ≤ y)
    (hw : wMaxKind1 (H + 2) cols cstar bstar o c y = true) :
    c ≠ cstar ∧ capOther H cols c = H ∧ y = H := by
  have hr := hRoom c
  unfold wMaxKind1 at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; omega
  · by_cases hcs : c = cstar
    · subst c
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      have hBaseW : baseWOther (H + 2) cols c y = true := by
        by_cases hodd : (cols c).length % 2 = 1
        · simpa [hodd] using hA
        · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hA
          rcases hA with ⟨rfl, _⟩ | hB
          · omega
          · exact hB
      unfold baseWOther at hBaseW
      rw [decide_eq_true_eq] at hBaseW
      rcases capOther_air_cases hRoom c with ⟨h4, heq⟩ | ⟨h1, h2⟩
      · rw [heq] at hBaseW; omega
      · rw [h2] at hBaseW
        exact ⟨hcs, h1, by omega⟩

private theorem timingImpossible_airEq {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (a : Line) (baseY : Nat) (last : Fin 4) :
    timingImpossible (H + 2) cols cstar bstar a baseY last =
    timingImpossible H cols cstar bstar a baseY last := by
  unfold timingImpossible
  congr 1
  funext j
  dsimp only
  rcases capOther_air_cases hRoom (a.col j) with ⟨h4, heq⟩ | ⟨h1, h2⟩
  · rw [heq]
    have hlt1 : (capOther H cols (a.col j) < H + 2) = true := by simp; omega
    have hlt2 : (capOther H cols (a.col j) < H) = true := by simp; omega
    simp [hlt1, hlt2]
  · rw [h1, h2]
    simp

private theorem foldl_max_ge {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hMono : ∀ (ys : List α) (v : Nat), v ≤ ys.foldl (fun acc y => max acc (f y)) v := by
        intro ys
        induction ys with
        | nil => intro v; exact Nat.le_refl v
        | cons b bs ihb =>
          intro v
          exact Nat.le_trans (Nat.le_max_left v (f b)) (ihb _)
      exact Nat.le_trans (Nat.le_max_right init (f x)) (hMono rest _)
    · exact ih _ hmem

private theorem timingMinH_ge_raw (cols : Col → List Bool) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (c : Col) :
    rawMinH cols pairs a baseY last c ≤ timingMinH cols pairs a baseY last c := by
  unfold timingMinH
  cases partnerOf pairs c with
  | none => exact Nat.le_refl _
  | some pc =>
    dsimp only
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

private theorem hasFourBounded_air_mono {H : Nat} {P₁ P₂ : Col → Nat → Bool}
    (hSub : ∀ c y, P₁ c y = true → P₂ c y = true) :
    hasFourBounded H P₁ = true → hasFourBounded (H + 2) P₂ = true := by
  unfold hasFourBounded
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  rintro ⟨y, hy, a, ha, hall⟩
  exact ⟨y, by omega, a, ha, fun i hi => hSub _ _ (hall i hi)⟩

private theorem kind1_window_high_horiz {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (hb4 : bstar + 4 ≤ H)
    {a : Line} {baseY : Nat}
    (hCells : ∀ i : Fin 4, wMaxKind1 (H + 2) cols cstar bstar o (a.col i) (baseY + a.dy i) = true)
    (hHigh : ¬ ∀ i : Fin 4, baseY + a.dy i < H) :
    (∃ c0 : Fin 3, a = .hz c0) ∧ baseY = H ∧
    ∀ i : Fin 4, a.col i ≠ cstar ∧ capOther H cols (a.col i) = H := by
  have hExists : ∃ i : Fin 4, H ≤ baseY + a.dy i := by
    apply Classical.byContradiction
    intro hNo
    exact hHigh fun i => Nat.lt_of_not_ge fun hge => hNo ⟨i, hge⟩
  obtain ⟨i0, hi0⟩ := hExists
  have hBound : ∀ i : Fin 4, baseY + a.dy i < H + 2 := fun i => by
    have hFit2 : ∀ j : Col, (cols j).length ≤ H + 2 := fun j => by have := hRoom j; omega
    have hw := hCells i
    unfold wMaxKind1 at hw
    rcases Bool.or_eq_true_iff.mp hw with hW | hA
    · have := cellIsWhite_lt hW; have := hRoom (a.col i); omega
    · by_cases hcs : a.col i = cstar
      · rw [hcs] at hA; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA; omega
      · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hodd : (cols (a.col i)).length % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
          have := capOther_le (H + 2) cols (a.col i); omega
        · have hnotOdd : ((cols (a.col i)).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            baseWOther] at hA
          rcases hA with ⟨hEq, _⟩ | hB
          · have := hRoom (a.col i); omega
          · have := capOther_le (H + 2) cols (a.col i); omega
  have hNoHm1 : ∀ i : Fin 4, baseY + a.dy i ≠ H - 1 := by
    intro i heq
    have hspec := wMaxKind1_high_spec hOdd hRoom hb4 (by omega) (hCells i)
    omega
  have hNoHp1 : ∀ i : Fin 4, baseY + a.dy i ≠ H + 1 := by
    intro i heq
    have hspec := wMaxKind1_high_spec hOdd hRoom hb4 (by omega) (hCells i)
    omega
  cases a with
  | hz c0 =>
    simp only [Line.dy, Nat.add_zero] at hi0 hBound hNoHm1 hNoHp1 hCells
    have hlt := hBound 0
    have hne := hNoHp1 0
    have hBase : baseY = H := by omega
    refine ⟨⟨c0, rfl⟩, hBase, fun i => ?_⟩
    have hspec := wMaxKind1_high_spec hOdd hRoom hb4 (by omega) (hCells i)
    exact ⟨hspec.1, hspec.2.1⟩
  | v c0 =>
    exfalso
    have h3 := hBound 3
    simp only [Line.dy] at hi0 h3 hNoHm1 hNoHp1
    have hge3 : H ≤ baseY + 3 := by have := i0.isLt; omega
    by_cases hEq : baseY + 3 = H
    · exact hNoHm1 2 (by omega)
    · exact hNoHp1 3 (by omega)
  | up c0 =>
    exfalso
    have h3 := hBound 3
    simp only [Line.dy] at hi0 h3 hNoHm1 hNoHp1
    have hge3 : H ≤ baseY + 3 := by have := i0.isLt; omega
    by_cases hEq : baseY + 3 = H
    · exact hNoHm1 2 (by omega)
    · exact hNoHp1 3 (by omega)
  | dn c0 =>
    exfalso
    have h0 := hBound 0
    simp only [Line.dy] at hi0 h0 hNoHm1 hNoHp1
    have hge3 : H ≤ baseY + 3 := by have := i0.isLt; omega
    by_cases hEq : baseY + 3 = H
    · exact hNoHm1 1 (by omega)
    · exact hNoHp1 0 (by omega)

private theorem kind1_airStep {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {allowTiming : Bool} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (hb4 : bstar + 4 ≤ H)
    (hOk : (if !hasFourBounded H (wMaxKind1 H cols cstar bstar o) then true
      else allowTiming && checkTimingOrientation H cols cstar bstar pairs
        (wMaxKind1 H cols cstar bstar o) (bMaxKind1 H cols cstar bstar o)) = true) :
    (if !hasFourBounded (H + 2) (wMaxKind1 (H + 2) cols cstar bstar o) then true
      else allowTiming && checkTimingOrientation (H + 2) cols cstar bstar pairs
        (wMaxKind1 (H + 2) cols cstar bstar o) (bMaxKind1 (H + 2) cols cstar bstar o)) = true := by
  by_cases hW2 : hasFourBounded (H + 2) (wMaxKind1 (H + 2) cols cstar bstar o) = true
  · simp only [hW2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    -- Show `hasFourBounded H (wMaxKind1 H ...)` was ALREADY true!
    have hW1 : hasFourBounded H (wMaxKind1 H cols cstar bstar o) = true := by
      unfold hasFourBounded at hW2 ⊢
      simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hW2 ⊢
      obtain ⟨baseY, _, a, ha, hAll⟩ := hW2
      have hCells : ∀ i : Fin 4, wMaxKind1 (H + 2) cols cstar bstar o (a.col i) (baseY + a.dy i) = true :=
        fun i => hAll i ((Encoding.fins 4).mem i)
      by_cases hBelow : ∀ i : Fin 4, baseY + a.dy i < H
      · obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have hByLt : baseY < H := by have := hBelow i0; rw [hi0, Nat.add_zero] at this; exact this
        refine ⟨baseY, hByLt, a, ha, fun i _ => ?_⟩
        rw [← wMaxKind1_air_lt hRoom (a.col i) (hBelow i)]
        exact hCells i
      · obtain ⟨⟨c0, rfl⟩, _, hColsSpec⟩ := kind1_window_high_horiz hOdd hRoom hb4 hCells hBelow
        have hHge5 : 5 ≤ H := by have := hRoom 0; omega
        refine ⟨H - 2, by omega, .hz c0, Encoding.lines.mem (.hz c0), fun i _ => ?_⟩
        simp only [Line.dy, Nat.add_zero]
        have ⟨hne, huncap⟩ := hColsSpec i
        unfold wMaxKind1
        simp only [Bool.or_eq_true, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
        right
        by_cases hodd : (cols ((Line.hz c0).col i)).length % 2 = 1
        · simp [hodd, baseWOther_Hm2 hOdd hRoom huncap]
        · have hnotOdd : ((cols ((Line.hz c0).col i)).length % 2 == 1) = false := by simp; omega
          simp [hnotOdd, baseWOther_Hm2 hOdd hRoom huncap]
    simp only [hW1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hOk
    refine ⟨hOk.1, ?_⟩
    have hTimH := hOk.2
    unfold checkTimingOrientation at hTimH ⊢
    simp only [List.all_eq_true, List.mem_range] at hTimH ⊢
    intro baseY hBy2 a ha
    by_cases hCond : ∀ i ∈ (Encoding.fins 4).xs,
        wMaxKind1 (H + 2) cols cstar bstar o (a.col i) (baseY + a.dy i) = true
    · rw [ite_eq_left hCond]
      have hCells : ∀ i : Fin 4, wMaxKind1 (H + 2) cols cstar bstar o (a.col i) (baseY + a.dy i) = true :=
        fun i => hCond i ((Encoding.fins 4).mem i)
      by_cases hBelow : ∀ i : Fin 4, baseY + a.dy i < H
      · obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have hByLt : baseY < H := by have := hBelow i0; rw [hi0, Nat.add_zero] at this; exact this
        have hLineH := hTimH baseY hByLt a ha
        have hCondH : ∀ i ∈ (Encoding.fins 4).xs,
            wMaxKind1 H cols cstar bstar o (a.col i) (baseY + a.dy i) = true :=
          fun i _ => by rw [← wMaxKind1_air_lt hRoom (a.col i) (hBelow i)]; exact hCells i
        rw [ite_eq_left hCondH] at hLineH
        unfold checkOneLineTiming at hLineH ⊢
        obtain ⟨hEmpty, hAllLast⟩ := Bool.and_eq_true_iff.mp hLineH
        refine Bool.and_eq_true_iff.mpr ⟨hEmpty, List.all_eq_true.mpr fun last hmem => ?_⟩
        have hL := List.all_eq_true.mp hAllLast last hmem
        rw [timingImpossible_airEq hRoom]
        by_cases hLtLen : baseY + a.dy last < (cols (a.col last)).length
        · simp [hLtLen]
        · simp only [hLtLen, ↓reduceIte] at hL ⊢
          by_cases hImp : timingImpossible H cols cstar bstar a baseY last = true
          · simp [hImp]
          · have hImpf : timingImpossible H cols cstar bstar a baseY last = false :=
              Bool.eq_false_iff.mpr hImp
            simp only [hImpf, Bool.false_eq_true, ↓reduceIte] at hL ⊢
            apply hasFourBounded_air_mono _ hL
            intro c y hcy
            obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcy
            exact Bool.and_eq_true_iff.mpr ⟨h1, bMaxKind1_air_mono hRoom c y h2⟩
      · -- High horizontal window at row `H`: `b_pref` has horizontal 4-in-a-row at row `H - 1`!
        obtain ⟨⟨c0, rfl⟩, hBaseEq, hColsSpec⟩ := kind1_window_high_horiz hOdd hRoom hb4 hCells hBelow
        subst baseY
        have hHge5 : 5 ≤ H := by have := hRoom 0; omega
        unfold checkOneLineTiming
        apply Bool.and_eq_true_iff.mpr
        constructor
        · rw [List.any_eq_true]
          refine ⟨0, (Encoding.fins 4).mem 0, ?_⟩
          rw [decide_eq_true_eq]
          simp only [Line.dy, Nat.add_zero]
          have := hRoom ((Line.hz c0).col 0); omega
        · rw [List.all_eq_true]
          intro last _
          have hNotLt : ¬ H + (Line.hz c0).dy last < (cols ((Line.hz c0).col last)).length := by
            simp only [Line.dy, Nat.add_zero]
            have := hRoom ((Line.hz c0).col last); omega
          rw [ite_eq_right hNotLt]
          by_cases hImp : timingImpossible (H + 2) cols cstar bstar (.hz c0) H last = true
          · rw [ite_eq_left hImp]
          · rw [ite_eq_right hImp]
            unfold hasFourBounded
            simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
            refine ⟨H - 1, by omega, .hz c0, Encoding.lines.mem (.hz c0), fun i _ => ?_⟩
            simp only [Line.dy, Nat.add_zero, Bool.and_eq_true]
            have ⟨hne, huncap⟩ := hColsSpec i
            constructor
            · -- Prove `H - 1 < timingMinH cols pairs (.hz c0) H last ((Line.hz c0).col i)`
              apply decide_eq_true
              have hGeRaw := timingMinH_ge_raw cols pairs (.hz c0) H last ((Line.hz c0).col i)
              have hSlotGe : H ≤ slotContrib cols pairs (.hz c0) H last i ((Line.hz c0).col i) := by
                unfold slotContrib
                simp only [Line.dy, Nat.add_zero]
                have hHr := hRoom ((Line.hz c0).col i)
                have hNotLtI : ¬ H < (cols ((Line.hz c0).col i)).length := by omega
                have hNeLenI : (H == (cols ((Line.hz c0).col i)).length) = false :=
                  beq_eq_false_iff_ne.mpr (by omega)
                simp only [hNotLtI, ↓reduceIte, hNeLenI, Bool.and_false, Bool.false_eq_true,
                  beq_self_eq_true]
                by_cases hil : i = last
                · simp [hil]
                · have hilf : (i == last) = false := beq_eq_false_iff_ne.mpr hil
                  simp [hilf]
              have hRawGe : slotContrib cols pairs (.hz c0) H last i ((Line.hz c0).col i) ≤
                  rawMinH cols pairs (.hz c0) H last ((Line.hz c0).col i) :=
                foldl_max_ge
                  (fun j => slotContrib cols pairs (.hz c0) H last j ((Line.hz c0).col i))
                  (Encoding.fins 4).xs (cols ((Line.hz c0).col i)).length ((Encoding.fins 4).mem i)
              omega
            · -- Prove `bMaxKind1 (H + 2) ... ((Line.hz c0).col i) (H - 1) = true`
              unfold bMaxKind1
              simp only [Bool.or_eq_true, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
              right
              by_cases hodd : (cols ((Line.hz c0).col i)).length % 2 = 1
              · simp [hodd, baseBOther_Hm1 hOdd hRoom huncap]
              · have hnotOdd : ((cols ((Line.hz c0).col i)).length % 2 == 1) = false := by simp; omega
                simp [hnotOdd, baseBOther_Hm1 hOdd hRoom huncap]
    · rw [ite_eq_right hCond]
  · have hW2f : hasFourBounded (H + 2) (wMaxKind1 (H + 2) cols cstar bstar o) = false :=
      Bool.eq_false_iff.mpr hW2
    simp [hW2f]

-- ============================================================================
-- 3. Kind 2A & Kind 2B Air Monotonicity (`StackedOddCol`)
-- ============================================================================

private theorem wMaxStacked_air_lt {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H) (c : Col) {y : Nat} (hy : y < H) :
    wMaxStacked (H + 2) cols cstar d o dPat c y = wMaxStacked H cols cstar d o dPat c y := by
  unfold wMaxStacked
  by_cases hcs : c = cstar
  · subst c
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
    by_cases hcd : c = d
    · simp [hcd]
    · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte]
      rw [baseWOther_air_lt hRoom c hy]

private theorem wMaxStacked_high_parity {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool}
    (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (hdPatBound : ∀ y, dPat y = true → y + 4 ≤ H)
    {c : Col} {y : Nat} (hyGe : H - 3 ≤ y)
    (hw : wMaxStacked (H + 2) cols cstar d o dPat c y = true) :
    y < H + 2 ∧
    (y % 2 = 0 → c = cstar) ∧
    (y % 2 = 1 → c ≠ cstar ∧ c ≠ d ∧ capOther H cols c = H) := by
  have hr := hRoom c
  unfold wMaxStacked at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; omega
  · by_cases hcs : c = cstar
    · subst c
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      exact ⟨hA.2.1, fun _ => rfl, fun hodd => by omega⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hcd : c = d
      · subst c
        simp only [beq_self_eq_true, ↓reduceIte] at hA
        have := hdPatBound y hA; omega
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hA
        have hBaseW : baseWOther (H + 2) cols c y = true := by
          by_cases hodd : (cols c).length % 2 = 1
          · simpa [hodd] using hA
          · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
            simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hA
            rcases hA with ⟨rfl, _⟩ | hB
            · omega
            · exact hB
        unfold baseWOther at hBaseW
        rw [decide_eq_true_eq] at hBaseW
        rcases capOther_air_cases hRoom c with ⟨h4, heq⟩ | ⟨h1, h2⟩
        · rw [heq] at hBaseW; omega
        · rw [h2] at hBaseW
          exact ⟨hBaseW.2.1, fun hev => by omega, fun _ => ⟨hcs, hcd, h1⟩⟩

private theorem stacked_noFour_airStep {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (hdPatBound : ∀ y, dPat y = true → y + 4 ≤ H)
    (hNo4 : hasFourBounded H (wMaxStacked H cols cstar d o dPat) = false) :
    hasFourBounded (H + 2) (wMaxStacked (H + 2) cols cstar d o dPat) = false := by
  apply Bool.eq_false_iff.mpr
  intro hFour2
  have hFalse : hasFourBounded H (wMaxStacked H cols cstar d o dPat) = true := by
    unfold hasFourBounded at hFour2 ⊢
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hFour2 ⊢
    obtain ⟨baseY, _, a, ha, hAll⟩ := hFour2
    have hCells : ∀ i : Fin 4, wMaxStacked (H + 2) cols cstar d o dPat (a.col i) (baseY + a.dy i) = true :=
      fun i => hAll i ((Encoding.fins 4).mem i)
    by_cases hBelow : ∀ i : Fin 4, baseY + a.dy i < H
    · obtain ⟨i0, hi0⟩ := line_has_zero_dy a
      have hByLt : baseY < H := by have := hBelow i0; rw [hi0, Nat.add_zero] at this; exact this
      refine ⟨baseY, hByLt, a, ha, fun i _ => ?_⟩
      rw [← wMaxStacked_air_lt hRoom (a.col i) (hBelow i)]
      exact hCells i
    · have hExists : ∃ i : Fin 4, H ≤ baseY + a.dy i := by
        apply Classical.byContradiction
        intro hNo
        exact hBelow fun i => Nat.lt_of_not_ge fun hge => hNo ⟨i, hge⟩
      obtain ⟨i0, hi0⟩ := hExists
      have hAllGe : ∀ i : Fin 4, H - 3 ≤ baseY + a.dy i := fun i => by
        have := Encoding.dy_le a i0; omega
      have hSpec (i : Fin 4) := wMaxStacked_high_parity hRoom hdPatBound (hAllGe i) (hCells i)
      cases a with
      | v col =>
        exfalso
        have h0 := hSpec 0
        have h1 := hSpec 1
        simp only [Line.col, Line.win, Window4.col, Line.dy] at h0 h1
        by_cases hev : baseY % 2 = 0
        · have hc0 := h0.2.1 (by omega)
          have hc1 := (h1.2.2 (by omega)).1
          exact hc1 hc0
        · have hc0 := (h0.2.2 (by omega)).1
          have hc1 := h1.2.1 (by omega)
          exact hc0 hc1
      | up c0 =>
        exfalso
        by_cases hev : baseY % 2 = 0
        · have hc0 := (hSpec 0).2.1 (by simp [Line.dy]; omega)
          have hc2 := (hSpec 2).2.1 (by simp [Line.dy]; omega)
          have hEq := congrArg Fin.val (hc0.trans hc2.symm)
          simp [Line.col, Line.win, Window4.col] at hEq
        · have hc1 := (hSpec 1).2.1 (by simp [Line.dy]; omega)
          have hc3 := (hSpec 3).2.1 (by simp [Line.dy]; omega)
          have hEq := congrArg Fin.val (hc1.trans hc3.symm)
          simp [Line.col, Line.win, Window4.col] at hEq
          omega
      | dn c0 =>
        exfalso
        by_cases hev : baseY % 2 = 0
        · have hc1 := (hSpec 1).2.1 (by simp [Line.dy]; omega)
          have hc3 := (hSpec 3).2.1 (by simp [Line.dy]; omega)
          have hEq := congrArg Fin.val (hc1.trans hc3.symm)
          simp [Line.col, Line.win, Window4.col] at hEq
          omega
        · have hc0 := (hSpec 0).2.1 (by simp [Line.dy]; omega)
          have hc2 := (hSpec 2).2.1 (by simp [Line.dy]; omega)
          have hEq := congrArg Fin.val (hc0.trans hc2.symm)
          simp [Line.col, Line.win, Window4.col] at hEq
      | hz c0 =>
        have hlt := (hSpec 0).1
        simp only [Line.dy, Nat.add_zero] at hi0 hlt
        by_cases hTop : baseY = H + 1
        · exfalso
          have hc0 := (hSpec 0).2.1 (by simp [Line.dy]; omega)
          have hc1 := (hSpec 1).2.1 (by simp [Line.dy]; omega)
          have hEq := congrArg Fin.val (hc0.trans hc1.symm)
          simp [Line.col, Line.win, Window4.col] at hEq
        · have hBaseEq : baseY = H := by omega
          have hHge5 : 5 ≤ H := by have := hRoom 0; omega
          refine ⟨H - 2, by omega, .hz c0, Encoding.lines.mem (.hz c0), fun i _ => ?_⟩
          simp only [Line.dy, Nat.add_zero]
          have ⟨hncs, hnd, huncap⟩ := (hSpec i).2.2 (by simp [Line.dy]; omega)
          unfold wMaxStacked
          simp only [Bool.or_eq_true, beq_eq_false_iff_ne.mpr hncs, beq_eq_false_iff_ne.mpr hnd,
            Bool.false_eq_true, ↓reduceIte]
          right
          by_cases hodd : (cols ((Line.hz c0).col i)).length % 2 = 1
          · simp [hodd, baseWOther_Hm2 hOdd hRoom huncap]
          · have hnotOdd : ((cols ((Line.hz c0).col i)).length % 2 == 1) = false := by simp; omega
            simp [hnotOdd, baseWOther_Hm2 hOdd hRoom huncap]
  rw [hNo4] at hFalse
  cases hFalse

private theorem checkStackedPatterns_airStep {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {pairs : List (Col × Col)} {dCap0 dCap1 : Nat}
    (hOdd : H % 2 = 1) (hRoom : ∀ j : Col, (cols j).length + 4 ≤ H)
    (hdCap0 : dCap0 + 4 ≤ H) (hdCap1 : dCap1 + 4 ≤ H)
    (hOk : checkStackedPatterns H cols cstar d pairs dCap0 dCap1 = true) :
    checkStackedPatterns (H + 2) cols cstar d pairs dCap0 dCap1 = true := by
  unfold checkStackedPatterns at hOk ⊢
  rw [List.all_eq_true] at hOk ⊢
  intro o ho
  obtain ⟨hP0, hP1⟩ := Bool.and_eq_true_iff.mp (hOk o ho)
  apply Bool.and_eq_true_iff.mpr
  constructor
  · have hF0 : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase0 (cols d).length dCap0)) = false := by
      simpa using hP0
    have hBound0 : ∀ y, dPatPhase0 (cols d).length dCap0 y = true → y + 4 ≤ H := by
      intro y hy; unfold dPatPhase0 at hy; rw [decide_eq_true_eq] at hy; omega
    simp [stacked_noFour_airStep hOdd hRoom hBound0 hF0]
  · rw [List.all_eq_true] at hP1 ⊢
    intro s hs
    have hS := hP1 s hs
    have hsLt : s < dCap1 := List.mem_range.mp hs
    by_cases hcond : (decide ((cols d).length ≤ s) && (s % 2 == 1)) = true
    · rw [ite_eq_left hcond] at hS ⊢
      have hF1 : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 s)) = false := by
        simpa using hS
      have hBound1 : ∀ y, dPatPhase1 (cols d).length dCap1 s y = true → y + 4 ≤ H := by
        intro y hy; unfold dPatPhase1 at hy; rw [decide_eq_true_eq] at hy; omega
      simp [stacked_noFour_airStep hOdd hRoom hBound1 hF1]
    · rw [ite_eq_right hcond]

-- ============================================================================
-- 4. Main Odd Air Monotonicity Theorems
-- ============================================================================

/-- Single-step Odd Air Monotonicity (`H → H + 2`):
    Adding 2 empty air rows preserves `oddPairLeafCheck` with the SAME `spec`. -/
theorem oddPairLeafCheck_airStep {H : Nat} {cols : Col → List Bool} {spec : OddCertSpec}
    (hOdd : H % 2 = 1)
    (hRoom : ∀ c : Col, (cols c).length + 4 ≤ H)
    (hOk : oddPairLeafCheck H cols spec = true) :
    oddPairLeafCheck (H + 2) cols spec = true := by
  unfold oddPairLeafCheck at hOk ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hOk ⊢
  obtain ⟨⟨⟨_, _⟩, hPairs⟩, hKind⟩ := hOk
  refine ⟨⟨⟨by omega, fun c _ => by have := hRoom c; omega⟩, hPairs⟩, ?_⟩
  cases hSpecKind : spec.kind with
  | multiCap =>
    simp only [hSpecKind] at hKind ⊢
    rw [bstarOpt_airEq hRoom]
    cases hB : bstarOpt H cols spec.cstar with
    | none => simp [hB] at hKind
    | some bstar =>
      simp only [hB, List.all_eq_true] at hKind ⊢
      have hBSpec := (firstMatching_some H _ bstar).mp hB
      have hThrH := (isStaticBlackThreat_iff H cols spec.cstar bstar).mp
        (Bool.and_eq_true_iff.mp hBSpec.2.1).2
      have hb4 : bstar + 4 ≤ H :=
        staticBlackThreat_le_sub4 hRoom ⟨hThrH.1, by omega, hThrH.2.2⟩
      intro o ho
      exact kind1_airStep hOdd hRoom hb4 (hKind o ho)
  | stacked2A =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind ⊢
    obtain ⟨⟨hdOdd, hdLt⟩, hSt⟩ := hKind
    refine ⟨⟨hdOdd, by omega⟩, ?_⟩
    rw [stacked2AOpt_airEq hRoom]
    cases hB : stacked2AOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt ⊢
      have hBSpec := (firstMatching_some H _ b).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hThr1 := (isStaticBlackThreat_iff H cols spec.dcol b).mp
        (Bool.and_eq_true_iff.mp hBProps.1).2
      have hThr0 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hb4 : b + 4 ≤ H :=
        staticBlackThreat_le_sub4 hRoom ⟨hThr1.1, by omega, hThr1.2.2⟩
      have hb14 : (b + 1) + 4 ≤ H :=
        staticBlackThreat_le_sub4 hRoom ⟨hThr0.1, by omega, hThr0.2.2⟩
      exact checkStackedPatterns_airStep hOdd hRoom hb14 hb4 hSt
  | stacked2B =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind ⊢
    obtain ⟨⟨hdOdd, hdLt⟩, hSt⟩ := hKind
    refine ⟨⟨hdOdd, by omega⟩, ?_⟩
    rw [stacked2BOpt_airEq hRoom]
    cases hB : stacked2BOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt ⊢
      have hBSpec := (firstMatching_some H _ b).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hThr0 := (isStaticBlackThreat_iff H cols spec.dcol b).mp
        (Bool.and_eq_true_iff.mp hBProps.1).2
      have hThr1 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hb4 : b + 4 ≤ H :=
        staticBlackThreat_le_sub4 hRoom ⟨hThr0.1, by omega, hThr0.2.2⟩
      have hb14 : (b + 1) + 4 ≤ H :=
        staticBlackThreat_le_sub4 hRoom ⟨hThr1.1, by omega, hThr1.2.2⟩
      exact checkStackedPatterns_airStep hOdd hRoom hb4 hb14 hSt

/-- All-`n` Odd Air Monotonicity on `(H, cols)`:
    `oddPairLeafCheck (H + 2 * n) cols spec = true` for all `n : Nat`. -/
theorem oddPairLeafCheck_airExtend {H : Nat} {cols : Col → List Bool} {spec : OddCertSpec}
    (hOdd : H % 2 = 1)
    (hRoom : ∀ c : Col, (cols c).length + 4 ≤ H)
    (hOk : oddPairLeafCheck H cols spec = true) (n : Nat) :
    oddPairLeafCheck (H + 2 * n) cols spec = true := by
  induction n with
  | zero => simpa using hOk
  | succ k ih =>
    have hEq : H + 2 * (k + 1) = (H + 2 * k) + 2 := by omega
    rw [hEq]
    exact oddPairLeafCheck_airStep (by omega) (fun c => by have := hRoom c; omega) ih

/-- All-`n` Odd Air Monotonicity on physical `SW.Pos`:
    The SAME `spec` certifies `airExtendPos p n` for every `n : Nat`. -/
theorem oddPairLeafCheck_airExtendPos {p : Pos} {spec : OddCertSpec}
    (hOdd : p.h % 2 = 1)
    (hRoom : ∀ c : Col, (p.col c).top - 1 + 4 ≤ p.h)
    (hOk : oddPairLeafCheck p.h (posToCols p) spec = true) (n : Nat) :
    oddPairLeafCheck (airExtendPos p n).h (posToCols (airExtendPos p n)) spec = true := by
  have hColRoom : ∀ c : Col, (posToCols p c).length + 4 ≤ p.h := by
    intro c; rw [posToCols_length]; exact hRoom c
  exact oddPairLeafCheck_airExtend hOdd hColRoom hOk n

/-- Full Infinite-Air Forced Win Theorem:
    If `p` is a live odd-height WTM position with 4 rows of headroom above every column
    and `oddPairLeafCheck` succeeds with `spec`, then Black forces a win on `airExtendPos p n`
    for ALL `n : Nat` (`∀ n, BWin true (airExtendPos p n)`). -/
theorem oddAirMonotonicity_bwin {p : Pos} {spec : OddCertSpec}
    (hStacks : ∀ c : Col, Stack (p.col c))
    (hLive : Live p)
    (hOdd : p.h % 2 = 1)
    (hRoom : ∀ c : Col, (p.col c).top - 1 + 4 ≤ p.h)
    (hOk : oddPairLeafCheck p.h (posToCols p) spec = true) :
    ∀ n : Nat, BWin true (airExtendPos p n) := by
  intro n
  have hCap : ∀ c : Col, (p.col c).top - 1 ≤ p.h := fun c => by have := hRoom c; omega
  exact oddPairLeafCheck_sound
    (airExtendPos_stacks p hStacks n)
    (live_airExtendPos hStacks hCap hLive n)
    (oddPairLeafCheck_airExtendPos hOdd hRoom hOk n)

end C4W6OddWin

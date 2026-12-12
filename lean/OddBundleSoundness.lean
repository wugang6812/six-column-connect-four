/-
  OddBundleSoundness.lean
  Bridge between `OddShadowFile` (infinite & finite Odd Shadow Projection) and
  `OddHybridSoundness` (`OddHybridCone` / `OddHybridFile` / `ExtHybridCert`) plus
  the top-level All-Odd-Heights Characterization Assembly theorem.

  Mirrors `bundle_verify.cpp` (`verifyExternal`, `airFamily`, paired `(W, B)` overflow):
  1. `gCone_eq_airExtend_of_airFamily`: when a `GBoard` has no clear global cut below its
     tallest column (`airFamilyP`), every board in `GCone b` is a pure-air extension
     `airExtendPos (gBoardToPos b) j`.
  2. `shadowImportCheckP` + `shadowImport_sound_F` / `shadowImport_sound_air` /
     `shadowImport_sound_G`: lifts any verified `ShadowFile` row into exact finite `BWin`,
     all-odd `airExtendPos`, or full `OddHybridCone false` (ready for `OddHybridFile`'s
     `ExtHybridCert`), with arbitrary paired `(White, Black)` overflow above odd ceilings!
  3. `all_odd_characterization_air`: cleanly assembles `not_bwin_empty_1/3/5`, `bwin_empty_7`,
     `bwin_222_9`, and all-odd `H ≥ 9` / `H ≥ 11` proofs for the 6 Move-3 roots into:
       `(¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
        (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)))`.
  4. `decide +kernel` bundle pilot testing paired-overflow shadow import into `OddHybridFile`.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddShadowFile

namespace C4W6OddWin.Bundle

open PairLeaf180
open PairLeaf180.SW
open C4W6OddWin
open C4W6OddWin.Shadow

-- ============================================================================
-- 1. `airFamily` (`GCone` = `airExtendPos`) & Singleton `GCone`
-- ============================================================================

/-- True iff every clear global cut `r ≤ p.h` lies strictly above all stones of `p`
    (equivalent to `bundle_verify.cpp`'s `airFamily(p)`). -/
def airFamilyP (p : OddRep) : Bool :=
  if h : p.GFits then
    let b := p.gBoard h
    (List.range (p.h + 1)).all fun r =>
      !isClearGBool b r || allCols fun c => Nat.ble (p.cols c).len r
  else false

/-- True iff `p` has zero clear global cuts (`GCone` is a singleton `{b}`). -/
def noClearGP (p : OddRep) : Bool :=
  if h : p.GFits then
    !(List.range (p.h + 1)).any (isClearGBool (p.gBoard h))
  else false

theorem gCone_eq_self_of_noClear {b d : GBoard} (path : GCone b d)
    (hNo : ∀ r ≤ b.h, ¬ IsClearG b r) : d = b := by
  induction path with
  | refl => rfl
  | step _ clear ih =>
    subst ih
    exact False.elim (hNo _ clear.1 clear)

theorem gCone_eq_airExtend_of_airFamily {b d : GBoard} (path : GCone b d)
    (hAir : ∀ r ≤ b.h, IsClearG b r → ∀ c, (b.cols c).length ≤ r) :
    ∃ j : Nat, gBoardToPos d = airExtendPos (gBoardToPos b) j := by
  have hAux : d.cols = b.cols ∧ ∃ j, d.h = b.h + 2 * j := by
    induction path with
    | refl => exact ⟨rfl, 0, by simp⟩
    | @step R _ r clear ih =>
      obtain ⟨hCols, j, hH⟩ := ih
      have hAbove : ∀ c, (R.cols c).length ≤ r := by
        intro c
        apply Nat.le_of_not_gt
        intro hLt
        have hDich := clearG_col_dichotomy clear c
        have hTall : r + 3 ≤ (R.cols c).length := by omega
        have hLenEq : (R.cols c).length = (b.cols c).length := by rw [hCols]
        have hRLeH : r ≤ b.h := by have := b.hLe c; omega
        have hClearB : IsClearG b r := by
          refine ⟨hRLeH, fun ℓ hℓ => ?_⟩
          rcases hℓ with rfl | rfl | ⟨c', rfl⟩ | ⟨c', hdef⟩
          · exact clear.2 0 (.inl rfl)
          · left; have := b.hLe c; omega
          · exact clear.2 (b.cols c').length (.inr (.inr (.inl ⟨c', by rw [hCols]⟩)))
          · exact clear.2 ℓ (.inr (.inr (.inr ⟨c', by rwa [hCols]⟩)))
        have hAll := hAir r hRLeH hClearB c
        omega
      have hColsNext : (stretchBoardG R r clear).cols = b.cols := by
        funext c
        change stretchColG r (R.cols c) = b.cols c
        rw [← hCols]
        have hNot : ¬ r < (R.cols c).length := Nat.not_lt.mpr (hAbove c)
        simp [stretchColG, hNot]
      exact ⟨hColsNext, j + 1, by change R.h + 2 = _; omega⟩
  obtain ⟨hCols, j, hH⟩ := hAux
  refine ⟨j, Pos.ext hH (funext fun c => ?_)⟩
  change colsToAxis (d.cols c) = colsToAxis (b.cols c)
  rw [hCols]

-- ============================================================================
-- 2. Shadow-to-Hybrid Import Checker (`shadowImportCheckP`) & Soundness
-- ============================================================================

/-- Checks that `p.cols` agrees with `baseCols` on `[0, baseLen)` and that any overflow
    column starts at `k c`, has even overflow length, and alternates `(White, Black)`
    (White on odd 0-based rows, Black on even 0-based rows). -/
def shadowOverflowMatchP (p : OddRep) (k : Rank) (baseCols : Col → PackedCol) : Bool :=
  allCols fun c =>
    let rl := (p.cols c).len
    let bl := (baseCols c).len
    Nat.ble bl rl &&
    (((p.cols c).black &&& lowBits bl) == ((baseCols c).black &&& lowBits bl)) &&
    if bl < rl then
      (bl == k c) && ((rl - bl) % 2 == 0) &&
      (((p.cols c).black &&& bandBits bl rl) == (evenBits rl &&& bandBits bl rl))
    else true

/-- Kernel-computable import verifier matching `bundle_verify.cpp`'s `verifyExternal`
    for shadow dependencies (`isFinite = true` for `F` mode, `false` for `G` mode). -/
def shadowImportCheckP (isFinite : Bool) (p : OddRep) (white : Bool) (e : ExtShadowEntry) : Bool :=
  (e.white == white) &&
  (p.h % 2 == 1) && (e.h0 % 2 == 1) && Nat.ble e.h0 p.h &&
  allCols (fun c => Nat.ble (p.cols c).len p.h && (e.ceiling c % 2 == 1) &&
    Nat.ble (e.cols c).len (e.ceiling c)) &&
  shadowOverflowMatchP p e.ceiling e.cols &&
  !oddRepFour p true &&
  if e.exact then (p.h == e.h0) && (isFinite || noClearGP p)
  else isFinite || airFamilyP p

private theorem shadowOverflowMatchP_spec {p : OddRep} {k : Rank} {baseCols : Col → PackedCol}
    (hSmall : ∀ c, (baseCols c).len ≤ k c)
    (hBound : ∀ c, (p.cols c).len ≤ p.h)
    (hOddK : ∀ c, k c % 2 = 1)
    (hOk : shadowOverflowMatchP p k baseCols = true) (n : Nat) :
    Fits (p.h + 2 * n) k (packedColsList baseCols) (fun c => (p.cols c).len) ∧
    airExtendPos p.pos n =
      prefixPos (p.h + 2 * n) (fun c => (p.cols c).len) (shadowPaint (packedColsList baseCols)) := by
  unfold shadowOverflowMatchP at hOk
  rw [allCols_iff] at hOk
  have hCore := colsToPos_eq_shadowPrefix (H := p.h + 2 * n) (k := k)
    (base := packedColsList baseCols) (real := p.colsList)
    (fun c => by simpa using hSmall c)
    (fun c => by have := hBound c; simp [OddRep.colsList]; omega)
    (fun c => by
      have hc := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hOk c)).1
      simpa [OddRep.colsList] using Nat.ble_eq.mp hc.1)
    (fun c y hy => by
      have hc := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hOk c)).1
      have hBlk := beq_iff_eq.mp hc.2
      have hy' : y < (baseCols c).len := by simpa using hy
      have htb := congrArg (fun m => m.testBit y) hBlk
      simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, hy', decide_true,
        Bool.and_true] at htb
      simp only [OddRep.colsList, packedColsList, List.getElem_ofFn]
      exact htb)
    (fun c hlt => by
      have hc := (Bool.and_eq_true_iff.mp (hOk c)).2
      have hlt' : (baseCols c).len < (p.cols c).len := by simpa [OddRep.colsList] using hlt
      simp only [hlt', ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hEqK, hEv⟩, hBand⟩ := hc
      refine ⟨by simpa using hEqK, by simpa [OddRep.colsList] using hEv, fun y hy hge => ?_⟩
      have hy' : y < (p.cols c).len := by simpa [OddRep.colsList] using hy
      have hge' : (baseCols c).len ≤ y := by simpa using hge
      have htb := congrArg (fun m => m.testBit y) hBand
      simp only [Nat.testBit_and, bandBits_bit, evenBits_bit, hge', hy', and_self, decide_true,
        Bool.and_true, true_and] at htb
      simp only [OddRep.colsList, List.getElem_ofFn]
      exact htb)
    hOddK
  have hLenFun : (fun c => (p.colsList c).length) = (fun c => (p.cols c).len) := by
    funext c; simp [OddRep.colsList]
  rw [hLenFun] at hCore
  refine ⟨hCore.1, ?_⟩
  have hAir : airExtendPos p.pos n = colsToPos (p.h + 2 * n) p.colsList := by
    rw [p.pos_eq_colsToPos]; rfl
  rw [hAir, hCore.2]

private theorem no_white_four_airExtend_of_oddRepFour {p : OddRep}
    (hFit : ∀ c, (p.cols c).len ≤ p.h) (hNoW : oddRepFour p true = false) (n : Nat) :
    ¬ Four (airExtendPos p.pos n) true := by
  intro h4
  have h4_0 := (four_airExtendPos p.pos p.pos_stacks
    (fun c => by change (p.cols c).len ≤ p.h; exact hFit c) n true).mp h4
  have hT := (oddRepFour_spec p true).mpr h4_0
  rw [hT] at hNoW; cases hNoW

/-- Lift a verified `ShadowFile` row directly into an `ExtShadowSound` singleton witness. -/
theorem shadowFile_entry_sound {f : ShadowFile}
    (ok : f.check = true) (hExt : ExtShadowSound f.extDeps)
    {i : Nat} {r : ShadowRow} (hLook : f.rows.lookup i = some r) :
    ExtShadowSound [⟨f.h0, f.exact, f.ceiling, r.white, r.cols⟩] := by
  intro e he j t hj hFit hNoW
  simp only [List.mem_singleton] at he; subst he
  exact f.sound ok hExt hLook j hj hFit hNoW

/-- Soundness of shadow import into exact finite mode (`BWin white p.pos`). -/
theorem shadowImport_sound_F {p : OddRep} {white : Bool} {e : ExtShadowEntry}
    (hOk : shadowImportCheckP true p white e = true)
    (hExt : ExtShadowSound [e]) :
    BWin white p.pos := by
  unfold shadowImportCheckP at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq, allCols_iff] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨hW, hOddP⟩, hOddE⟩, hLe⟩, hCols⟩, hOver⟩, hNoW⟩, hExCond⟩ := hOk
  have hFit : ∀ c, (p.cols c).len ≤ p.h := fun c => (hCols c).1.1
  have hOddK : ∀ c, e.ceiling c % 2 = 1 := fun c => (hCols c).1.2
  have hSmall : ∀ c, (e.cols c).len ≤ e.ceiling c := fun c => (hCols c).2
  obtain ⟨hFit0, hEq0⟩ := shadowOverflowMatchP_spec hSmall hFit hOddK hOver 0
  have hNoW0 := no_white_four_airExtend_of_oddRepFour hFit hNoW 0
  let j := (p.h - e.h0) / 2
  have hHEq : e.h0 + 2 * j = p.h + 2 * 0 := by dsimp [j]; omega
  have hj : e.exact = true → j = 0 := by
    intro he; simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hExCond
    dsimp [j]; omega
  have hWin := hExt e (List.mem_singleton_self e) j (fun c => (p.cols c).len) hj
    (hHEq ▸ hFit0) (by rw [hHEq, ← hEq0]; exact hNoW0)
  rw [hW, hHEq, ← hEq0] at hWin
  exact hWin

/-- Soundness of infinite shadow import into all-odd air extensions (`∀ n, BWin white (airExtendPos p.pos n)`). -/
theorem shadowImport_sound_air {p : OddRep} {white : Bool} {e : ExtShadowEntry}
    (hOk : shadowImportCheckP true p white e = true)
    (hInf : e.exact = false)
    (hExt : ExtShadowSound [e]) (n : Nat) :
    BWin white (airExtendPos p.pos n) := by
  unfold shadowImportCheckP at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq, allCols_iff] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨hW, hOddP⟩, hOddE⟩, hLe⟩, hCols⟩, hOver⟩, hNoW⟩, _⟩ := hOk
  have hFit : ∀ c, (p.cols c).len ≤ p.h := fun c => (hCols c).1.1
  have hOddK : ∀ c, e.ceiling c % 2 = 1 := fun c => (hCols c).1.2
  have hSmall : ∀ c, (e.cols c).len ≤ e.ceiling c := fun c => (hCols c).2
  obtain ⟨hFitN, hEqN⟩ := shadowOverflowMatchP_spec hSmall hFit hOddK hOver n
  have hNoWN := no_white_four_airExtend_of_oddRepFour hFit hNoW n
  let j := (p.h - e.h0) / 2 + n
  have hHEq : e.h0 + 2 * j = p.h + 2 * n := by dsimp [j]; omega
  have hWin := hExt e (List.mem_singleton_self e) j (fun c => (p.cols c).len)
    (by simp [hInf]) (hHEq ▸ hFitN) (by rw [hHEq, ← hEqN]; exact hNoWN)
  rw [hW, hHEq, ← hEqN] at hWin
  exact hWin

/-- Soundness of shadow import into G-mode `OddHybridCone false` (`GCone`),
    plugging directly into `OddHybridFile`'s `ExtHybridCert`! -/
theorem shadowImport_sound_G {p : OddRep} {white : Bool} {e : ExtShadowEntry}
    (hOk : shadowImportCheckP false p white e = true)
    (hExt : ExtShadowSound [e]) :
    ∀ r, OddHybridCone false p.pos r → BWin white r := by
  have hOkF : shadowImportCheckP true p white e = true := by
    unfold shadowImportCheckP at hOk ⊢
    cases he : e.exact with
    | true =>
      simp only [he, ↓reduceIte, Bool.true_or, Bool.and_true, Bool.false_or, Bool.and_eq_true] at hOk ⊢
      exact ⟨hOk.1, hOk.2.1⟩
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.and_true, Bool.false_or, Bool.and_eq_true] at hOk ⊢
      exact hOk.1
  unfold shadowImportCheckP at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq, allCols_iff] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hCols⟩, _⟩, _⟩, hExCond⟩ := hOk
  have hFit : p.GFits := fun c => (hCols c).1.1
  intro r hCone
  cases hCone with
  | global cap path =>
    rw [← p.gBoard_eq_posToGBoard hFit] at path
    cases hEx : e.exact with
    | true =>
      simp only [hEx, ↓reduceIte, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hExCond
      have hNoC := hExCond.2
      unfold noClearGP at hNoC
      rw [dite_eq_left hFit] at hNoC
      have hNo : ∀ cut ≤ (p.gBoard hFit).h, ¬ IsClearG (p.gBoard hFit) cut := by
        intro cut hcut hClear
        change cut ≤ p.h at hcut
        have hAny : (List.range (p.h + 1)).any (isClearGBool (p.gBoard hFit)) = true :=
          List.any_eq_true.mpr ⟨cut, List.mem_range.mpr (by omega), decide_eq_true hClear⟩
        simp [hAny] at hNoC
      have hEq := gCone_eq_self_of_noClear path hNo
      rw [hEq, p.gBoard_pos hFit]
      exact shadowImport_sound_F hOkF hExt
    | false =>
      simp only [hEx, Bool.false_or] at hExCond
      unfold airFamilyP at hExCond
      rw [dite_eq_left hFit] at hExCond
      have hAir : ∀ cut ≤ (p.gBoard hFit).h, IsClearG (p.gBoard hFit) cut →
          ∀ c, ((p.gBoard hFit).cols c).length ≤ cut := by
        intro cut hcut hClear c
        change cut ≤ p.h at hcut
        have hMem := (List.all_eq_true.mp hExCond) cut (List.mem_range.mpr (by omega))
        rcases Bool.or_eq_true_iff.mp hMem with hNot | hAll
        · have ht : isClearGBool (p.gBoard hFit) cut = true := decide_eq_true hClear
          simp [ht] at hNot
        · simpa [OddRep.gBoard, OddRep.colsList] using Nat.ble_eq.mp (allCols_iff.mp hAll c)
      obtain ⟨n, hEq⟩ := gCone_eq_airExtend_of_airFamily path hAir
      rw [hEq, p.gBoard_pos hFit]
      exact shadowImport_sound_air hOkF hEx hExt n

-- ============================================================================
-- 3. Top-Level Opening Helpers & All-Odd-Heights Characterization Assembly
-- ============================================================================

/-- Convert any `OddHybridCone isC p.pos` proof into an `airExtendPos p.pos` family
    when `p` has at least 6 rows of headroom. -/
theorem airExtend_of_hybridCone {isC : Bool} {p : OddRep}
    (hRoom : ∀ c, (p.cols c).len + 6 ≤ p.h)
    (hCone : ∀ r, OddHybridCone isC p.pos r → BWin true r) (n : Nat) :
    BWin true (airExtendPos p.pos n) :=
  hCone _ (airExtendPos_in_hybridCone isC p hRoom n)

/-- Lift an all-odd `root263 7` proof to `root263 9`. -/
theorem airExtend_root263_9_of_7
    (h263_7 : ∀ n, BWin true (airExtendPos (root263 7).pos n)) (n : Nat) :
    BWin true (airExtendPos (root263 9).pos n) := by
  have hEq : airExtendPos (root263 9).pos n = airExtendPos (root263 7).pos (n + 1) := by
    simp only [root263, seqOddRep_pos, seqPos_airExtend]
    congr 1; omega
  rw [hEq]
  exact h263_7 (n + 1)

/-- Convenience lemma: prove `∀ j, BWin true (airExtendPos p.pos j)` from a checked
    infinite `ShadowFile` whose row `i` matches `p` (with `p.h = f.h0` and no White four). -/
theorem shadowFile_root_air_bwin {f : ShadowFile} {p : OddRep} {i : Nat}
    (ok : f.check = true) (hExt : ExtShadowSound f.extDeps)
    (hInf : f.exact = false) (hH : p.h = f.h0)
    (hFit : ∀ c, (p.cols c).len ≤ p.h)
    (hNoW : oddRepFour p true = false)
    (hRoot : (f.rows.lookup i).any (fun r => r.white && sameColsP r.cols p.cols) = true) :
    ∀ j : Nat, BWin true (airExtendPos p.pos j) := by
  obtain ⟨r, hLook, hBoth⟩ := (Option.any_eq_true _ _).mp hRoot
  obtain ⟨hW, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
  have hColEq : packedColsList r.cols = packedColsList p.cols := sameColsP_iff.mp hSame
  have hPosEq : (OddRep.mk f.h0 r.cols).pos = p.pos := by
    rw [(OddRep.mk f.h0 r.cols).pos_eq_colsToPos, p.pos_eq_colsToPos, hH]
    exact congrArg (colsToPos f.h0) hColEq
  intro j
  have hNoWj : ¬ Four (airExtendPos (OddRep.mk f.h0 r.cols).pos j) true := by
    rw [hPosEq]
    exact no_white_four_airExtend_of_oddRepFour hFit hNoW j
  have hWin := f.sound_air ok hExt hLook j (by simp [hInf]) hNoWj
  rw [hW, hPosEq] at hWin
  exact hWin

/-- Final All-Odd-Heights 6-Column Connect Four Characterization Assembly:
    Combines:
      - `not_bwin_empty_1`, `not_bwin_empty_3` (from `OddOpeningGlue`)
      - `hEmpty5 : ¬ BWin false (emptyPos 5)` (from `DefendH5.not_bwin_empty_5`)
      - `hEmpty7 : BWin false (emptyPos 7)` (from `FiniteBaseH7.bwin_empty_7`)
      - `h222_9 : BWin true (root222 9).pos` (from `FiniteBase222H9.bwin_222_9`)
      - Infinite all-odd proofs for the 6 Move-3 roots (`212@9, 233@9, 244@9, 252@9, 263@9, 222@11`)
    to yield the complete characterization across ALL odd board heights `H = 2*m + 1`! -/
theorem all_odd_characterization_air
    (hEmpty5 : ¬ BWin false (emptyPos 5))
    (hEmpty7 : BWin false (emptyPos 7))
    (h222_9 : BWin true (root222 9).pos)
    (h212_9 : ∀ n, BWin true (airExtendPos (root212 9).pos n))
    (h233_9 : ∀ n, BWin true (airExtendPos (root233 9).pos n))
    (h244_9 : ∀ n, BWin true (airExtendPos (root244 9).pos n))
    (h252_9 : ∀ n, BWin true (airExtendPos (root252 9).pos n))
    (h263_9 : ∀ n, BWin true (airExtendPos (root263 9).pos n))
    (h222_11 : ∀ n, BWin true (airExtendPos (root222 11).pos n)) :
    (¬ BWin false (emptyPos 1) ∧ ¬ BWin false (emptyPos 3) ∧ ¬ BWin false (emptyPos 5)) ∧
    (∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1))) := by
  refine ⟨⟨not_bwin_empty_1, not_bwin_empty_3, hEmpty5⟩, ?_⟩
  intro m hm
  by_cases hm3 : m = 3
  · subst hm3; exact hEmpty7
  · have hm4 : 4 ≤ m := by omega
    have hEq9 : 9 + 2 * (m - 4) = 2 * m + 1 := by omega
    have lift9 (ms : List Col) (h9 : ∀ n, BWin true (airExtendPos (seqOddRep 9 ms).pos n)) :
        BWin true (seqPos (2 * m + 1) ms) := by
      have h := h9 (m - 4)
      rw [seqOddRep_pos, seqPos_airExtend, hEq9] at h
      exact h
    have h222m : BWin true (seqPos (2 * m + 1) [1, 1, 1]) := by
      by_cases h4 : m = 4
      · subst h4; rw [← seqOddRep_pos]; exact h222_9
      · have hEq11 : 11 + 2 * (m - 5) = 2 * m + 1 := by omega
        have h := h222_11 (m - 5)
        rw [root222, seqOddRep_pos, seqPos_airExtend, hEq11] at h
        exact h
    exact bwin_empty_of_move3_roots (by omega)
      (lift9 [1, 0, 1] h212_9) h222m (lift9 [1, 2, 2] h233_9)
      (lift9 [1, 3, 3] h244_9) (lift9 [1, 4, 1] h252_9) (lift9 [1, 5, 2] h263_9)

-- ============================================================================
-- 4. `decide +kernel` Bundle Pilot (Paired Overflow Shadow → G-Mode Hybrid)
-- ============================================================================

namespace BundlePilot
open CompactShadow

-- Base shadow row on height 7 (`colsKind1`), ceiling = [5,5,5,5,1,5]:
-- col 4 has len = 1 = ceiling 4 (odd!), so col 4 can absorb paired `(W, B)` overflow!
private def baseCols : Col → PackedCol :=
  six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩

private def pilotShadow : ShadowFile where
  h0 := 7
  exact := false
  ceiling := six 5 5 5 5 1 5
  horizon := 5
  extDeps := []
  n := 1
  rows := .single (mkL1 2 2 2 2 2 3 0 0 1 0 0 0 (sp12 c3 c0 c1 c2 c5))

private theorem pilotShadow_ok : pilotShadow.check = true := by decide +kernel

private def pilotEntry : ExtShadowEntry where
  h0 := 7
  exact := false
  ceiling := six 5 5 5 5 1 5
  white := true
  cols := baseCols

private theorem pilotEntry_sound : ExtShadowSound [pilotEntry] :=
  shadowFile_entry_sound pilotShadow_ok extShadowSound_nil (i := 0) rfl

-- Real board at height 9 with 1 `(W, B)` overflow pair in col 4 (rows 1=W, 2=B → len=3, black=4):
private def overflowRep : OddRep :=
  ⟨9, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨3, 4⟩ ⟨0, 0⟩⟩

theorem pilot_overflow_import_ok :
    shadowImportCheckP false overflowRep true pilotEntry = true := by decide +kernel

/-- Proves `OddHybridCone false overflowRep.pos r → BWin true r` via paired overflow! -/
theorem pilot_overflow_gcone_bwin :
    ∀ r, OddHybridCone false overflowRep.pos r → BWin true r :=
  shadowImport_sound_G pilot_overflow_import_ok pilotEntry_sound

end BundlePilot

end C4W6OddWin.Bundle

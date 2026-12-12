/-
  OddShadowFile.lean
  Bitmask-accelerated, balanced-`RowTree` kernel verifier for Odd Shadow Projection
  (`ODD_SHADOW` infinite odd heights AND `ODD_SHADOW_FINITE` exact finite odd height):
  - Reuses `oddPairLeafCheckP` (`FiniteBWin.lean`) and `guardColsP` (`OddShadow.lean`)
    for ~100x faster Lean 4 kernel reduction.
  - Supports 1-ply (`terminal`, `ext`, `leaf`, `black`, `white`) AND 2-ply compressed
    WTM (`white2`: `winNow`, `leaf`, `step`, `ext`) shadow graphs.
  - Supports composable external shadow dependencies (`ExtShadowEntry` / `ExtShadowSound`).
  - `checkBlock` / `BlocksOK` / `checkOfBlocks` + `CompactShadow` non-inlining constructors
    + `checkBlock_join` for tiny `.olean` footprint and memory-safe parallel verification.
  - Includes a `decide +kernel` pilot exercising infinite `white2`, `leafChainP`, `ext`,
    and exact-finite shadows.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddShadow

namespace C4W6OddWin.Shadow

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)
open C4W6OddWin

-- ============================================================================
-- 1. Packed Column Operations & Equivalence of `oddPairLeafCheckP` to `oddPairLeafCheck`
-- ============================================================================

def packedColsList (cols : Col → PackedCol) : Stacks :=
  fun c => List.ofFn fun i : Fin (cols c).len => (cols c).black.testBit i.val

theorem oddRep_colsList_eq (p : OddRep) : p.colsList = packedColsList p.cols := rfl

@[simp] theorem packedColsList_length (cols : Col → PackedCol) (c : Col) :
    (packedColsList cols c).length = (cols c).len := List.length_ofFn

def dropPackedCol (pc : PackedCol) (white : Bool) : PackedCol :=
  ⟨pc.len + 1,
   if white then pc.black &&& lowBits pc.len
   else (pc.black &&& lowBits pc.len) ||| 2 ^ pc.len⟩

def dropColsP (cols : Col → PackedCol) (c : Col) (white : Bool) : Col → PackedCol :=
  fun j => if j == c then dropPackedCol (cols j) white else cols j

theorem dropColsP_list (cols : Col → PackedCol) (c : Col) (white : Bool) :
    packedColsList (dropColsP cols c white) = drop (packedColsList cols) c white := by
  funext j
  by_cases hj : j = c
  · subst hj
    apply List.ext_getElem
    · simp [packedColsList, dropColsP, dropPackedCol, drop]
    · intro i h1 h2
      have h1' : i < (cols j).len + 1 := by
        simpa [packedColsList, dropColsP, dropPackedCol] using h1
      simp only [packedColsList, dropColsP, dropPackedCol, drop,
        beq_self_eq_true, ↓reduceIte, List.getElem_ofFn]
      by_cases hilt : i < (cols j).len
      · rw [List.getElem_append_left (by simp [hilt])]
        simp only [List.getElem_ofFn]
        cases white
        · simp [Nat.testBit_or, lowBits, hilt, show (cols j).len ≠ i by omega]
        · simp [lowBits, hilt]
      · have hieq : i = (cols j).len := by omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
        cases white
        · simp [Nat.testBit_or, lowBits]
        · simp [lowBits]
  · simp only [drop, hj, ↓reduceIte]
    have hEq : dropColsP cols c white j = cols j := by
      simp [dropColsP, beq_eq_false_iff_ne.mpr hj]
    unfold packedColsList
    rw [hEq]

def sameColsP (a b : Col → PackedCol) : Bool :=
  allCols fun c =>
    ((a c).len == (b c).len) &&
    (((a c).black &&& lowBits (a c).len) == ((b c).black &&& lowBits (b c).len))

theorem sameColsP_iff {a b : Col → PackedCol} :
    sameColsP a b = true ↔ packedColsList a = packedColsList b := by
  unfold sameColsP
  rw [allCols_iff]
  constructor
  · intro h
    funext c
    have hc := Bool.and_eq_true_iff.mp (h c)
    have hLen : (a c).len = (b c).len := beq_iff_eq.mp hc.1
    have hBlk : ((a c).black &&& lowBits (a c).len) = ((b c).black &&& lowBits (b c).len) :=
      beq_iff_eq.mp hc.2
    apply List.ext_getElem
    · simp [hLen]
    · intro i h1 h2
      have h1' : i < (a c).len := by simpa using h1
      have h2' : i < (b c).len := by simpa using h2
      simp only [packedColsList, List.getElem_ofFn]
      have htb := congrArg (fun n => n.testBit i) hBlk
      simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, h1', h2',
        decide_true, Bool.and_true] at htb
      exact htb
  · intro hEq c
    have hc := congrFun hEq c
    have hLen : (a c).len = (b c).len := by
      have := congrArg List.length hc
      simpa using this
    simp only [Bool.and_eq_true, beq_iff_eq, hLen, true_and]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < (b c).len
    · have hiA : i < (a c).len := hLen ▸ hi
      have hget : (packedColsList a c)[i]'(by simp [hiA]) =
                  (packedColsList b c)[i]'(by simp [hi]) := by
        congr 1
      simp only [packedColsList, List.getElem_ofFn] at hget
      simp [hi, hget]
    · simp [hi]

def vblackP (cols : Col → PackedCol) : Bool :=
  let b0 := six (oddRepBlackMask ⟨0, cols⟩ 0) (oddRepBlackMask ⟨0, cols⟩ 1)
                (oddRepBlackMask ⟨0, cols⟩ 2) (oddRepBlackMask ⟨0, cols⟩ 3)
                (oddRepBlackMask ⟨0, cols⟩ 4) (oddRepBlackMask ⟨0, cols⟩ 5)
  maskFour b0

theorem vblackP_iff (cols : Col → PackedCol) :
    vblackP cols = true ↔ VBlack (packedColsList cols) := by
  unfold vblackP VBlack
  simp only [six_eta, maskFour_spec]
  rw [hasFour_window, hasFour_window]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun i => ?_⟩
    have := hw i
    rwa [← cellIsBlack_colsList ⟨0, cols⟩] at this
  · rintro ⟨w, hw⟩
    refine ⟨w, fun i => ?_⟩
    have := hw i
    rw [← oddRep_colsList_eq ⟨0, cols⟩] at this
    rwa [cellIsBlack_colsList ⟨0, cols⟩] at this

-- Private mirror helpers to lift `oddPairLeafCheckP` to `oddPairLeafCheck` (without touching `FiniteBWin.lean`)
private theorem oddRepBlackMask_four_eq' (p : OddRep) (hFit : ∀ j, (p.cols j).len ≤ p.h) :
    maskFour (oddRepBlackMask p) = oddRepFour p false := by
  unfold oddRepFour
  congr 1; funext c
  have hmin : min p.h (p.cols c).len = (p.cols c).len := Nat.min_eq_right (hFit c)
  simp only [oddRepBlackMask, hmin, Bool.false_eq_true, ↓reduceIte]
  exact Nat.and_comm _ _

private theorem isStaticBlackThreatP_eq' {p : OddRep}
    (hFit : ∀ j, (p.cols j).len ≤ p.h)
    (hNoB : oddRepFour p false = false) (c : Col) (y : Nat) :
    isStaticBlackThreatP p (oddRepBlackMask p) c y = isStaticBlackThreat p.h p.colsList c y := by
  apply Bool.eq_iff_iff.mpr
  rw [isStaticBlackThreat_iff]
  unfold isStaticBlackThreatP StaticBlackThreat
  simp only [Bool.and_eq_true, decide_eq_true_eq, OddRep.colsList, List.length_ofFn]
  constructor
  · rintro ⟨⟨hle, hlt⟩, hM⟩
    refine ⟨hle, hlt, ?_⟩
    rw [maskFour_spec, hasFour_window] at hM
    obtain ⟨w, hw⟩ := hM
    have hNotAll : ¬ (∀ i, (oddRepBlackMask p (w.col i)).testBit (w.row i) = true) := by
      intro hall
      have hB4 : maskFour (oddRepBlackMask p) = true := by
        rw [maskFour_spec, hasFour_window]; exact ⟨w, hall⟩
      rw [oddRepBlackMask_four_eq' p hFit, hNoB] at hB4
      cases hB4
    have hEx : ∃ k : Fin 4, ¬ ((oddRepBlackMask p (w.col k)).testBit (w.row k) = true) :=
      Classical.byContradiction fun h => hNotAll fun i =>
        Classical.byContradiction fun hi => h ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hEx
    have hkEq : w.col k = c ∧ w.row k = y := by
      rcases (addBit_bit _ _ _ _ _).mp (hw k) with hOld | hNew
      · exact False.elim (hk hOld)
      · exact hNew
    refine ⟨w, k, hkEq.1, hkEq.2, fun j hjk => ?_⟩
    rw [cellIsBlack_colsList]
    rcases (addBit_bit _ _ _ _ _).mp (hw j) with hOld | ⟨hcj, hrj⟩
    · exact hOld
    · exact False.elim (hjk (window_inj w j k (hcj.trans hkEq.1.symm) (hrj.trans hkEq.2.symm)))
  · rintro ⟨hle, hlt, w, k, hck, hrk, hall⟩
    refine ⟨⟨hle, hlt⟩, ?_⟩
    rw [maskFour_spec, hasFour_window]
    refine ⟨w, fun i => (addBit_bit _ _ _ _ _).mpr ?_⟩
    by_cases hik : i = k
    · subst hik; exact Or.inr ⟨hck, hrk⟩
    · left; rw [← cellIsBlack_colsList]; exact hall i hik

private theorem maskFour_eq_hasFourBounded' {H : Nat} {m : Col → Nat} {P : Col → Nat → Bool}
    (hBit : ∀ c y, (m c).testBit y = P c y)
    (hBound : ∀ c y, P c y = true → y < H) :
    maskFour m = hasFourBounded H P := by
  apply Bool.eq_iff_iff.mpr
  rw [maskFour_spec, hasFourBounded_iff hBound]
  have hEq : (fun c y => (m c).testBit y = true) = (fun c y => P c y = true) := by
    funext c y; rw [hBit c y]
  rw [hEq]

/-- Equivalence lifting `oddPairLeafCheckP` to `oddPairLeafCheck` (or `VBlack` when
    Black already has a 4-in-a-row on `p`). -/
theorem oddPairLeafCheckP_implies_vblack_or_check {p : OddRep} {spec : OddCertSpec}
    (hFitAll : ∀ c, (p.cols c).len ≤ p.h)
    (hok : oddPairLeafCheckP p spec = true) :
    VBlack p.colsList ∨ oddPairLeafCheck p.h p.colsList spec = true := by
  by_cases hB4 : oddRepFour p false = true
  · left
    rw [← oddRepBlackMask_four_eq' p hFitAll] at hB4
    rw [oddRep_colsList_eq, ← vblackP_iff p.cols]
    unfold vblackP; simp only [six_eta]; exact hB4
  · right
    have hNoB : oddRepFour p false = false := Bool.eq_false_iff.mpr hB4
    unfold oddPairLeafCheckP at hok
    rw [ite_eq_right hB4] at hok
    simp only [six_eta, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hOdd, hFitB⟩, hPairsP⟩, hKind⟩ := hok
    have hFit : ∀ c, (p.cols c).len ≤ p.h := fun c => Nat.ble_eq.mp (allCols_iff.mp hFitB c)
    have hThreat : ∀ c y, isStaticBlackThreatP p (oddRepBlackMask p) c y =
        isStaticBlackThreat p.h p.colsList c y :=
      fun c y => isStaticBlackThreatP_eq' hFit hNoB c y
    have hStartEq (c : Col) : startRowP p c = startRow p.colsList c := by
      simp [startRowP, startRow, OddRep.colsList]
    have hCapEq : ∀ c, capOtherP p (oddRepBlackMask p) c = capOther p.h p.colsList c := by
      intro c; unfold capOtherP capOther capOtherOpt
      dsimp only; congr 1; congr 1; funext y; rw [hStartEq, hThreat]
    have hCapFun : (fun c => capOtherP p (oddRepBlackMask p) c) = capOther p.h p.colsList :=
      funext hCapEq
    have hCapLe : ∀ c, capOther p.h p.colsList c ≤ p.h := capOther_le p.h p.colsList
    have hBaseWBit (c : Col) (y : Nat) :
        (baseWOtherM p (oddBits p.h) (capOther p.h p.colsList) c).testBit y =
          baseWOther p.h p.colsList c y := by
      simp only [baseWOtherM, baseWOther, Nat.testBit_and, bandBits_bit, oddBits_bit, hStartEq]
      have hcle := hCapLe c
      by_cases h1 : startRow p.colsList c ≤ y <;> by_cases h2 : y < capOther p.h p.colsList c <;>
        by_cases h3 : y % 2 = 1 <;> simp [h1, h2, h3] <;> omega
    have hBaseBBit (c : Col) (y : Nat) :
        (baseBOtherM p (evenBits p.h) (capOther p.h p.colsList) c).testBit y =
          baseBOther p.h p.colsList c y := by
      simp only [baseBOtherM, baseBOther, Nat.testBit_and, bandBits_bit, evenBits_bit, hStartEq]
      have hcle := hCapLe c
      by_cases h1 : startRow p.colsList c ≤ y <;> by_cases h2 : y < capOther p.h p.colsList c <;>
        by_cases h3 : y % 2 = 0 <;> simp [h1, h2, h3] <;> omega
    unfold oddPairLeafCheck
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, OddRep.colsList, List.length_ofFn]
    refine ⟨⟨⟨hOdd, fun c _ => hFit c⟩, ?_⟩, ?_⟩
    · simpa [validEvenPairsP, validEvenPairs, OddRep.colsList] using hPairsP
    · cases hsk : spec.kind with
      | multiCap =>
        simp only [hsk, hCapFun] at hKind ⊢
        have hBstarEq : bstarOptP p (oddRepBlackMask p) spec.cstar =
            bstarOpt p.h p.colsList spec.cstar := by
          unfold bstarOptP bstarOpt; congr 1; funext y
          simp only [OddRep.colsList, List.length_ofFn, hThreat]
        rw [hBstarEq] at hKind
        cases hb : bstarOpt p.h p.colsList spec.cstar with
        | none => simp [hb] at hKind
        | some bstar =>
          simp only [hb] at hKind ⊢
          have hbLt : bstar < p.h := ((firstMatching_some _ _ _).mp hb).1
          rw [List.all_eq_true] at hKind ⊢
          intro o ho
          have hoOk := hKind o ho
          have hwBit (c : Col) (y : Nat) :
              (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                (capOther p.h p.colsList) spec.cstar bstar o c).testBit y =
              wMaxKind1 p.h p.colsList spec.cstar bstar o c y := by
            unfold wMaxKind1M wMaxKind1
            simp only [Nat.testBit_or, cellIsWhite_colsList, OddRep.colsList, List.length_ofFn]
            congr 1
            by_cases hcs : c = spec.cstar
            · subst hcs
              simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_and, bandBits_bit, evenBits_bit]
              by_cases h1 : (p.cols spec.cstar).len ≤ y <;> by_cases h2 : y < bstar <;>
                by_cases h3 : y % 2 = 0 <;> simp [h1, h2, h3] <;> omega
            · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
              by_cases hpar : (p.cols c).len % 2 = 1
              · simp only [hpar, beq_self_eq_true, ↓reduceIte]; exact hBaseWBit c y
              · have hpf : ((p.cols c).len % 2 == 1) = false := beq_eq_false_iff_ne.mpr hpar
                simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, hBaseWBit]
                congr 1; cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
          have hbBit (c : Col) (y : Nat) :
              (bMaxKind1M p (oddRepBlackMask p) (evenBits p.h) (oddBits p.h)
                (capOther p.h p.colsList) spec.cstar bstar o c).testBit y =
              bMaxKind1 p.h p.colsList spec.cstar bstar o c y := by
            unfold bMaxKind1M bMaxKind1
            simp only [Nat.testBit_or, cellIsBlack_colsList, OddRep.colsList, List.length_ofFn]
            congr 1
            by_cases hcs : c = spec.cstar
            · subst hcs
              simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_and, bandBits_bit, oddBits_bit]
              by_cases h1 : (p.cols spec.cstar).len ≤ y <;> by_cases h2 : y < bstar <;>
                by_cases h3 : y % 2 = 1 <;> simp [h1, h2, h3] <;> omega
            · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
              by_cases hpar : (p.cols c).len % 2 = 1
              · simp only [hpar, beq_self_eq_true, ↓reduceIte]; exact hBaseBBit c y
              · have hpf : ((p.cols c).len % 2 == 1) = false := beq_eq_false_iff_ne.mpr hpar
                simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, hBaseBBit]
                congr 1; cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
          have hwBound : ∀ c y, wMaxKind1 p.h p.colsList spec.cstar bstar o c y = true → y < p.h := by
            intro c y hy; unfold wMaxKind1 at hy
            rcases Bool.or_eq_true_iff.mp hy with hw | hr
            · exact Nat.lt_of_lt_of_le (cellIsWhite_lt hw) (by simpa [OddRep.colsList] using hFit c)
            · split at hr
              · simp only [decide_eq_true_eq] at hr; omega
              · split at hr
                · simp only [baseWOther, decide_eq_true_eq] at hr; have := hCapLe c; omega
                · rcases Bool.or_eq_true_iff.mp hr with hb1 | hb2
                  · simp only [decide_eq_true_eq, OddRep.colsList, List.length_ofFn] at hb1
                    have hfc := hFit c
                    have hEvenC : (p.cols c).len % 2 ≠ 1 := by
                      rename_i hne; intro h; apply hne; simp [OddRep.colsList, h]
                    have hOddEq : p.h % 2 = 1 := beq_iff_eq.mp hOdd
                    omega
                  · simp only [baseWOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
          have hbBound : ∀ c y, bMaxKind1 p.h p.colsList spec.cstar bstar o c y = true → y < p.h := by
            intro c y hy; unfold bMaxKind1 at hy
            rcases Bool.or_eq_true_iff.mp hy with hb0 | hr
            · exact Nat.lt_of_lt_of_le (cellIsBlack_lt hb0) (by simpa [OddRep.colsList] using hFit c)
            · split at hr
              · simp only [decide_eq_true_eq] at hr; omega
              · split at hr
                · simp only [baseBOther, decide_eq_true_eq] at hr; have := hCapLe c; omega
                · rcases Bool.or_eq_true_iff.mp hr with hb1 | hb2
                  · simp only [decide_eq_true_eq, OddRep.colsList, List.length_ofFn] at hb1
                    have hfc := hFit c
                    have hEvenC : (p.cols c).len % 2 ≠ 1 := by
                      rename_i hne; intro h; apply hne; simp [OddRep.colsList, h]
                    have hOddEq : p.h % 2 = 1 := beq_iff_eq.mp hOdd
                    omega
                  · simp only [baseBOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
          have hFourW := maskFour_eq_hasFourBounded' hwBit hwBound
          rw [hFourW] at hoOk
          by_cases h4w : hasFourBounded p.h (wMaxKind1 p.h p.colsList spec.cstar bstar o) = true
          · simp only [h4w, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hoOk ⊢
            refine ⟨hoOk.1, ?_⟩
            have hTP := hoOk.2
            unfold checkTimingOrientationP at hTP; unfold checkTimingOrientation
            rw [List.all_eq_true] at hTP ⊢
            intro baseY hBaseMem; rw [List.all_eq_true]; intro a ha
            by_cases hAllW : ((Encoding.fins 4).xs.all fun i =>
                wMaxKind1 p.h p.colsList spec.cstar bstar o (a.col i) (baseY + a.dy i)) = true
            · rw [ite_eq_left hAllW]
              have hLineM : (lineMaskP (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                  (capOther p.h p.colsList) spec.cstar bstar o) a).testBit baseY = true := by
                rw [lineMaskP_bit]; simpa only [hwBit] using hAllW
              have hLineNe : lineMaskP (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                  (capOther p.h p.colsList) spec.cstar bstar o) a ≠ 0 := by
                intro h0; rw [testBit_zero_of_eq_zero _ h0] at hLineM; cases hLineM
              have hA := hTP a ha
              simp only [beq_eq_false_iff_ne.mpr hLineNe, Bool.false_eq_true, ↓reduceIte] at hA
              have hBY := (List.all_eq_true.mp hA) baseY hBaseMem
              rw [ite_eq_left hLineM] at hBY
              have hSlotEq : ∀ last j c, slotContribP p spec.pairs a baseY last j c =
                  slotContrib p.colsList spec.pairs a baseY last j c := fun _ _ _ => by
                simp [slotContribP, slotContrib, OddRep.colsList]
              have hRawEq : ∀ last c, rawMinHP p spec.pairs a baseY last c =
                  rawMinH p.colsList spec.pairs a baseY last c := fun last c => by
                simp only [rawMinHP, rawMinH, OddRep.colsList, List.length_ofFn, hSlotEq]
              have hMinEq : ∀ last c, timingMinHP p spec.pairs a baseY last c =
                  timingMinH p.colsList spec.pairs a baseY last c := fun last c => by
                unfold timingMinHP timingMinH; simp only [OddRep.colsList, List.length_ofFn, hRawEq]
                cases partnerOf spec.pairs c <;> simp
              have hImpEq : ∀ last, timingImpossibleP p (capOther p.h p.colsList) spec.cstar bstar a baseY last =
                  timingImpossible p.h p.colsList spec.cstar bstar a baseY last := fun last => by
                simp only [timingImpossibleP, timingImpossible, OddRep.colsList, List.length_ofFn]
              unfold checkOneLineTimingP at hBY; unfold checkOneLineTiming
              simp only [OddRep.colsList, List.length_ofFn, Bool.and_eq_true, List.all_eq_true] at hBY ⊢
              refine ⟨hBY.1, fun last hlast => ?_⟩
              have hl := hBY.2 last hlast
              by_cases hlt : baseY + a.dy last < (p.cols (a.col last)).len
              · simp [hlt]
              · simp only [hlt, ↓reduceIte, hImpEq] at hl ⊢
                by_cases himp : timingImpossible p.h p.colsList spec.cstar bstar a baseY last = true
                · simp [himp]
                · simp only [himp] at hl ⊢
                  have hPrefEq : maskFour (fun c =>
                      bMaxKind1M p (oddRepBlackMask p) (evenBits p.h) (oddBits p.h)
                        (capOther p.h p.colsList) spec.cstar bstar o c &&&
                      lowBits (timingMinHP p spec.pairs a baseY last c)) =
                    hasFourBounded p.h (fun c y =>
                      decide (y < timingMinH p.colsList spec.pairs a baseY last c) &&
                      bMaxKind1 p.h p.colsList spec.cstar bstar o c y) := by
                    apply maskFour_eq_hasFourBounded'
                    · intro c y
                      simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one,
                        hbBit, hMinEq, Bool.and_comm]
                    · intro c y hy
                      exact hbBound c y (Bool.and_eq_true_iff.mp hy).2
                  rw [← hPrefEq]; exact hl
            · rw [ite_eq_right hAllW]
          · simp [h4w]
      | stacked2A =>
        simp only [hsk, hCapFun, Bool.and_eq_true, decide_eq_true_eq] at hKind ⊢
        obtain ⟨⟨hDOdd, hDLt⟩, hSt⟩ := hKind
        have hOptEq : stacked2AOptP p (oddRepBlackMask p) spec.dcol =
            stacked2AOpt p.h p.colsList spec.dcol := by
          unfold stacked2AOptP stacked2AOpt; congr 1; funext y
          simp only [OddRep.colsList, List.length_ofFn, hThreat]
        rw [hOptEq] at hSt
        refine ⟨⟨hDOdd, hDLt⟩, ?_⟩
        cases hb : stacked2AOpt p.h p.colsList spec.dcol with
        | none => simp [hb] at hSt
        | some b =>
          simp only [hb] at hSt ⊢
          have hbSpec := ((firstMatching_some _ _ _).mp hb).2.1
          simp only [Bool.and_eq_true, isStaticBlackThreat_iff] at hbSpec
          have hb1Lt : b + 1 < p.h := hbSpec.2.2.1
          unfold checkStackedPatternsP at hSt; unfold checkStackedPatterns
          simp only [OddRep.colsList, List.length_ofFn, List.all_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at hSt ⊢
          intro o ho; obtain ⟨hP0, hP1⟩ := hSt o ho
          have hStackEq (dPatM : Nat) (dPat : Nat → Bool)
              (hdBit : ∀ y, dPatM.testBit y = dPat y)
              (hdBound : ∀ y, dPat y = true → y < p.h) :
              maskFour (wMaxStackedM p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                (capOther p.h p.colsList) spec.cstar spec.dcol o dPatM) =
              hasFourBounded p.h (wMaxStacked p.h p.colsList spec.cstar spec.dcol o dPat) := by
            apply maskFour_eq_hasFourBounded'
            · intro c y; unfold wMaxStackedM wMaxStacked
              simp only [Nat.testBit_or, cellIsWhite_colsList, OddRep.colsList, List.length_ofFn]
              congr 1
              by_cases hcs : c = spec.cstar
              · subst hcs
                simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_and, bandBits_bit, evenBits_bit]
                by_cases h1 : (p.cols spec.cstar).len ≤ y <;> by_cases h2 : y < p.h <;>
                  by_cases h3 : y % 2 = 0 <;> simp [h1, h2, h3]
              · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
                by_cases hcd : c = spec.dcol
                · subst hcd; simp only [beq_self_eq_true, ↓reduceIte, hdBit]
                · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte]
                  by_cases hpar : (p.cols c).len % 2 = 1
                  · simp only [hpar, beq_self_eq_true, ↓reduceIte]; exact hBaseWBit c y
                  · have hpf : ((p.cols c).len % 2 == 1) = false := beq_eq_false_iff_ne.mpr hpar
                    simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, hBaseWBit]
                    congr 1; cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
            · intro c y hy; unfold wMaxStacked at hy
              rcases Bool.or_eq_true_iff.mp hy with hw | hr
              · exact Nat.lt_of_lt_of_le (cellIsWhite_lt hw) (by simpa [OddRep.colsList] using hFit c)
              · split at hr
                · simp only [decide_eq_true_eq] at hr; omega
                · split at hr
                  · exact hdBound y hr
                  · split at hr
                    · simp only [baseWOther, decide_eq_true_eq] at hr; have := hCapLe c; omega
                    · rcases Bool.or_eq_true_iff.mp hr with hb1 | hb2
                      · simp only [decide_eq_true_eq, OddRep.colsList, List.length_ofFn] at hb1
                        have hfc := hFit c
                        have hEvenC : (p.cols c).len % 2 ≠ 1 := by
                          rename_i hne; intro h; apply hne; simp [OddRep.colsList, h]
                        have hOddEq : p.h % 2 = 1 := beq_iff_eq.mp hOdd
                        omega
                      · simp only [baseWOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
          constructor
          · rw [← hStackEq (dPatPhase0M (p.cols spec.dcol).len (b + 1) (oddBits p.h))
              (dPatPhase0 (p.cols spec.dcol).len (b + 1))]
            · exact hP0
            · intro y
              simp only [dPatPhase0M, dPatPhase0, Nat.testBit_and, bandBits_bit, oddBits_bit]
              by_cases h1 : (p.cols spec.dcol).len ≤ y <;> by_cases h2 : y < b + 1 <;>
                by_cases h3 : y % 2 = 1 <;> simp [h1, h2, h3] <;> omega
            · intro y hy; simp only [dPatPhase0, decide_eq_true_eq] at hy; omega
          · intro s hs; have hPs := hP1 s hs
            by_cases hcond : (p.cols spec.dcol).len ≤ s ∧ s % 2 = 1
            · simp only [hcond.1, hcond.2, decide_true, beq_self_eq_true, and_self,
                ↓reduceIte, Bool.not_eq_true'] at hPs ⊢
              rw [← hStackEq (dPatPhase1M (p.cols spec.dcol).len b s (evenBits p.h) (oddBits p.h))
                (dPatPhase1 (p.cols spec.dcol).len b s)]
              · exact hPs
              · intro y
                simp only [dPatPhase1M, dPatPhase1, Nat.testBit_or, Nat.testBit_and, bandBits_bit,
                  evenBits_bit, oddBits_bit]
                have hsLt : s < b := List.mem_range.mp hs
                by_cases h1 : (p.cols spec.dcol).len ≤ y <;> by_cases h2 : y < s <;>
                  by_cases h3 : y % 2 = 1 <;> by_cases h4 : s + 1 ≤ y <;> by_cases h5 : y < b <;>
                  by_cases h6 : y % 2 = 0 <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
              · intro y hy; simp only [dPatPhase1, decide_eq_true_eq] at hy
                have hsLt : s < b := List.mem_range.mp hs; omega
            · have hcf : ¬ (decide ((p.cols spec.dcol).len ≤ s) = true ∧ (s % 2 == 1) = true) := by
                rintro ⟨h1, h2⟩; exact hcond ⟨decide_eq_true_eq.mp h1, beq_iff_eq.mp h2⟩
              rw [ite_eq_right hcf]
      | stacked2B =>
        simp only [hsk, hCapFun, Bool.and_eq_true, decide_eq_true_eq] at hKind ⊢
        obtain ⟨⟨hDOdd, hDLt⟩, hSt⟩ := hKind
        have hOptEq : stacked2BOptP p (oddRepBlackMask p) spec.dcol =
            stacked2BOpt p.h p.colsList spec.dcol := by
          unfold stacked2BOptP stacked2BOpt; congr 1; funext y
          simp only [OddRep.colsList, List.length_ofFn, hThreat]
        rw [hOptEq] at hSt
        refine ⟨⟨hDOdd, hDLt⟩, ?_⟩
        cases hb : stacked2BOpt p.h p.colsList spec.dcol with
        | none => simp [hb] at hSt
        | some b =>
          simp only [hb] at hSt ⊢
          have hbSpec := ((firstMatching_some _ _ _).mp hb).2.1
          simp only [Bool.and_eq_true, isStaticBlackThreat_iff] at hbSpec
          have hb1Lt : b + 1 < p.h := hbSpec.2.2.1
          unfold checkStackedPatternsP at hSt; unfold checkStackedPatterns
          simp only [OddRep.colsList, List.length_ofFn, List.all_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at hSt ⊢
          intro o ho; obtain ⟨hP0, hP1⟩ := hSt o ho
          have hStackEq (dPatM : Nat) (dPat : Nat → Bool)
              (hdBit : ∀ y, dPatM.testBit y = dPat y)
              (hdBound : ∀ y, dPat y = true → y < p.h) :
              maskFour (wMaxStackedM p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                (capOther p.h p.colsList) spec.cstar spec.dcol o dPatM) =
              hasFourBounded p.h (wMaxStacked p.h p.colsList spec.cstar spec.dcol o dPat) := by
            apply maskFour_eq_hasFourBounded'
            · intro c y; unfold wMaxStackedM wMaxStacked
              simp only [Nat.testBit_or, cellIsWhite_colsList, OddRep.colsList, List.length_ofFn]
              congr 1
              by_cases hcs : c = spec.cstar
              · subst hcs
                simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_and, bandBits_bit, evenBits_bit]
                by_cases h1 : (p.cols spec.cstar).len ≤ y <;> by_cases h2 : y < p.h <;>
                  by_cases h3 : y % 2 = 0 <;> simp [h1, h2, h3]
              · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
                by_cases hcd : c = spec.dcol
                · subst hcd; simp only [beq_self_eq_true, ↓reduceIte, hdBit]
                · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte]
                  by_cases hpar : (p.cols c).len % 2 = 1
                  · simp only [hpar, beq_self_eq_true, ↓reduceIte]; exact hBaseWBit c y
                  · have hpf : ((p.cols c).len % 2 == 1) = false := beq_eq_false_iff_ne.mpr hpar
                    simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, hBaseWBit]
                    congr 1; cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
            · intro c y hy; unfold wMaxStacked at hy
              rcases Bool.or_eq_true_iff.mp hy with hw | hr
              · exact Nat.lt_of_lt_of_le (cellIsWhite_lt hw) (by simpa [OddRep.colsList] using hFit c)
              · split at hr
                · simp only [decide_eq_true_eq] at hr; omega
                · split at hr
                  · exact hdBound y hr
                  · split at hr
                    · simp only [baseWOther, decide_eq_true_eq] at hr; have := hCapLe c; omega
                    · rcases Bool.or_eq_true_iff.mp hr with hb1 | hb2
                      · simp only [decide_eq_true_eq, OddRep.colsList, List.length_ofFn] at hb1
                        have hfc := hFit c
                        have hEvenC : (p.cols c).len % 2 ≠ 1 := by
                          rename_i hne; intro h; apply hne; simp [OddRep.colsList, h]
                        have hOddEq : p.h % 2 = 1 := beq_iff_eq.mp hOdd
                        omega
                      · simp only [baseWOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
          constructor
          · rw [← hStackEq (dPatPhase0M (p.cols spec.dcol).len b (oddBits p.h))
              (dPatPhase0 (p.cols spec.dcol).len b)]
            · exact hP0
            · intro y
              simp only [dPatPhase0M, dPatPhase0, Nat.testBit_and, bandBits_bit, oddBits_bit]
              by_cases h1 : (p.cols spec.dcol).len ≤ y <;> by_cases h2 : y < b <;>
                by_cases h3 : y % 2 = 1 <;> simp [h1, h2, h3] <;> omega
            · intro y hy; simp only [dPatPhase0, decide_eq_true_eq] at hy; omega
          · intro s hs; have hPs := hP1 s hs
            by_cases hcond : (p.cols spec.dcol).len ≤ s ∧ s % 2 = 1
            · simp only [hcond.1, hcond.2, decide_true, beq_self_eq_true, and_self,
                ↓reduceIte, Bool.not_eq_true'] at hPs ⊢
              rw [← hStackEq (dPatPhase1M (p.cols spec.dcol).len (b + 1) s (evenBits p.h) (oddBits p.h))
                (dPatPhase1 (p.cols spec.dcol).len (b + 1) s)]
              · exact hPs
              · intro y
                simp only [dPatPhase1M, dPatPhase1, Nat.testBit_or, Nat.testBit_and, bandBits_bit,
                  evenBits_bit, oddBits_bit]
                have hsLt : s < b + 1 := List.mem_range.mp hs
                by_cases h1 : (p.cols spec.dcol).len ≤ y <;> by_cases h2 : y < s <;>
                  by_cases h3 : y % 2 = 1 <;> by_cases h4 : s + 1 ≤ y <;> by_cases h5 : y < b + 1 <;>
                  by_cases h6 : y % 2 = 0 <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
              · intro y hy; simp only [dPatPhase1, decide_eq_true_eq] at hy
                have hsLt : s < b + 1 := List.mem_range.mp hs; omega
            · have hcf : ¬ (decide ((p.cols spec.dcol).len ≤ s) = true ∧ (s % 2 == 1) = true) := by
                rintro ⟨h1, h2⟩; exact hcond ⟨decide_eq_true_eq.mp h1, beq_iff_eq.mp h2⟩
              rw [ite_eq_right hcf]

/-- Regularity side-condition for stacked leaves in a shadow graph:
    `dcol` cannot be a growing column (`len < k dcol`, or in exact mode `k dcol = H`). -/
def regularP (exact : Bool) (H : Nat) (k : Rank) (cols : Col → PackedCol) (a : OddCertSpec) : Bool :=
  a.kind == .multiCap || decide ((cols a.dcol).len < k a.dcol) || (exact && k a.dcol == H)

/-- Bitmask-accelerated leaf chain checker covering `H, H+2, ...` (or just `H` when `exact = true`). -/
def leafChainP (exact : Bool) (k : Rank) (cols : Col → PackedCol) (H : Nat) : List OddCertSpec → Bool
  | [] => false
  | a :: more =>
    oddPairLeafCheckP ⟨H, cols⟩ a &&
    regularP exact H k cols a &&
    (exact || allCols (fun c => Nat.ble ((cols c).len + 4) H) || leafChainP exact k cols (H + 2) more)

theorem leafChainP_sound {exact : Bool} {k : Rank} {cols : Col → PackedCol}
    (specs : List OddCertSpec) {H : Nat} (hOdd : H % 2 = 1)
    (hFit : ∀ c, (cols c).len ≤ H)
    (hOk : leafChainP exact k cols H specs = true)
    (n : Nat) (hn : exact = true → n = 0) :
    VBlack (packedColsList cols) ∨
    ∃ a, oddPairLeafCheck (H + 2 * n) (packedColsList cols) a = true ∧
      (a.kind ≠ .multiCap → (packedColsList cols a.dcol).length < k a.dcol ∨ k a.dcol = H + 2 * n) := by
  induction specs generalizing H n with
  | nil => simp [leafChainP] at hOk
  | cons a more ih =>
    unfold leafChainP at hOk
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hOk
    obtain ⟨⟨hLeaf, hReg⟩, hTail⟩ := hOk
    rcases oddPairLeafCheckP_implies_vblack_or_check hFit hLeaf with hVB | hChk
    · exact Or.inl hVB
    · rw [oddRep_colsList_eq] at hChk
      have hRegProp : ∀ m : Nat, (exact = true → m = 0) →
          a.kind ≠ .multiCap →
          (packedColsList cols a.dcol).length < k a.dcol ∨ k a.dcol = H + 2 * m := by
        intro m hm hne
        unfold regularP at hReg
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hReg
        rcases hReg with (hK | hLt) | ⟨hEx, hEqH⟩
        · exact False.elim (hne hK)
        · left; simpa [packedColsList] using hLt
        · right; rw [hm hEx]; omega
      rcases hTail with (hEx | hRoom) | hNext
      · have hn0 := hn hEx; subst hn0
        exact Or.inr ⟨a, by simpa using hChk, hRegProp 0 hn⟩
      · have hRoom' : ∀ c : Col, (packedColsList cols c).length + 4 ≤ H := fun c => by
          simpa [packedColsList] using Nat.ble_eq.mp (allCols_iff.mp hRoom c)
        exact Or.inr ⟨a, oddPairLeafCheck_airExtend hOdd hRoom' hChk n, hRegProp n hn⟩
      · cases n with
        | zero =>
          exact Or.inr ⟨a, by simpa using hChk, hRegProp 0 hn⟩
        | succ m =>
          have hExF : exact = false := by
            cases hE : exact
            · rfl
            · have := hn hE; omega
          have hEq : H + 2 * (m + 1) = (H + 2) + 2 * m := by omega
          rw [hEq]
          exact ih (by omega) (fun c => by have := hFit c; omega) hNext m (by simp [hExF])

-- ============================================================================
-- 2. Balanced-`RowTree` Shadow File Verifier (`ShadowFile`)
-- ============================================================================

/-- Verified external shadow row imported by `kind == 'X'` edges. -/
structure ExtShadowEntry where
  h0 : Nat
  exact : Bool
  ceiling : Rank
  white : Bool
  cols : Col → PackedCol

def ExtShadowSound (entries : List ExtShadowEntry) : Prop :=
  ∀ e ∈ entries, ∀ (j : Nat) (t : Rank),
    (e.exact = true → j = 0) →
    Fits (e.h0 + 2 * j) e.ceiling (packedColsList e.cols) t →
    ¬ Four (prefixPos (e.h0 + 2 * j) t (shadowPaint (packedColsList e.cols))) true →
    BWin e.white (prefixPos (e.h0 + 2 * j) t (shadowPaint (packedColsList e.cols)))

theorem extShadowSound_nil : ExtShadowSound [] := by
  intro e he; cases he

inductive ShadowReply2 where
  | winNow (w b : Col)
  | leaf (w b : Col) (specs : List OddCertSpec)
  | step (w b : Col) (dst : Nat)
  | ext (w b : Col) (idx : Nat)

def ShadowReply2.wMove : ShadowReply2 → Col
  | .winNow w _ => w
  | .leaf w _ _ => w
  | .step w _ _ => w
  | .ext w _ _ => w

inductive ShadowPayload where
  | terminal
  | ext (idx : Nat)
  | leaf (specs : List OddCertSpec)
  | black (c : Col) (dst : Nat)
  | white (edges : List (Col × Nat))
  | white2 (replies : List ShadowReply2)

structure ShadowRow where
  cols : Col → PackedCol
  white : Bool
  payload : ShadowPayload

structure ShadowFile where
  h0 : Nat
  exact : Bool
  ceiling : Rank
  horizon : Nat
  extDeps : List ExtShadowEntry
  n : Nat
  rows : RowTree ShadowRow n

def ShadowFile.guardBound (f : ShadowFile) : Nat :=
  if f.exact then f.h0 else f.horizon + 1

def ShadowFile.checkHeader (f : ShadowFile) : Bool :=
  (f.h0 % 2 == 1) &&
  (f.exact || f.horizon % 2 == 1) &&
  allCols fun c =>
    (f.ceiling c % 2 == 1) && Nat.ble (f.ceiling c) f.h0 &&
    (f.exact || Nat.ble (f.ceiling c) f.horizon)

def ShadowFile.checkEdge (f : ShadowFile) (dst : Nat) (w : Bool) (cols : Col → PackedCol) : Bool :=
  (f.rows.lookup dst).any fun r => (r.white == w) && sameColsP r.cols cols

def ShadowFile.checkExt (f : ShadowFile) (w : Bool) (cols : Col → PackedCol) (idx : Nat) : Bool :=
  match f.extDeps[idx]? with
  | none => false
  | some e =>
    (e.white == w) &&
    sameColsP cols e.cols &&
    (e.h0 % 2 == 1) && Nat.ble e.h0 f.h0 &&
    (!e.exact || (f.exact && e.h0 == f.h0)) &&
    allCols (fun c => Nat.ble (cols c).len (e.ceiling c)) &&
    allCols (fun c =>
      if (cols c).len == f.ceiling c && (!f.exact || f.ceiling c < f.h0) then
        (cols c).len == e.ceiling c
      else true)

def ShadowFile.checkReply2 (f : ShadowFile) (cols : Col → PackedCol) : ShadowReply2 → Bool
  | .winNow w b =>
    let q1 := dropColsP cols w true
    decide ((q1 b).len < f.ceiling b) &&
    vblackP (dropColsP q1 b false)
  | .leaf w b specs =>
    let q1 := dropColsP cols w true
    decide ((q1 b).len < f.ceiling b) &&
    leafChainP f.exact f.ceiling (dropColsP q1 b false) f.h0 specs
  | .step w b dst =>
    let q1 := dropColsP cols w true
    decide ((q1 b).len < f.ceiling b) &&
    f.checkEdge dst true (dropColsP q1 b false)
  | .ext w b idx =>
    let q1 := dropColsP cols w true
    decide ((q1 b).len < f.ceiling b) &&
    f.checkExt true (dropColsP q1 b false) idx

def ShadowFile.checkPayload (f : ShadowFile) (r : ShadowRow) : ShadowPayload → Bool
  | .terminal => vblackP r.cols
  | .ext idx => f.checkExt r.white r.cols idx
  | .leaf specs => r.white && leafChainP f.exact f.ceiling r.cols f.h0 specs
  | .black c dst =>
    !r.white && decide ((r.cols c).len < f.ceiling c) &&
    f.checkEdge dst true (dropColsP r.cols c false)
  | .white edges =>
    r.white &&
    (Encoding.fins 6).xs.any (fun c => decide ((r.cols c).len < f.ceiling c)) &&
    guardColsP f.guardBound f.ceiling ⟨f.h0, r.cols⟩ &&
    allCols fun c =>
      if (r.cols c).len < f.ceiling c then
        edges.any fun e => (e.1 == c) && f.checkEdge e.2 false (dropColsP r.cols c true)
      else true
  | .white2 replies =>
    r.white &&
    (Encoding.fins 6).xs.any (fun c => decide ((r.cols c).len < f.ceiling c)) &&
    guardColsP f.guardBound f.ceiling ⟨f.h0, r.cols⟩ &&
    allCols fun c =>
      if (r.cols c).len < f.ceiling c then
        replies.any fun rp => (rp.wMove == c) && f.checkReply2 r.cols rp
      else true

def ShadowFile.checkNode (f : ShadowFile) (r : ShadowRow) : Bool :=
  allCols (fun c => Nat.ble (r.cols c).len (f.ceiling c)) &&
  f.checkPayload r r.payload

def ShadowFile.checkRow (f : ShadowFile) (i : Nat) : Bool :=
  (f.rows.lookup i).any f.checkNode

def ShadowFile.checkBlock (f : ShadowFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def ShadowFile.check (f : ShadowFile) : Bool :=
  f.checkHeader && f.checkBlock 0 f.n

def ShadowFile.BlocksOK (f : ShadowFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlock first count = true ∧ f.BlocksOK (first + count) rest

theorem ShadowFile.block_checked {f : ShadowFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first + count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo, hi⟩)

theorem ShadowFile.checkOfBlocks {f : ShadowFile} (hdr : f.checkHeader = true) (lengths : List Nat)
    (total : f.n ≤ lengths.sum) (parts : f.BlocksOK 0 lengths) :
    f.check = true := by
  have rows {first ns} (blocks : f.BlocksOK first ns) {i} (lo : first ≤ i) (hi : i < first + ns.sum) :
      f.checkRow i = true := by
    induction ns generalizing first with
    | nil => simp at hi; omega
    | cons m ms ih =>
      by_cases here : i < first + m
      · exact block_checked _ _ blocks.1 lo here
      · simp only [List.sum_cons] at hi
        exact ih blocks.2 (by omega) (by omega)
  simp only [ShadowFile.check, hdr, Bool.true_and, ShadowFile.checkBlock, List.all_eq_true]
  intro i mem
  have limits := List.mem_range'_1.mp mem
  exact rows parts (by omega) (by omega)

def ShadowFile.member (f : ShadowFile) (w : Bool) (s : Stacks) : Prop :=
  ∃ i r, f.rows.lookup i = some r ∧ r.white = w ∧ packedColsList r.cols = s

def ShadowFile.extPred (f : ShadowFile) (w : Bool) (s : Stacks) : Prop :=
  ∃ cols idx, packedColsList cols = s ∧ f.checkExt w cols idx = true

private theorem ShadowFile.edge_sound {f : ShadowFile} {dst : Nat} {w : Bool} {cols : Col → PackedCol}
    (h : f.checkEdge dst w cols = true) : f.member w (packedColsList cols) := by
  obtain ⟨r, hLook, hBoth⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨hW, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
  exact ⟨dst, r, hLook, beq_iff_eq.mp hW, sameColsP_iff.mp hSame⟩

private theorem ShadowFile.extPred_sound {f : ShadowFile} (hHdr : f.checkHeader = true)
    (hExt : ExtShadowSound f.extDeps) (j : Nat) (hj : f.exact = true → j = 0)
    {w : Bool} {s : Stacks} {t : Rank}
    (hP : f.extPred w s) (fit : Fits (f.h0 + 2 * j) f.ceiling s t)
    (hNoW : ¬ Four (prefixPos (f.h0 + 2 * j) t (shadowPaint s)) true) :
    BWin w (prefixPos (f.h0 + 2 * j) t (shadowPaint s)) := by
  obtain ⟨cols, idx, rfl, hChk⟩ := hP
  unfold ShadowFile.checkExt at hChk
  cases hGet : f.extDeps[idx]? with
  | none => simp [hGet] at hChk
  | some e =>
    simp only [hGet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      Nat.ble_eq] at hChk
    obtain ⟨⟨⟨⟨⟨⟨hEW, hSame⟩, hEOdd⟩, hELe⟩, hEEx⟩, hESmall⟩, hEGrow⟩ := hChk
    have hMem : e ∈ f.extDeps := List.mem_of_getElem? hGet
    have hColEq : packedColsList cols = packedColsList e.cols := sameColsP_iff.mp hSame
    have hOddF : f.h0 % 2 = 1 := by
      unfold ShadowFile.checkHeader at hHdr
      simp only [Bool.and_eq_true, beq_iff_eq] at hHdr; exact hHdr.1.1
    let dj := (f.h0 - e.h0) / 2 + j
    have hHEq : e.h0 + 2 * dj = f.h0 + 2 * j := by dsimp [dj]; omega
    have hDj : e.exact = true → dj = 0 := by
      intro he
      rcases hEEx with hF | ⟨hFEx, hEqH⟩
      · rw [he] at hF; cases hF
      · have hj0 := hj hFEx; dsimp [dj]; omega
    have hFitE : Fits (e.h0 + 2 * dj) e.ceiling (packedColsList e.cols) t := by
      rw [hHEq, ← hColEq]
      refine ⟨fun c => by simpa [packedColsList] using Nat.ble_eq.mp (allCols_iff.mp hESmall c),
              fit.base, fit.bound, fun c hlt => ?_⟩
      obtain ⟨hAtK, hPar⟩ := fit.extra c hlt
      refine ⟨?_, hPar⟩
      have hG := allCols_iff.mp hEGrow c
      have hLenK : (cols c).len = f.ceiling c := by simpa using hAtK
      have hIf : (cols c).len = f.ceiling c ∧ (f.exact = false ∨ decide (f.ceiling c < f.h0) = true) := by
        refine ⟨hLenK, ?_⟩
        cases hEx : f.exact
        · exact Or.inl rfl
        · right; rw [decide_eq_true_eq]
          have hj0 := hj hEx
          have hBnd := fit.bound c
          simp only [packedColsList_length] at hlt
          omega
      rw [ite_eq_left hIf] at hG
      have hEqE : (cols c).len = e.ceiling c := beq_iff_eq.mp hG
      simp only [packedColsList_length, hEqE]
    have hWin := hExt e hMem dj t hDj hFitE (by rw [hHEq, ← hColEq]; exact hNoW)
    rw [hHEq, ← hColEq, hEW] at hWin
    exact hWin

/-- Main Soundness Theorem for `ShadowFile`: every row of a checked `ShadowFile`
    proves `BWin r.white` for ALL valid paired-overflow realizations at odd height
    `f.h0 + 2 * j` (with `j = 0` when `f.exact = true`). -/
theorem ShadowFile.sound {f : ShadowFile}
    (ok : f.check = true) (hExt : ExtShadowSound f.extDeps)
    {i : Nat} {r : ShadowRow} (hLook : f.rows.lookup i = some r)
    (j : Nat) (hj : f.exact = true → j = 0) {t : Rank}
    (fit : Fits (f.h0 + 2 * j) f.ceiling (packedColsList r.cols) t)
    (hNoW : ¬ Four (prefixPos (f.h0 + 2 * j) t (shadowPaint (packedColsList r.cols))) true) :
    BWin r.white (prefixPos (f.h0 + 2 * j) t (shadowPaint (packedColsList r.cols))) := by
  obtain ⟨hHdr, hBlk⟩ := Bool.and_eq_true_iff.mp ok
  have hHdr' := hHdr
  unfold ShadowFile.checkHeader at hHdr'
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, allCols_iff, Nat.ble_eq] at hHdr'
  obtain ⟨⟨hOdd0, hHorOdd⟩, hCaps⟩ := hHdr'
  have hOddK (c : Col) : f.ceiling c % 2 = 1 := (hCaps c).1.1
  have hCapLe0 (c : Col) : f.ceiling c ≤ f.h0 := (hCaps c).1.2
  have hCapLeH (c : Col) : f.ceiling c ≤ f.h0 + 2 * j := by have := hCapLe0 c; omega
  have hGuardSound (cols : Col → PackedCol)
      (hSmall : ∀ c, (cols c).len ≤ f.ceiling c)
      (hG : guardColsP f.guardBound f.ceiling ⟨f.h0, cols⟩ = true) (c : Col) :
      ¬ hasFourProp (fun col y => y < f.h0 + 2 * j ∧ hull f.ceiling (packedColsList cols) (some c) col y = true) := by
    cases hEx : f.exact
    · have hD : f.horizon % 2 = 1 := by
        rcases hHorOdd with h | h
        · rw [hEx] at h; cases h
        · exact h
      have hCapD (col : Col) : f.ceiling col ≤ f.horizon := by
        rcases (hCaps col).2 with h | h
        · rw [hEx] at h; cases h
        · exact h
      have hGB : f.guardBound = f.horizon + 1 := by simp [ShadowFile.guardBound, hEx]
      rw [hGB] at hG
      exact guardColsP_sound_inf (p := ⟨f.h0, cols⟩) hD (fun col => ⟨hSmall col, hCapD col⟩) hG c
    · have hj0 := hj hEx
      have hGB : f.guardBound = f.h0 := by simp [ShadowFile.guardBound, hEx]
      rw [hGB] at hG
      have hBnd := guardColsP_sound_bounded (p := ⟨f.h0, cols⟩)
        (fun col => ⟨hSmall col, hCapLe0 col⟩) hG c
      rw [oddRep_colsList_eq] at hBnd
      simpa [hj0] using hBnd
  have hRows : ∀ w s, f.member w s → RowOK f.member f.extPred (f.h0 + 2 * j) f.ceiling w s := by
    intro w s ⟨idx, n, hNLook, hNW, hNS⟩
    subst hNW; subst hNS
    have hLt := RowTree.lookup_lt hNLook
    have hRowOk := block_checked 0 f.n hBlk (Nat.zero_le idx) (by omega)
    simp only [ShadowFile.checkRow, hNLook, Option.any_some, ShadowFile.checkNode,
      Bool.and_eq_true, allCols_iff, Nat.ble_eq] at hRowOk
    obtain ⟨hSmall, hPay⟩ := hRowOk
    have hFit0 (c : Col) : (n.cols c).len ≤ f.h0 := Nat.le_trans (hSmall c) (hCapLe0 c)
    cases hP : n.payload with
    | terminal =>
      simp only [hP, ShadowFile.checkPayload] at hPay
      exact RowOK.terminal ((vblackP_iff n.cols).mp hPay)
    | ext eidx =>
      simp only [hP, ShadowFile.checkPayload] at hPay
      exact RowOK.ext ⟨n.cols, eidx, rfl, hPay⟩
    | leaf specs =>
      simp only [hP, ShadowFile.checkPayload, Bool.and_eq_true] at hPay
      rw [hPay.1]
      rcases leafChainP_sound specs hOdd0 hFit0 hPay.2 j hj with hVB | ⟨spec, hChk, hReg⟩
      · exact RowOK.terminal hVB
      · exact RowOK.leaf spec hChk hReg
    | black c dst =>
      simp only [hP, ShadowFile.checkPayload, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hPay
      rw [hPay.1.1]
      refine RowOK.black c (by simpa [packedColsList] using hPay.1.2) ?_
      rw [← dropColsP_list]
      exact f.edge_sound hPay.2
    | white edges =>
      simp only [hP, ShadowFile.checkPayload, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq, allCols_iff] at hPay
      obtain ⟨⟨⟨hWT, ⟨c0, _, hC0Lt⟩⟩, hG⟩, hEdges⟩ := hPay
      rw [hWT]
      refine RowOK.white ⟨c0, by simpa [packedColsList] using hC0Lt⟩
        (hGuardSound n.cols hSmall hG) fun c hc => ?_
      have hc' : (n.cols c).len < f.ceiling c := by simpa [packedColsList] using hc
      have hEc := hEdges c
      simp only [hc', ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hEc
      obtain ⟨⟨mc, dst⟩, _, hEq, hEd⟩ := hEc
      subst hEq
      rw [← dropColsP_list]
      exact f.edge_sound hEd
    | white2 replies =>
      simp only [hP, ShadowFile.checkPayload, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq, allCols_iff] at hPay
      obtain ⟨⟨⟨hWT, ⟨c0, _, hC0Lt⟩⟩, hG⟩, hReps⟩ := hPay
      rw [hWT]
      refine RowOK.white2 ⟨c0, by simpa [packedColsList] using hC0Lt⟩
        (hGuardSound n.cols hSmall hG) fun c hc => ?_
      have hc' : (n.cols c).len < f.ceiling c := by simpa [packedColsList] using hc
      have hRc := hReps c
      simp only [hc', ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hRc
      obtain ⟨rp, _, hWMove, hRp⟩ := hRc
      cases rp with
      | winNow w b =>
        simp only [ShadowReply2.wMove] at hWMove; subst hWMove
        simp only [ShadowFile.checkReply2, Bool.and_eq_true, decide_eq_true_eq] at hRp
        refine ⟨b, ?_, Or.inl ?_⟩
        · rw [← dropColsP_list]; simpa [packedColsList] using hRp.1
        · rw [← dropColsP_list, ← dropColsP_list]; exact (vblackP_iff _).mp hRp.2
      | leaf w b specs =>
        simp only [ShadowReply2.wMove] at hWMove; subst hWMove
        simp only [ShadowFile.checkReply2, Bool.and_eq_true, decide_eq_true_eq] at hRp
        have hSmall1 (col : Col) : (dropColsP n.cols w true col).len ≤ f.ceiling col := by
          by_cases hcw : col = w
          · subst hcw; simp only [dropColsP, dropPackedCol, beq_self_eq_true, ↓reduceIte]; omega
          · simp only [dropColsP, beq_eq_false_iff_ne.mpr hcw, Bool.false_eq_true, ↓reduceIte]; exact hSmall col
        have hFit2 (col : Col) : (dropColsP (dropColsP n.cols w true) b false col).len ≤ f.h0 := by
          have hS2 : (dropColsP (dropColsP n.cols w true) b false col).len ≤ f.ceiling col := by
            by_cases hcb : col = b
            · subst hcb
              have hLtB : (dropColsP n.cols w true col).len < f.ceiling col := hRp.1
              simp only [dropColsP, dropPackedCol, beq_self_eq_true, ↓reduceIte] at hLtB ⊢
              omega
            · simp only [dropColsP, beq_eq_false_iff_ne.mpr hcb, Bool.false_eq_true, ↓reduceIte]; exact hSmall1 col
          exact Nat.le_trans hS2 (hCapLe0 col)
        refine ⟨b, ?_, ?_⟩
        · rw [← dropColsP_list]; simpa [packedColsList] using hRp.1
        · rw [← dropColsP_list, ← dropColsP_list]
          rcases leafChainP_sound specs hOdd0 hFit2 hRp.2 j hj with hVB | ⟨spec, hChk, hReg⟩
          · exact Or.inl hVB
          · exact Or.inr (Or.inr (Or.inl ⟨spec, hChk, hReg⟩))
      | step w b dst =>
        simp only [ShadowReply2.wMove] at hWMove; subst hWMove
        simp only [ShadowFile.checkReply2, Bool.and_eq_true, decide_eq_true_eq] at hRp
        refine ⟨b, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
        · rw [← dropColsP_list]; simpa [packedColsList] using hRp.1
        · rw [← dropColsP_list, ← dropColsP_list]; exact f.edge_sound hRp.2
      | ext w b eidx =>
        simp only [ShadowReply2.wMove] at hWMove; subst hWMove
        simp only [ShadowFile.checkReply2, Bool.and_eq_true, decide_eq_true_eq] at hRp
        refine ⟨b, ?_, Or.inr (Or.inl ?_)⟩
        · rw [← dropColsP_list]; simpa [packedColsList] using hRp.1
        · rw [← dropColsP_list, ← dropColsP_list]; exact ⟨_, eidx, rfl, hRp.2⟩
  exact table_sound (R := f.member) (Ext := f.extPred) (by omega) hOddK hCapLeH
    (fun _ _ _ hP hFit hNW => f.extPred_sound hHdr hExt j hj hP hFit hNW)
    hRows ⟨i, r, hLook, rfl, rfl⟩ fit hNoW

/-- Direct corollary of `ShadowFile.sound` for zero overflow (`airExtendPos`). -/
theorem ShadowFile.sound_air {f : ShadowFile}
    (ok : f.check = true) (hExt : ExtShadowSound f.extDeps)
    {i : Nat} {r : ShadowRow} (hLook : f.rows.lookup i = some r)
    (j : Nat) (hj : f.exact = true → j = 0)
    (hNoW : ¬ Four (airExtendPos (OddRep.mk f.h0 r.cols).pos j) true) :
    BWin r.white (airExtendPos (OddRep.mk f.h0 r.cols).pos j) := by
  obtain ⟨hHdr, hBlk⟩ := Bool.and_eq_true_iff.mp ok
  have hCaps : ∀ c, f.ceiling c ≤ f.h0 := by
    unfold ShadowFile.checkHeader at hHdr
    simp only [Bool.and_eq_true, allCols_iff, Nat.ble_eq] at hHdr
    exact fun c => (hHdr.2 c).1.2
  have hLt := RowTree.lookup_lt hLook
  have hRowOk := block_checked 0 f.n hBlk (Nat.zero_le i) (by omega)
  simp only [ShadowFile.checkRow, hLook, Option.any_some, ShadowFile.checkNode,
    Bool.and_eq_true, allCols_iff, Nat.ble_eq] at hRowOk
  obtain ⟨hFit, hEq⟩ := airExtend_eq_shadowPrefix (p := ⟨f.h0, r.cols⟩) hRowOk.1 hCaps j
  rw [hEq] at hNoW ⊢
  exact f.sound ok hExt hLook j hj hFit hNoW

-- ============================================================================
-- 3. Compact Non-Inlining Constructors for Small `.olean` Footprint
-- ============================================================================

namespace CompactShadow

def c0 : Col := 0
def c1 : Col := 1
def c2 : Col := 2
def c3 : Col := 3
def c4 : Col := 4
def c5 : Col := 5

def sp10 (cs : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := false }
def sp11 (cs a1 b1 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := false }
def sp12 (cs a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def spt0 (cs : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := true }
def spt1 (cs a1 b1 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := true }
def spt2 (cs a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := true }

def sp2a0 (cs d : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def sp2a1 (cs d a1 b1 : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def sp2a2 (cs d a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def sp2b0 (cs d : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def sp2b1 (cs d a1 b1 : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def sp2b2 (cs d a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def wn (w b : Col) : ShadowReply2 := .winNow w b
def st (w b : Col) (dst : Nat) : ShadowReply2 := .step w b dst
def ex (w b : Col) (idx : Nat) : ShadowReply2 := .ext w b idx
def lf1 (w b : Col) (s0 : OddCertSpec) : ShadowReply2 := .leaf w b [s0]
def lf2 (w b : Col) (s0 s1 : OddCertSpec) : ShadowReply2 := .leaf w b [s0, s1]
def lf2s (w b : Col) (s0 : OddCertSpec) : ShadowReply2 := .leaf w b [s0, s0]
def lfL (w b : Col) (ss : List OddCertSpec) : ShadowReply2 := .leaf w b ss

def r1 (x0 : ShadowReply2) : List ShadowReply2 := [x0]
def r2 (x0 x1 : ShadowReply2) : List ShadowReply2 := [x0, x1]
def r3 (x0 x1 x2 : ShadowReply2) : List ShadowReply2 := [x0, x1, x2]
def r4 (x0 x1 x2 x3 : ShadowReply2) : List ShadowReply2 := [x0, x1, x2, x3]
def r5 (x0 x1 x2 x3 x4 : ShadowReply2) : List ShadowReply2 := [x0, x1, x2, x3, x4]
def r6 (x0 x1 x2 x3 x4 x5 : ShadowReply2) : List ShadowReply2 := [x0, x1, x2, x3, x4, x5]

def mkW2 (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (rs : List ShadowReply2) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, true, .white2 rs⟩

def mkB (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (c : Col) (dst : Nat) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, false, .black c dst⟩

def mkL1 (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (s0 : OddCertSpec) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, true, .leaf [s0]⟩

def mkL2 (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (s0 s1 : OddCertSpec) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, true, .leaf [s0, s1]⟩

def mkL2s (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (s0 : OddCertSpec) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, true, .leaf [s0, s0]⟩

def mkLL (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (ss : List OddCertSpec) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, true, .leaf ss⟩

def mkT (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (wt : Bool) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, wt, .terminal⟩

def mkX (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (wt : Bool) (idx : Nat) : ShadowRow :=
  ⟨six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩, wt, .ext idx⟩

theorem checkBlock_append {f : ShadowFile} {first m1 m2 : Nat}
    (h1 : f.checkBlock first m1 = true) (h2 : f.checkBlock (first + m1) m2 = true) :
    f.checkBlock first (m1 + m2) = true := by
  unfold ShadowFile.checkBlock at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  have hlim := List.mem_range'_1.mp hi
  by_cases hlt : i < first + m1
  · exact h1 i (List.mem_range'_1.mpr ⟨hlim.1, hlt⟩)
  · exact h2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- Zero-unfolding block combiner (safe for arbitrarily large block counts!). -/
theorem checkBlock_join {f : ShadowFile} {first m1 m2 first2 m : Nat}
    (hfirst : first + m1 = first2) (hm : m1 + m2 = m)
    (h1 : f.checkBlock first m1 = true) (h2 : f.checkBlock first2 m2 = true) :
    f.checkBlock first m = true := by
  subst hfirst; subst hm; exact checkBlock_append h1 h2

end CompactShadow

-- ============================================================================
-- 4. `decide +kernel` Pilot Testing Infinite, Exact-Finite, and `ext` Shadows
-- ============================================================================

namespace ShadowPilot
open CompactShadow

-- Base leaf on 6x7 (`colsKind1` from AxiomAudit: all cols ≤ 2, so `len + 4 ≤ 7` → air-extends to all odd ≥ 7!)
private def leafCols : Col → PackedCol :=
  six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩

private def preCols : Col → PackedCol :=
  six ⟨2, 2⟩ ⟨2, 2⟩ ⟨1, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩

private def pilotInfFile : ShadowFile where
  h0 := 7
  exact := false
  ceiling := fun _ => 5
  horizon := 5
  extDeps := []
  n := 2
  rows := .fork
    (.single (mkB 2 2 2 2 1 1 0 0 1 0 0 0 c2 1))
    (.single (mkL1 2 2 2 2 2 3 0 0 1 0 0 0 (sp12 c3 c0 c1 c2 c5)))

theorem pilot_inf_checked : pilotInfFile.check = true := by decide +kernel

theorem pilot_inf_all_odd (j : Nat) :
    BWin false (airExtendPos (OddRep.mk 7 preCols).pos j) := by
  have hNoW : ¬ Four (airExtendPos (OddRep.mk 7 preCols).pos j) true := by
    intro h4
    have h4_7 := (four_airExtendPos (OddRep.mk 7 preCols).pos (OddRep.mk 7 preCols).pos_stacks
      (fun c => by change (preCols c).len ≤ 7; revert c; decide) j true).mp h4
    have hF : oddRepFour ⟨7, preCols⟩ true = false := by decide
    have := (oddRepFour_spec ⟨7, preCols⟩ true).mpr h4_7
    rw [this] at hF; cases hF
  exact pilotInfFile.sound_air pilot_inf_checked extShadowSound_nil (i := 0) rfl j (by simp [pilotInfFile]) hNoW

-- External dependency test: import `pilotInfFile` row 1 into a height-9 shadow!
private def pilotExtDep : ExtShadowEntry where
  h0 := 7
  exact := false
  ceiling := fun _ => 5
  white := true
  cols := leafCols

private theorem pilotExtDep_sound : ExtShadowSound [pilotExtDep] := by
  intro e he j t _ hFit hNoW
  simp only [List.mem_singleton] at he; subst he
  exact pilotInfFile.sound pilot_inf_checked extShadowSound_nil (i := 1) rfl j (by simp [pilotInfFile]) hFit hNoW

private def pilotParentFile : ShadowFile where
  h0 := 9
  exact := false
  ceiling := fun _ => 5
  horizon := 5
  extDeps := [pilotExtDep]
  n := 2
  rows := .fork
    (.single (mkB 2 2 2 2 1 1 0 0 1 0 0 0 c2 1))
    (.single (mkX 2 2 2 2 2 3 0 0 1 0 0 0 true 0))

theorem pilot_ext_checked : pilotParentFile.check = true := by decide +kernel

theorem pilot_ext_all_odd (j : Nat) :
    BWin false (airExtendPos (OddRep.mk 9 preCols).pos j) := by
  have hNoW : ¬ Four (airExtendPos (OddRep.mk 9 preCols).pos j) true := by
    intro h4
    have h4_9 := (four_airExtendPos (OddRep.mk 9 preCols).pos (OddRep.mk 9 preCols).pos_stacks
      (fun c => by change (preCols c).len ≤ 9; revert c; decide) j true).mp h4
    have hF : oddRepFour ⟨9, preCols⟩ true = false := by decide
    have := (oddRepFour_spec ⟨9, preCols⟩ true).mpr h4_9
    rw [this] at hF; cases hF
  exact pilotParentFile.sound_air pilot_ext_checked pilotExtDep_sound (i := 0) rfl j
    (by simp [pilotParentFile]) hNoW

-- Exact finite shadow test (`exact := true`, height 7)
private def pilotFinFile : ShadowFile where
  h0 := 7
  exact := true
  ceiling := fun _ => 7
  horizon := 7
  extDeps := []
  n := 1
  rows := .single (mkL1 2 2 2 2 2 3 0 0 1 0 0 0 (sp12 c3 c0 c1 c2 c5))

theorem pilot_fin_checked : pilotFinFile.check = true := by decide +kernel

theorem pilot_fin_bwin : BWin true (OddRep.mk 7 leafCols).pos := by
  have hNoW : ¬ Four (OddRep.mk 7 leafCols).pos true := by
    have hF : oddRepFour ⟨7, leafCols⟩ true = false := by decide
    intro h4; have := (oddRepFour_spec ⟨7, leafCols⟩ true).mpr h4; rw [this] at hF; cases hF
  exact pilotFinFile.sound_air pilot_fin_checked extShadowSound_nil (i := 0) rfl 0 (fun _ => rfl) hNoW

end ShadowPilot

end C4W6OddWin.Shadow

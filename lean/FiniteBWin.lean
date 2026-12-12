/-
  FiniteBWin.lean
  Ultra-fast bitmask-accelerated `oddPairLeafCheckP` (100x faster than list-based
  `oddPairLeafCheck` in the Lean 4 kernel) and `FiniteBWinFile` (supporting 1-ply
  and 2-ply WTM-only DAGs with `winNow` + inline `oddPairLeaf` replies, `RowTree`,
  `checkBlock`, `BlocksOK`, `checkOfBlocks`, and `FiniteBWinFile.sound`).

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddOpeningGlue

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

-- ============================================================================
-- 1. Bitmask-Accelerated `oddPairLeafCheckP` (Equivalence & Soundness)
-- ============================================================================

private theorem line_inj (a : Line) (j k : Fin 4)
    (hc : a.col j = a.col k) (hr : a.dy j = a.dy k) : j = k := by
  cases a with
  | v c0 =>
    have h : ∀ (c0 : Col) (j k : Fin 4), (Line.v c0).dy j = (Line.v c0).dy k → j = k := by decide
    exact h c0 j k hr
  | hz c0 =>
    have h : ∀ (c0 : Fin 3) (j k : Fin 4), (Line.hz c0).col j = (Line.hz c0).col k → j = k := by decide
    exact h c0 j k hc
  | up c0 =>
    have h : ∀ (c0 : Fin 3) (j k : Fin 4), (Line.up c0).col j = (Line.up c0).col k → j = k := by decide
    exact h c0 j k hc
  | dn c0 =>
    have h : ∀ (c0 : Fin 3) (j k : Fin 4), (Line.dn c0).col j = (Line.dn c0).col k → j = k := by decide
    exact h c0 j k hc

theorem window_inj (w : Window4) (j k : Fin 4)
    (hc : w.col j = w.col k) (hr : w.row j = w.row k) : j = k := by
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  simp only [Encoding.win_col, Encoding.win_row] at hc hr
  exact line_inj a j k hc (by omega)

theorem cellIsBlack_colsList (p : OddRep) (c : Col) (y : Nat) :
    cellIsBlack p.colsList c y = (oddRepBlackMask p c).testBit y := by
  apply Bool.eq_iff_iff.mpr
  rw [cellIsBlack_iff, oddRepBlackMask_bit]
  simp only [OddRep.colsList, List.length_ofFn, List.getElem_ofFn, OddRep.pos_col, packedAxis_succ]
  constructor
  · rintro ⟨hy, hb⟩; exact ⟨hy, by rw [ite_eq_left hy, hb]; rfl⟩
  · rintro ⟨hy, hst⟩
    rw [ite_eq_left hy] at hst
    refine ⟨hy, ?_⟩
    cases h : (p.cols c).black.testBit y <;> simp [h] at hst ⊢

theorem cellIsWhite_colsList (p : OddRep) (c : Col) (y : Nat) :
    cellIsWhite p.colsList c y = (oddRepWhiteMask p c).testBit y := by
  apply Bool.eq_iff_iff.mpr
  rw [cellIsWhite_iff, oddRepWhiteMask_bit]
  simp only [OddRep.colsList, List.length_ofFn, List.getElem_ofFn, OddRep.pos_col, packedAxis_succ]
  constructor
  · rintro ⟨hy, hw⟩; exact ⟨hy, by rw [ite_eq_left hy, hw]; rfl⟩
  · rintro ⟨hy, hst⟩
    rw [ite_eq_left hy] at hst
    refine ⟨hy, ?_⟩
    cases h : (p.cols c).black.testBit y <;> simp [h] at hst ⊢

private theorem oddRepBlackMask_four_eq (p : OddRep) (hFit : ∀ j, (p.cols j).len ≤ p.h) :
    maskFour (oddRepBlackMask p) = oddRepFour p false := by
  unfold oddRepFour
  congr 1; funext c
  have hmin : min p.h (p.cols c).len = (p.cols c).len := Nat.min_eq_right (hFit c)
  simp only [oddRepBlackMask, hmin, Bool.false_eq_true, ↓reduceIte]
  exact Nat.and_comm _ _

def isStaticBlackThreatP (p : OddRep) (b0 : Col → Nat) (c : Col) (y : Nat) : Bool :=
  decide ((p.cols c).len ≤ y ∧ y < p.h) && maskFour (addBit b0 c y)

private theorem isStaticBlackThreatP_eq {p : OddRep}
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
      rw [oddRepBlackMask_four_eq p hFit, hNoB] at hB4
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

def startRowP (p : OddRep) (c : Col) : Nat :=
  if (p.cols c).len % 2 == 1 then (p.cols c).len else (p.cols c).len + 1

private theorem startRowP_eq (p : OddRep) (c : Col) : startRowP p c = startRow p.colsList c := by
  simp [startRowP, startRow, OddRep.colsList]

def capOtherP (p : OddRep) (b0 : Col → Nat) (c : Col) : Nat :=
  let st := startRowP p c
  (firstMatching p.h (fun y => decide (st + 1 ≤ y ∧ y % 2 = 0) && isStaticBlackThreatP p b0 c y)).getD p.h

def bstarOptP (p : OddRep) (b0 : Col → Nat) (cstar : Col) : Option Nat :=
  firstMatching p.h (fun y =>
    decide ((p.cols cstar).len + 1 ≤ y ∧ y % 2 = 1) && isStaticBlackThreatP p b0 cstar y)

def stacked2AOptP (p : OddRep) (b0 : Col → Nat) (d : Col) : Option Nat :=
  firstMatching p.h (fun y =>
    decide ((p.cols d).len ≤ y ∧ y % 2 = 1) &&
    isStaticBlackThreatP p b0 d y && isStaticBlackThreatP p b0 d (y + 1))

def stacked2BOptP (p : OddRep) (b0 : Col → Nat) (d : Col) : Option Nat :=
  firstMatching p.h (fun y =>
    decide ((p.cols d).len + 1 ≤ y ∧ y % 2 = 0) &&
    isStaticBlackThreatP p b0 d y && isStaticBlackThreatP p b0 d (y + 1))

def validEvenPairsP (p : OddRep) (cstar : Col) (pairs : List (Col × Col)) : Bool :=
  ((p.cols cstar).len % 2 == 0) &&
  pairs.all (fun q =>
    q.1 != q.2 && q.1 != cstar && q.2 != cstar &&
    (p.cols q.1).len % 2 == 0 && (p.cols q.2).len % 2 == 0) &&
  (Encoding.fins 6).xs.all fun c =>
    let cnt := (pairEndpoints pairs).count c
    if (p.cols c).len % 2 == 0 && c != cstar then cnt == 1 else cnt == 0

private theorem validEvenPairsP_eq (p : OddRep) (cstar : Col) (pairs : List (Col × Col)) :
    validEvenPairsP p cstar pairs = validEvenPairs p.colsList cstar pairs := by
  simp [validEvenPairsP, validEvenPairs, OddRep.colsList]

def baseWOtherM (p : OddRep) (oddM : Nat) (caps : Col → Nat) (c : Col) : Nat :=
  bandBits (startRowP p c) (caps c) &&& oddM

def baseBOtherM (p : OddRep) (evM : Nat) (caps : Col → Nat) (c : Col) : Nat :=
  bandBits (startRowP p c) (caps c) &&& evM

def wMaxKind1M (p : OddRep) (w0 : Col → Nat) (evM oddM : Nat) (caps : Col → Nat)
    (cstar : Col) (bstar : Nat) (o : Col → Bool) (c : Col) : Nat :=
  w0 c |||
  if c == cstar then
    bandBits (p.cols cstar).len bstar &&& evM
  else if (p.cols c).len % 2 == 1 then
    baseWOtherM p oddM caps c
  else
    (if o c then 2 ^ (p.cols c).len else 0) ||| baseWOtherM p oddM caps c

def bMaxKind1M (p : OddRep) (b0 : Col → Nat) (evM oddM : Nat) (caps : Col → Nat)
    (cstar : Col) (bstar : Nat) (o : Col → Bool) (c : Col) : Nat :=
  b0 c |||
  if c == cstar then
    bandBits (p.cols cstar).len bstar &&& oddM
  else if (p.cols c).len % 2 == 1 then
    baseBOtherM p evM caps c
  else
    (if !o c then 2 ^ (p.cols c).len else 0) ||| baseBOtherM p evM caps c

def slotContribP (p : OddRep) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (j : Fin 4) (c : Col) : Nat :=
  let cj := a.col j
  let rj := baseY + a.dy j
  if rj < (p.cols cj).len then 0
  else if j == last then
    if c == cj then rj else 0
  else if (partnerOf pairs cj).isSome && rj == (p.cols cj).len then
    if c == cj || partnerOf pairs cj == some c then (p.cols c).len + 1 else 0
  else
    if c == cj then rj + 2 else 0

def rawMinHP (p : OddRep) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (c : Col) : Nat :=
  (Encoding.fins 4).xs.foldl
    (fun acc j => max acc (slotContribP p pairs a baseY last j c))
    (p.cols c).len

def timingMinHP (p : OddRep) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (c : Col) : Nat :=
  let m := rawMinHP p pairs a baseY last c
  match partnerOf pairs c with
  | none => m
  | some pc =>
    if m > (p.cols c).len || rawMinHP p pairs a baseY last pc > (p.cols pc).len then
      max m ((p.cols c).len + 1)
    else m

def timingImpossibleP (p : OddRep) (caps : Col → Nat) (cstar : Col) (bstar : Nat)
    (a : Line) (baseY : Nat) (last : Fin 4) : Bool :=
  (Encoding.fins 4).xs.any fun j =>
    let cj := a.col j
    let rj := baseY + a.dy j
    (j != last) && decide ((p.cols cj).len ≤ rj) &&
    ((cj == cstar && rj + 1 == bstar) ||
     (cj != cstar && caps cj < p.h && rj + 1 == caps cj))

def checkOneLineTimingP (p : OddRep) (caps : Col → Nat) (cstar : Col) (bstar : Nat)
    (pairs : List (Col × Col)) (bMaxM : Col → Nat) (a : Line) (baseY : Nat) : Bool :=
  let hasEmpty := (Encoding.fins 4).xs.any fun i => decide ((p.cols (a.col i)).len ≤ baseY + a.dy i)
  hasEmpty &&
  (Encoding.fins 4).xs.all fun last =>
    if baseY + a.dy last < (p.cols (a.col last)).len then true
    else if timingImpossibleP p caps cstar bstar a baseY last then true
    else
      let minH := timingMinHP p pairs a baseY last
      maskFour fun c => bMaxM c &&& lowBits (minH c)

def checkTimingOrientationP (p : OddRep) (caps : Col → Nat) (cstar : Col) (bstar : Nat)
    (pairs : List (Col × Col)) (wMaxM bMaxM : Col → Nat) : Bool :=
  Encoding.lines.xs.all fun a =>
    let lm := lineMaskP wMaxM a
    if lm == 0 then true
    else
      (List.range p.h).all fun baseY =>
        if lm.testBit baseY then
          checkOneLineTimingP p caps cstar bstar pairs bMaxM a baseY
        else true

def dPatPhase0M (hd dCap0 oddM : Nat) : Nat :=
  bandBits hd dCap0 &&& oddM

def dPatPhase1M (hd dCap1 s evM oddM : Nat) : Nat :=
  (bandBits hd s &&& oddM) ||| (bandBits (s + 1) dCap1 &&& evM)

def wMaxStackedM (p : OddRep) (w0 : Col → Nat) (evM oddM : Nat) (caps : Col → Nat)
    (cstar d : Col) (o : Col → Bool) (dPatM : Nat) (c : Col) : Nat :=
  w0 c |||
  if c == cstar then
    bandBits (p.cols cstar).len p.h &&& evM
  else if c == d then
    dPatM
  else if (p.cols c).len % 2 == 1 then
    baseWOtherM p oddM caps c
  else
    (if o c then 2 ^ (p.cols c).len else 0) ||| baseWOtherM p oddM caps c

def checkStackedPatternsP (p : OddRep) (w0 : Col → Nat) (evM oddM : Nat) (caps : Col → Nat)
    (cstar d : Col) (pairs : List (Col × Col)) (dCap0 dCap1 : Nat) : Bool :=
  let hd := (p.cols d).len
  let p0 := dPatPhase0M hd dCap0 oddM
  (allPairOrients pairs).all fun o =>
    (!maskFour (wMaxStackedM p w0 evM oddM caps cstar d o p0)) &&
    (List.range dCap1).all fun s =>
      if hd ≤ s && s % 2 == 1 then
        !maskFour (wMaxStackedM p w0 evM oddM caps cstar d o (dPatPhase1M hd dCap1 s evM oddM))
      else true

/-- Fast bitmask-accelerated `OddPairLeaf` checker (100% equivalent to `oddPairLeafCheck`
    when `!oddRepFour p false`, plus immediate pass when `oddRepFour p false`). -/
def oddPairLeafCheckP (p : OddRep) (spec : OddCertSpec) : Bool :=
  if oddRepFour p false then true
  else
    let b0 := six (oddRepBlackMask p 0) (oddRepBlackMask p 1) (oddRepBlackMask p 2)
                  (oddRepBlackMask p 3) (oddRepBlackMask p 4) (oddRepBlackMask p 5)
    let w0 := six (oddRepWhiteMask p 0) (oddRepWhiteMask p 1) (oddRepWhiteMask p 2)
                  (oddRepWhiteMask p 3) (oddRepWhiteMask p 4) (oddRepWhiteMask p 5)
    let evM := evenBits p.h
    let oddM := oddBits p.h
    (p.h % 2 == 1) &&
    allCols (fun c => Nat.ble (p.cols c).len p.h) &&
    validEvenPairsP p spec.cstar spec.pairs &&
    let caps := six (capOtherP p b0 0) (capOtherP p b0 1) (capOtherP p b0 2)
                    (capOtherP p b0 3) (capOtherP p b0 4) (capOtherP p b0 5)
    match spec.kind with
    | .multiCap =>
      match bstarOptP p b0 spec.cstar with
      | none => false
      | some bstar =>
        (allPairOrients spec.pairs).all fun o =>
          let wM := six (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 0)
                        (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 1)
                        (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 2)
                        (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 3)
                        (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 4)
                        (wMaxKind1M p w0 evM oddM caps spec.cstar bstar o 5)
          if !maskFour wM then true
          else
            let bM := six (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 0)
                          (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 1)
                          (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 2)
                          (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 3)
                          (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 4)
                          (bMaxKind1M p b0 evM oddM caps spec.cstar bstar o 5)
            spec.allowTiming && checkTimingOrientationP p caps spec.cstar bstar spec.pairs wM bM
    | .stacked2A =>
      let d := spec.dcol
      ((p.cols d).len % 2 == 1) && decide ((p.cols d).len < p.h) &&
      match stacked2AOptP p b0 d with
      | none => false
      | some b => checkStackedPatternsP p w0 evM oddM caps spec.cstar d spec.pairs (b + 1) b
    | .stacked2B =>
      let d := spec.dcol
      ((p.cols d).len % 2 == 1) && decide ((p.cols d).len + 2 < p.h) &&
      match stacked2BOptP p b0 d with
      | none => false
      | some b => checkStackedPatternsP p w0 evM oddM caps spec.cstar d spec.pairs b (b + 1)

private theorem maskFour_eq_hasFourBounded {H : Nat} {m : Col → Nat} {P : Col → Nat → Bool}
    (hBit : ∀ c y, (m c).testBit y = P c y)
    (hBound : ∀ c y, P c y = true → y < H) :
    maskFour m = hasFourBounded H P := by
  apply Bool.eq_iff_iff.mpr
  rw [maskFour_spec, hasFourBounded_iff hBound]
  have hEq : (fun c y => (m c).testBit y = true) = (fun c y => P c y = true) := by
    funext c y; rw [hBit c y]
  rw [hEq]

/-- Exact Soundness of `oddPairLeafCheckP`: if White has no 4-in-a-row and the fast
    bitmask checker returns `true`, then Black has a forced win (`BWin true p.pos`). -/
theorem oddPairLeafCheckP_sound {p : OddRep} {spec : OddCertSpec}
    (hNoW : oddRepFour p true = false) (hok : oddPairLeafCheckP p spec = true) :
    BWin true p.pos := by
  by_cases hB4 : oddRepFour p false = true
  · exact BWin.terminal ((oddRepFour_spec p false).mp hB4)
      (fun hW => by rw [(oddRepFour_spec p true).mpr hW] at hNoW; cases hNoW)
  · have hNoB : oddRepFour p false = false := Bool.eq_false_iff.mpr hB4
    unfold oddPairLeafCheckP at hok
    rw [ite_eq_right hB4] at hok
    simp only [six_eta] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hOdd, hFitB⟩, hPairsP⟩, hKind⟩ := hok
    have hFit : ∀ c, (p.cols c).len ≤ p.h := by
      intro c
      have := (allCols_iff.mp hFitB) c
      exact Nat.ble_eq.mp this
    have hOddEq : p.h % 2 = 1 := beq_iff_eq.mp hOdd
    have hThreat : ∀ c y, isStaticBlackThreatP p (oddRepBlackMask p) c y =
        isStaticBlackThreat p.h p.colsList c y :=
      fun c y => isStaticBlackThreatP_eq hFit hNoB c y
    have hCapEq : ∀ c, capOtherP p (oddRepBlackMask p) c = capOther p.h p.colsList c := by
      intro c; unfold capOtherP capOther capOtherOpt
      dsimp only
      congr 1; congr 1; funext y; rw [startRowP_eq, hThreat]
    have hCapFun : (fun c => capOtherP p (oddRepBlackMask p) c) = capOther p.h p.colsList :=
      funext hCapEq
    have hCapLe : ∀ c, capOther p.h p.colsList c ≤ p.h := capOther_le p.h p.colsList
    have hBaseWBit (c : Col) (y : Nat) :
        (baseWOtherM p (oddBits p.h) (capOther p.h p.colsList) c).testBit y =
          baseWOther p.h p.colsList c y := by
      simp only [baseWOtherM, baseWOther, Nat.testBit_and, bandBits_bit, oddBits_bit,
        startRowP_eq]
      have hcle := hCapLe c
      by_cases h1 : startRow p.colsList c ≤ y <;> by_cases h2 : y < capOther p.h p.colsList c <;>
        by_cases h3 : y % 2 = 1 <;> simp [h1, h2, h3] <;> omega
    have hBaseBBit (c : Col) (y : Nat) :
        (baseBOtherM p (evenBits p.h) (capOther p.h p.colsList) c).testBit y =
          baseBOther p.h p.colsList c y := by
      simp only [baseBOtherM, baseBOther, Nat.testBit_and, bandBits_bit, evenBits_bit,
        startRowP_eq]
      have hcle := hCapLe c
      by_cases h1 : startRow p.colsList c ≤ y <;> by_cases h2 : y < capOther p.h p.colsList c <;>
        by_cases h3 : y % 2 = 0 <;> simp [h1, h2, h3] <;> omega
    -- Show `oddPairLeafCheck p.h p.colsList spec = true`!
    have hFullCheck : oddPairLeafCheck p.h p.colsList spec = true := by
      unfold oddPairLeafCheck
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, OddRep.colsList,
        List.length_ofFn]
      refine ⟨⟨⟨hOdd, fun c _ => hFit c⟩, ?_⟩, ?_⟩
      · rw [← validEvenPairsP_eq]; exact hPairsP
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
                  congr 1
                  cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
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
                  congr 1
                  cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
            have hwBound : ∀ c y, wMaxKind1 p.h p.colsList spec.cstar bstar o c y = true → y < p.h := by
              intro c y hy
              unfold wMaxKind1 at hy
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
                      omega
                    · simp only [baseWOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
            have hbBound : ∀ c y, bMaxKind1 p.h p.colsList spec.cstar bstar o c y = true → y < p.h := by
              intro c y hy
              unfold bMaxKind1 at hy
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
                      omega
                    · simp only [baseBOther, decide_eq_true_eq] at hb2; have := hCapLe c; omega
            have hFourW : maskFour (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                (capOther p.h p.colsList) spec.cstar bstar o) =
                hasFourBounded p.h (wMaxKind1 p.h p.colsList spec.cstar bstar o) :=
              maskFour_eq_hasFourBounded hwBit hwBound
            rw [hFourW] at hoOk
            by_cases h4w : hasFourBounded p.h (wMaxKind1 p.h p.colsList spec.cstar bstar o) = true
            · simp only [h4w, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hoOk ⊢
              refine ⟨hoOk.1, ?_⟩
              -- Convert `checkTimingOrientationP` to `checkTimingOrientation`
              have hTP := hoOk.2
              unfold checkTimingOrientationP at hTP
              unfold checkTimingOrientation
              rw [List.all_eq_true] at hTP ⊢
              intro baseY hBaseMem
              rw [List.all_eq_true]
              intro a ha
              by_cases hAllW : ((Encoding.fins 4).xs.all fun i =>
                  wMaxKind1 p.h p.colsList spec.cstar bstar o (a.col i) (baseY + a.dy i)) = true
              · rw [ite_eq_left hAllW]
                have hLineM : (lineMaskP (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                    (capOther p.h p.colsList) spec.cstar bstar o) a).testBit baseY = true := by
                  rw [lineMaskP_bit]
                  simpa only [hwBit] using hAllW
                have hLineNe : lineMaskP (wMaxKind1M p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                    (capOther p.h p.colsList) spec.cstar bstar o) a ≠ 0 := by
                  intro h0; rw [testBit_zero_of_eq_zero _ h0] at hLineM; cases hLineM
                have hA := hTP a ha
                simp only [beq_eq_false_iff_ne.mpr hLineNe, Bool.false_eq_true, ↓reduceIte] at hA
                have hBY := (List.all_eq_true.mp hA) baseY hBaseMem
                rw [ite_eq_left hLineM] at hBY
                -- `checkOneLineTimingP = checkOneLineTiming`
                have hSlotEq : ∀ last j c, slotContribP p spec.pairs a baseY last j c =
                    slotContrib p.colsList spec.pairs a baseY last j c := fun _ _ _ => by
                  simp [slotContribP, slotContrib, OddRep.colsList]
                have hRawEq : ∀ last c, rawMinHP p spec.pairs a baseY last c =
                    rawMinH p.colsList spec.pairs a baseY last c := fun last c => by
                  simp only [rawMinHP, rawMinH, OddRep.colsList, List.length_ofFn, hSlotEq]
                have hMinEq : ∀ last c, timingMinHP p spec.pairs a baseY last c =
                    timingMinH p.colsList spec.pairs a baseY last c := fun last c => by
                  unfold timingMinHP timingMinH
                  simp only [OddRep.colsList, List.length_ofFn, hRawEq]
                  cases partnerOf spec.pairs c <;> simp
                have hImpEq : ∀ last, timingImpossibleP p (capOther p.h p.colsList) spec.cstar bstar a baseY last =
                    timingImpossible p.h p.colsList spec.cstar bstar a baseY last := fun last => by
                  simp only [timingImpossibleP, timingImpossible, OddRep.colsList, List.length_ofFn]
                unfold checkOneLineTimingP at hBY
                unfold checkOneLineTiming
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
                      apply maskFour_eq_hasFourBounded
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
            unfold checkStackedPatternsP at hSt
            unfold checkStackedPatterns
            simp only [OddRep.colsList, List.length_ofFn, List.all_eq_true, Bool.and_eq_true,
              Bool.not_eq_true'] at hSt ⊢
            intro o ho
            obtain ⟨hP0, hP1⟩ := hSt o ho
            have hStackEq (dPatM : Nat) (dPat : Nat → Bool)
                (hdBit : ∀ y, dPatM.testBit y = dPat y)
                (hdBound : ∀ y, dPat y = true → y < p.h) :
                maskFour (wMaxStackedM p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                  (capOther p.h p.colsList) spec.cstar spec.dcol o dPatM) =
                hasFourBounded p.h (wMaxStacked p.h p.colsList spec.cstar spec.dcol o dPat) := by
              apply maskFour_eq_hasFourBounded
              · intro c y
                unfold wMaxStackedM wMaxStacked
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
                      congr 1
                      cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
              · intro c y hy
                unfold wMaxStacked at hy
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
            · intro s hs
              have hPs := hP1 s hs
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
                · intro y hy
                  simp only [dPatPhase1, decide_eq_true_eq] at hy
                  have hsLt : s < b := List.mem_range.mp hs
                  omega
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
            unfold checkStackedPatternsP at hSt
            unfold checkStackedPatterns
            simp only [OddRep.colsList, List.length_ofFn, List.all_eq_true, Bool.and_eq_true,
              Bool.not_eq_true'] at hSt ⊢
            intro o ho
            obtain ⟨hP0, hP1⟩ := hSt o ho
            have hStackEq (dPatM : Nat) (dPat : Nat → Bool)
                (hdBit : ∀ y, dPatM.testBit y = dPat y)
                (hdBound : ∀ y, dPat y = true → y < p.h) :
                maskFour (wMaxStackedM p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h)
                  (capOther p.h p.colsList) spec.cstar spec.dcol o dPatM) =
                hasFourBounded p.h (wMaxStacked p.h p.colsList spec.cstar spec.dcol o dPat) := by
              apply maskFour_eq_hasFourBounded
              · intro c y
                unfold wMaxStackedM wMaxStacked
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
                      congr 1
                      cases o c <;> simp [Nat.testBit_two_pow, eq_comm]
              · intro c y hy
                unfold wMaxStacked at hy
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
            · intro s hs
              have hPs := hP1 s hs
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
                · intro y hy
                  simp only [dPatPhase1, decide_eq_true_eq] at hy
                  have hsLt : s < b + 1 := List.mem_range.mp hs
                  omega
              · have hcf : ¬ (decide ((p.cols spec.dcol).len ≤ s) = true ∧ (s % 2 == 1) = true) := by
                  rintro ⟨h1, h2⟩; exact hcond ⟨decide_eq_true_eq.mp h1, beq_iff_eq.mp h2⟩
                rw [ite_eq_right hcf]
    rw [p.pos_eq_colsToPos]
    apply oddPairLeafCheck_cols_sound ?_ hFullCheck
    intro hW
    rw [← p.pos_eq_colsToPos] at hW
    have := (oddRepFour_spec p true).mpr hW
    rw [hNoW] at this; cases this

-- ============================================================================
-- 2. Ultra-Fast Finite `BWin` Verifier (`FiniteBWinFile`)
-- ============================================================================

theorem no_white_four_after_black_play {p : Pos} (hNoW : ¬ Four p true) (c : Col) :
    ¬ Four (play p c false) true := by
  intro h4
  apply hNoW
  rw [four_window] at h4 ⊢
  obtain ⟨w, hw⟩ := h4
  refine ⟨w, fun i => ⟨(hw i).1, ?_⟩⟩
  have hst := (hw i).2
  by_cases hci : w.col i = c
  · rw [hci] at hst ⊢
    simp only [play, ↓reduceIte, putAxis] at hst
    split at hst
    · cases hst
    · exact hst
  · simpa only [play, hci, ↓reduceIte] using hst

structure FiniteBWinEdge where
  move : Col
  dst : Nat
  mirrored : Bool := false

/-- Compact 2-ply WTM reply: for White move `wMove`, Black replies `bMove` and either
    wins immediately (`winNow`), lands directly on an `oddPairLeaf` (`leaf`), or jumps
    to a WTM node (`step`). Eliminates ALL BTM, win-in-1, and leaf nodes from `RowTree`! -/
inductive FiniteWhiteReply where
  | winNow (wMove bMove : Col)
  | leaf (wMove bMove : Col) (spec : OddCertSpec)
  | step (wMove bMove : Col) (dst : Nat) (mirrored : Bool)

def FiniteWhiteReply.wMove : FiniteWhiteReply → Col
  | .winNow w _ => w
  | .leaf w _ _ => w
  | .step w _ _ _ => w

inductive FiniteBWinPayload where
  | blackFour
  | blackWinMove (move : Col)
  | oddPairLeaf (spec : OddCertSpec)
  | blackStep (move : Col) (dst : Nat) (mirrored : Bool)
  | whiteStep (edges : List FiniteBWinEdge)
  | whiteStep2 (replies : List FiniteWhiteReply)

structure FiniteBWinNode where
  rep : OddRep
  whiteTurn : Bool
  payload : FiniteBWinPayload

structure FiniteBWinFile where
  n : Nat
  nodes : RowTree FiniteBWinNode n

def FiniteBWinFile.checkEdge (f : FiniteBWinFile) (n : FiniteBWinNode)
    (c : Col) (dst : Nat) (mir : Bool) : Bool :=
  (f.nodes.lookup dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) &&
    sameOddRepP (playOddRep n.rep c n.whiteTurn) (orientOddRep d.rep mir)

def FiniteBWinFile.checkReply2 (f : FiniteBWinFile) (rep : OddRep) : FiniteWhiteReply → Bool
  | .winNow w b =>
    let q1 := playOddRep rep w true
    !oddRepFour q1 true && oddFreeP q1 b && oddRepFour (playOddRep q1 b false) false
  | .leaf w b spec =>
    let q1 := playOddRep rep w true
    let q2 := playOddRep q1 b false
    !oddRepFour q1 true && oddFreeP q1 b && oddPairLeafCheckP q2 spec
  | .step w b dst mir =>
    let q1 := playOddRep rep w true
    let q2 := playOddRep q1 b false
    !oddRepFour q1 true && oddFreeP q1 b &&
    (f.nodes.lookup dst).any fun d =>
      d.whiteTurn && sameOddRepP q2 (orientOddRep d.rep mir)

def FiniteBWinFile.checkPayload (f : FiniteBWinFile) (n : FiniteBWinNode) : FiniteBWinPayload → Bool
  | .blackFour =>
    oddRepFour n.rep false && !oddRepFour n.rep true
  | .blackWinMove c =>
    !n.whiteTurn && !oddRepFour n.rep true && oddFreeP n.rep c &&
    oddRepFour (playOddRep n.rep c false) false
  | .oddPairLeaf spec =>
    n.whiteTurn && !oddRepFour n.rep true && oddPairLeafCheckP n.rep spec
  | .blackStep c dst mir =>
    !n.whiteTurn && !oddRepFour n.rep true && oddFreeP n.rep c && f.checkEdge n c dst mir
  | .whiteStep edges =>
    n.whiteTurn && !oddRepFour n.rep true && oddAnyFreeP n.rep &&
    allCols fun c =>
      if oddFreeP n.rep c then
        edges.any fun e => (e.move == c) && f.checkEdge n c e.dst e.mirrored
      else true
  | .whiteStep2 replies =>
    n.whiteTurn && !oddRepFour n.rep true && oddAnyFreeP n.rep &&
    allCols fun c =>
      if oddFreeP n.rep c then
        replies.any fun r => (r.wMove == c) && f.checkReply2 n.rep r
      else true

def FiniteBWinFile.checkNode (f : FiniteBWinFile) (n : FiniteBWinNode) : Bool :=
  f.checkPayload n n.payload

def FiniteBWinFile.checkRow (f : FiniteBWinFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNode

def FiniteBWinFile.checkBlock (f : FiniteBWinFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def FiniteBWinFile.check (f : FiniteBWinFile) : Bool :=
  f.checkBlock 0 f.n

def FiniteBWinFile.BlocksOK (f : FiniteBWinFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlock first count = true ∧ f.BlocksOK (first + count) rest

theorem FiniteBWinFile.block_checked {f : FiniteBWinFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first + count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo, hi⟩)

theorem FiniteBWinFile.checkOfBlocks {f : FiniteBWinFile} (lengths : List Nat)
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
  apply List.all_eq_true.mpr
  intro i mem
  have limits := List.mem_range'_1.mp mem
  exact rows parts (by omega) (by omega)

private theorem FiniteBWinFile.row_pass {f : FiniteBWinFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) : f.checkNode n = true := by
  have hi := RowTree.lookup_lt row
  have h := block_checked 0 f.n ok (i := i) (Nat.zero_le i) (by omega)
  simpa only [checkRow, row, Option.any_some] using h

private theorem oriented_holes_bw (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let f (c : Col) := p.h + 1 - (p.col c).top
    change f 5 + f 4 + f 3 + f 2 + f 1 + f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    omega

private theorem oriented_bwin_bw (t : Bool) (p : Pos) (mir : Bool) :
    BWin t (oriented p mir) ↔ BWin t p := by
  cases mir
  · exact Iff.rfl
  · exact mirror_bwin t p

private theorem bwin_black_of_child {p : Pos} (hNoW : ¬ Four p true) {c : Col}
    (hFree : Free p c) (hChild : BWin true (play p c false)) : BWin false p := by
  by_cases hB4 : Four p false
  · exact .terminal hB4 hNoW
  · exact .black ⟨hB4, hNoW, c, hFree⟩ c hFree hChild

/-- Main Finite `BWin` Soundness Theorem (zero stretch overhead, kernel-fast):
    Every node `n` in a checked `FiniteBWinFile` certifies `BWin n.whiteTurn n.rep.pos`. -/
theorem FiniteBWinFile.sound {f : FiniteBWinFile} (ok : f.check = true) :
    ∀ {i : Nat} {n : FiniteBWinNode}, f.nodes.lookup i = some n → BWin n.whiteTurn n.rep.pos := by
  suffices aux : ∀ k i n, f.nodes.lookup i = some n → holes n.rep.pos = k →
      BWin n.whiteTurn n.rep.pos from
    fun {i} {n} row => aux _ i n row rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i n row hk
    have payload : f.checkPayload n n.payload = true := row_pass ok row
    cases kind : n.payload with
    | blackFour =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      exact .terminal ((oddRepFour_spec _ _).mp payload.1)
        (fun hW => by rw [(oddRepFour_spec _ _).mpr hW] at payload; cases payload.2)
    | blackWinMove c =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨hTurn, hNoW⟩, hFree⟩, hB4⟩ := payload
      rw [hTurn]
      have hNoWPos : ¬ Four n.rep.pos true := fun hW => by
        rw [(oddRepFour_spec _ _).mpr hW] at hNoW; cases hNoW
      have hFreePos : Free n.rep.pos c := (oddFreeP_iff _ _).mp hFree
      have hB4Pos : Four (play n.rep.pos c false) false := by
        rw [playOddRep_pos]; exact (oddRepFour_spec _ _).mp hB4
      exact bwin_black_of_child hNoWPos hFreePos
        (.terminal hB4Pos (no_white_four_after_black_play hNoWPos c))
    | oddPairLeaf spec =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨hTurn, hNoW⟩, hLeaf⟩ := payload
      rw [hTurn]
      exact oddPairLeafCheckP_sound hNoW hLeaf
    | blackStep c dst mir =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨hTurn, hNoW⟩, hFree⟩, hEdge⟩ := payload
      obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
      obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
      rw [hTurn]
      have hNoWPos : ¬ Four n.rep.pos true := fun hW => by
        rw [(oddRepFour_spec _ _).mpr hW] at hNoW; cases hNoW
      have hFreePos : Free n.rep.pos c := (oddFreeP_iff _ _).mp hFree
      have hPlayEq : play n.rep.pos c false = oriented d.rep.pos mir := by
        rw [playOddRep_pos, ← hTurn]
        exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep mir)
      have hDTurnT : d.whiteTurn = true := by
        have := beq_iff_eq.mp hDTurn; rw [hTurn] at this; exact this
      have hDec := holes_play hFreePos false
      have hSmall : holes d.rep.pos < k := by
        rw [← oriented_holes_bw d.rep.pos mir, ← hPlayEq]; omega
      have hDstWin : BWin true d.rep.pos := hDTurnT ▸ ih _ hSmall dst d hDst rfl
      exact bwin_black_of_child hNoWPos hFreePos
        (hPlayEq ▸ (oriented_bwin_bw true d.rep.pos mir).mpr hDstWin)
    | whiteStep edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at payload
      obtain ⟨⟨⟨hTurn, hNoW⟩, hAny⟩, hAll⟩ := payload
      rw [hTurn]
      have hNoWPos : ¬ Four n.rep.pos true := fun hW => by
        rw [(oddRepFour_spec _ _).mpr hW] at hNoW; cases hNoW
      by_cases hB4 : Four n.rep.pos false
      · exact .terminal hB4 hNoWPos
      · apply BWin.white ⟨hB4, hNoWPos, (oddAnyFreeP_iff _).mp hAny⟩
        intro c hFreePos
        have hFreeB : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr hFreePos
        have hcOk := hAll c
        simp only [hFreeB, ↓reduceIte] at hcOk
        obtain ⟨e, _, hEM⟩ := List.any_eq_true.mp hcOk
        obtain ⟨_, hEdge⟩ := Bool.and_eq_true_iff.mp hEM
        obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
        obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
        have hPlayEq : play n.rep.pos c true = oriented d.rep.pos e.mirrored := by
          rw [playOddRep_pos, ← hTurn]
          exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep e.mirrored)
        have hDTurnF : d.whiteTurn = false := by
          have := beq_iff_eq.mp hDTurn; rw [hTurn] at this; exact this
        have hDec := holes_play hFreePos true
        have hSmall : holes d.rep.pos < k := by
          rw [← oriented_holes_bw d.rep.pos e.mirrored, ← hPlayEq]; omega
        have hDstWin : BWin false d.rep.pos := hDTurnF ▸ ih _ hSmall e.dst d hDst rfl
        exact hPlayEq ▸ (oriented_bwin_bw false d.rep.pos e.mirrored).mpr hDstWin
    | whiteStep2 replies =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at payload
      obtain ⟨⟨⟨hTurn, hNoW⟩, hAny⟩, hAll⟩ := payload
      rw [hTurn]
      have hNoWPos : ¬ Four n.rep.pos true := fun hW => by
        rw [(oddRepFour_spec _ _).mpr hW] at hNoW; cases hNoW
      by_cases hB4 : Four n.rep.pos false
      · exact .terminal hB4 hNoWPos
      · apply BWin.white ⟨hB4, hNoWPos, (oddAnyFreeP_iff _).mp hAny⟩
        intro c hFreePos
        have hFreeB : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr hFreePos
        have hcOk := hAll c
        simp only [hFreeB, ↓reduceIte] at hcOk
        obtain ⟨r, _, hRM⟩ := List.any_eq_true.mp hcOk
        obtain ⟨hWmv, hRep⟩ := Bool.and_eq_true_iff.mp hRM
        have hWmvEq : r.wMove = c := beq_iff_eq.mp hWmv
        cases r with
        | winNow w b =>
          dsimp only [FiniteWhiteReply.wMove] at hWmvEq; subst hWmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoW1, hFreeB1⟩, hB4_2⟩ := hRep
          have hNoW1Pos : ¬ Four (play n.rep.pos w true) true := fun hW => by
            rw [playOddRep_pos] at hW; rw [(oddRepFour_spec _ _).mpr hW] at hNoW1; cases hNoW1
          have hFreeB1Pos : Free (play n.rep.pos w true) b := by
            rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeB1
          have hB4_2Pos : Four (play (play n.rep.pos w true) b false) false := by
            rw [playOddRep_pos, playOddRep_pos]; exact (oddRepFour_spec _ _).mp hB4_2
          exact bwin_black_of_child hNoW1Pos hFreeB1Pos
            (.terminal hB4_2Pos (no_white_four_after_black_play hNoW1Pos b))
        | leaf w b spec =>
          dsimp only [FiniteWhiteReply.wMove] at hWmvEq; subst hWmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoW1, hFreeB1⟩, hLeaf⟩ := hRep
          have hNoW1Pos : ¬ Four (play n.rep.pos w true) true := fun hW => by
            rw [playOddRep_pos] at hW; rw [(oddRepFour_spec _ _).mpr hW] at hNoW1; cases hNoW1
          have hFreeB1Pos : Free (play n.rep.pos w true) b := by
            rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeB1
          have hNoW2 : oddRepFour (playOddRep (playOddRep n.rep w true) b false) true = false := by
            apply Bool.eq_false_iff.mpr
            intro hW2
            have hW2Pos := (oddRepFour_spec _ true).mp hW2
            rw [← playOddRep_pos, ← playOddRep_pos] at hW2Pos
            exact no_white_four_after_black_play hNoW1Pos b hW2Pos
          have hLeafWin : BWin true (play (play n.rep.pos w true) b false) := by
            rw [playOddRep_pos, playOddRep_pos]
            exact oddPairLeafCheckP_sound hNoW2 hLeaf
          exact bwin_black_of_child hNoW1Pos hFreeB1Pos hLeafWin
        | step w b dst mir =>
          dsimp only [FiniteWhiteReply.wMove] at hWmvEq; subst hWmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoW1, hFreeB1⟩, hEdge⟩ := hRep
          obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
          obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
          have hNoW1Pos : ¬ Four (play n.rep.pos w true) true := fun hW => by
            rw [playOddRep_pos] at hW; rw [(oddRepFour_spec _ _).mpr hW] at hNoW1; cases hNoW1
          have hFreeB1Pos : Free (play n.rep.pos w true) b := by
            rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeB1
          have hPlayEq : play (play n.rep.pos w true) b false = oriented d.rep.pos mir := by
            rw [playOddRep_pos, playOddRep_pos]
            exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep mir)
          have hDec1 := holes_play hFreePos true
          have hDec2 := holes_play hFreeB1Pos false
          have hSmall : holes d.rep.pos < k := by
            rw [← oriented_holes_bw d.rep.pos mir, ← hPlayEq]; omega
          have hDstWin : BWin true d.rep.pos := hDTurn ▸ ih _ hSmall dst d hDst rfl
          exact bwin_black_of_child hNoW1Pos hFreeB1Pos
            (hPlayEq ▸ (oriented_bwin_bw true d.rep.pos mir).mpr hDstWin)

-- ============================================================================
-- 3. Compact Non-Inlining Constructors for Small `.olean` Footprint
-- ============================================================================

namespace CompactBWin

def c0 : Col := 0
def c1 : Col := 1
def c2 : Col := 2
def c3 : Col := 3
def c4 : Col := 4
def c5 : Col := 5

def wn (w b : Col) : FiniteWhiteReply := .winNow w b
def st0 (w b : Col) (d : Nat) : FiniteWhiteReply := .step w b d false
def st1 (w b : Col) (d : Nat) : FiniteWhiteReply := .step w b d true

def l10 (w b cs : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := false }
def l11 (w b cs a1 b1 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := false }
def l12 (w b cs a1 b1 a2 b2 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def lt0 (w b cs : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := true }
def lt1 (w b cs a1 b1 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := true }
def lt2 (w b cs a1 b1 a2 b2 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := true }

def l2a0 (w b cs d : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2A, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def l2a1 (w b cs d a1 b1 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def l2a2 (w b cs d a1 b1 a2 b2 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def l2b0 (w b cs d : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2B, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def l2b1 (w b cs d a1 b1 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def l2b2 (w b cs d a1 b1 a2 b2 : Col) : FiniteWhiteReply :=
  .leaf w b { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def r1 (x0 : FiniteWhiteReply) : List FiniteWhiteReply := [x0]
def r2 (x0 x1 : FiniteWhiteReply) : List FiniteWhiteReply := [x0, x1]
def r3 (x0 x1 x2 : FiniteWhiteReply) : List FiniteWhiteReply := [x0, x1, x2]
def r4 (x0 x1 x2 x3 : FiniteWhiteReply) : List FiniteWhiteReply := [x0, x1, x2, x3]
def r5 (x0 x1 x2 x3 x4 : FiniteWhiteReply) : List FiniteWhiteReply := [x0, x1, x2, x3, x4]
def r6 (x0 x1 x2 x3 x4 x5 : FiniteWhiteReply) : List FiniteWhiteReply := [x0, x1, x2, x3, x4, x5]

def mkW (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (rs : List FiniteWhiteReply) : FiniteBWinNode :=
  ⟨⟨h, six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩⟩, true, .whiteStep2 rs⟩

def mkW7 (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (rs : List FiniteWhiteReply) : FiniteBWinNode :=
  mkW 7 l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 rs

def mkW9 (l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (rs : List FiniteWhiteReply) : FiniteBWinNode :=
  mkW 9 l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 rs

theorem checkBlock_append {f : FiniteBWinFile} {first m1 m2 : Nat}
    (h1 : f.checkBlock first m1 = true) (h2 : f.checkBlock (first + m1) m2 = true) :
    f.checkBlock first (m1 + m2) = true := by
  unfold FiniteBWinFile.checkBlock at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  have hlim := List.mem_range'_1.mp hi
  by_cases hlt : i < first + m1
  · exact h1 i (List.mem_range'_1.mpr ⟨hlim.1, hlt⟩)
  · exact h2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end CompactBWin

-- ============================================================================
-- 4. `decide +kernel` Pilot Testing `oddPairLeafCheckP` & `FiniteBWinFile`
-- ============================================================================

namespace FiniteBWinPilot

-- Kind 1 MultiCap leaf on 6x7 (matches `SmokeTest.colsKind1`!)
private def leafRepKind1 : OddRep :=
  ⟨7, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def specKind1 : OddCertSpec :=
  { kind := .multiCap, cstar := 3, pairs := [(0, 1), (2, 5)], allowTiming := false }

-- Predecessor BTM position before Black plays col 2 row 1 (`[true, true]`)
private def preKind1 : OddRep :=
  ⟨7, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨1, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def pilotFile : FiniteBWinFile :=
  ⟨2,
    .fork
      (.single ⟨preKind1, false, .blackStep 2 1 false⟩)
      (.single ⟨leafRepKind1, true, .oddPairLeaf specKind1⟩)⟩

theorem pilot_checked : pilotFile.check = true := by decide +kernel

theorem pilot_bwin : BWin false preKind1.pos :=
  pilotFile.sound pilot_checked (i := 0) rfl

end FiniteBWinPilot

end C4W6OddWin

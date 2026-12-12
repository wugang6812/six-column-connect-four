/-
  OddPairLeaf.lean
  Decidable checker `oddPairLeafCheck` and full soundness proof (`BWin true p`)
  for all three All-Odd-Heights 6-Column Connect Four First-Player (Black) Leaf Theorems
  matching `c4w6_odd_ccone_v2.cpp`:
    - Kind 1 (`multiCap`): Multi-Column Static-Cap OddPairLeaf + optional Timing-Aware verification
    - Kind 2A (`stacked2A`): StackedOddCol `(b, b+1)` at `(odd0, even0)` in odd-height column `d`
    - Kind 2B (`stacked2B`): StackedOddCol `(b, b+1)` at `(even0, odd0)` in odd-height column `d`

  Zero `sorry`, zero custom axioms, kernel-computable Bool checker.
-/

import OddGame

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

-- ============================================================================
-- 1. Specification Data Types & Decidable Checker (`oddPairLeafCheck`)
-- ============================================================================

inductive OddLeafKind where
  | multiCap   -- Kind 1: MultiCap + optional Timing
  | stacked2A  -- Kind 2A: StackedOddCol (odd0, even0)
  | stacked2B  -- Kind 2B: StackedOddCol (even0, odd0)
  deriving DecidableEq, Repr

structure OddCertSpec where
  kind : OddLeafKind
  cstar : Col
  dcol : Col := 0
  pairs : List (Col × Col) := []
  allowTiming : Bool := true
  deriving DecidableEq, Repr

/-- Cell lookup on bottom-up column lists (`true = Black`, `false = White`). -/
def cellIsBlack (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  match (cols c)[y]? with
  | some true => true
  | _ => false

def cellIsWhite (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  match (cols c)[y]? with
  | some false => true
  | _ => false

theorem cellIsBlack_iff (cols : Col → List Bool) (c : Col) (y : Nat) :
    cellIsBlack cols c y = true ↔ ∃ hy : y < (cols c).length, (cols c)[y]'hy = true := by
  unfold cellIsBlack
  by_cases hy : y < (cols c).length
  · rw [List.getElem?_eq_getElem hy]
    cases h : (cols c)[y]'hy <;> simp [hy, h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hy)]
    simp [hy]

theorem cellIsWhite_iff (cols : Col → List Bool) (c : Col) (y : Nat) :
    cellIsWhite cols c y = true ↔ ∃ hy : y < (cols c).length, (cols c)[y]'hy = false := by
  unfold cellIsWhite
  by_cases hy : y < (cols c).length
  · rw [List.getElem?_eq_getElem hy]
    cases h : (cols c)[y]'hy <;> simp [hy, h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hy)]
    simp [hy]

theorem cellIsBlack_lt {cols : Col → List Bool} {c : Col} {y : Nat}
    (h : cellIsBlack cols c y = true) : y < (cols c).length :=
  ((cellIsBlack_iff cols c y).mp h).1

theorem cellIsWhite_lt {cols : Col → List Bool} {c : Col} {y : Nat}
    (h : cellIsWhite cols c y = true) : y < (cols c).length :=
  ((cellIsWhite_iff cols c y).mp h).1

/-- Bounded 4-in-a-row check over all 15 lines and base rows `0 ≤ y < H`. -/
def hasFourBounded (H : Nat) (P : Col → Nat → Bool) : Bool :=
  (List.range H).any fun y =>
    Encoding.lines.xs.any fun a =>
      (Encoding.fins 4).xs.all fun i => P (a.col i) (y + a.dy i)

theorem line_has_zero_dy (a : Line) : ∃ i : Fin 4, a.dy i = 0 := by
  cases a with
  | v _ => exact ⟨0, rfl⟩
  | hz _ => exact ⟨0, rfl⟩
  | up _ => exact ⟨0, rfl⟩
  | dn _ => exact ⟨3, rfl⟩

theorem hasFourBounded_iff {H : Nat} {P : Col → Nat → Bool}
    (hBound : ∀ c y, P c y = true → y < H) :
    hasFourBounded H P = true ↔ hasFourProp (fun c y => P c y = true) := by
  rw [hasFour_window]
  unfold hasFourBounded
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨y, _, a, _, hall⟩
    exact ⟨a.win y, fun i => by simpa only [Encoding.win_col, Encoding.win_row] using hall i ((Encoding.fins 4).mem i)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
    obtain ⟨i0, hi0⟩ := line_has_zero_dy a
    have hy : y < H := by
      have h0 := hw i0
      simp only [Encoding.win_col, Encoding.win_row, hi0, Nat.add_zero] at h0
      exact hBound _ _ h0
    exact ⟨y, hy, a, Encoding.lines.mem a, fun i _ => by
      simpa only [Encoding.win_col, Encoding.win_row] using hw i⟩

/-- Static Black winning cell (`bwin` in C++): empty cell `(c, y)` (`len c ≤ y < H`)
    completing a 4-in-a-row with 3 existing Black stones in `cols`. -/
def isStaticBlackThreat (H : Nat) (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  decide ((cols c).length ≤ y ∧ y < H) &&
  Encoding.lines.xs.any fun a =>
    (Encoding.fins 4).xs.any fun k =>
      (a.col k == c) && decide (a.dy k ≤ y) &&
      (Encoding.fins 4).xs.all fun j =>
        (j == k) || cellIsBlack cols (a.col j) (y - a.dy k + a.dy j)

def StaticBlackThreat (H : Nat) (cols : Col → List Bool) (c : Col) (y : Nat) : Prop :=
  (cols c).length ≤ y ∧ y < H ∧
  ∃ (w : Window4) (k : Fin 4),
    w.col k = c ∧ w.row k = y ∧
    ∀ j : Fin 4, j ≠ k → cellIsBlack cols (w.col j) (w.row j) = true

theorem isStaticBlackThreat_iff (H : Nat) (cols : Col → List Bool) (c : Col) (y : Nat) :
    isStaticBlackThreat H cols c y = true ↔ StaticBlackThreat H cols c y := by
  unfold isStaticBlackThreat StaticBlackThreat
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hle, hlt⟩, a, _, k, _, ⟨hcol, hdy⟩, hall⟩
    refine ⟨hle, hlt, a.win (y - a.dy k), k, ?_, ?_, ?_⟩
    · simpa only [Encoding.win_col] using hcol
    · simp only [Encoding.win_row]; omega
    · intro j hj
      have h := hall j ((Encoding.fins 4).mem j)
      rcases h with rfl | hb
      · exact False.elim (hj rfl)
      · simpa only [Encoding.win_col, Encoding.win_row] using hb
  · rintro ⟨hle, hlt, w, k, hcol, hrow, hall⟩
    obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
    simp only [Encoding.win_col, Encoding.win_row] at hcol hrow
    refine ⟨⟨hle, hlt⟩, a, Encoding.lines.mem a, k, (Encoding.fins 4).mem k,
      ⟨hcol, by omega⟩, fun j _ => ?_⟩
    by_cases hjk : j = k
    · exact Or.inl hjk
    · right
      have hsub : y - a.dy k = baseY := by omega
      rw [hsub]
      simpa only [Encoding.win_col, Encoding.win_row] using hall j hjk

/-- Find the least `y < H` satisfying `P y = true`. -/
def firstMatchingAux (P : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | cur, rem + 1 => if P cur then some cur else firstMatchingAux P (cur + 1) rem

def firstMatching (H : Nat) (P : Nat → Bool) : Option Nat :=
  firstMatchingAux P 0 H

theorem firstMatchingAux_some (P : Nat → Bool) :
    ∀ (rem cur r : Nat),
      firstMatchingAux P cur rem = some r ↔
        cur ≤ r ∧ r < cur + rem ∧ P r = true ∧ ∀ y, cur ≤ y → y < r → P y = false := by
  intro rem
  induction rem with
  | zero =>
    intro cur r
    simp [firstMatchingAux]
    omega
  | succ rem ih =>
    intro cur r
    unfold firstMatchingAux
    by_cases hcur : P cur = true
    · simp only [hcur, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, by omega, hcur, fun _ h1 h2 => by omega⟩
      · rintro ⟨h1, _, _, hmin⟩
        by_cases heq : cur = r
        · exact heq
        · have hf := hmin cur (Nat.le_refl _) (by omega)
          rw [hcur] at hf; cases hf
    · have hcurf : P cur = false := Bool.eq_false_iff.mpr hcur
      simp only [hcurf, Bool.false_eq_true, ↓reduceIte]
      rw [ih (cur + 1) r]
      constructor
      · rintro ⟨h1, h2, hpr, hmin⟩
        refine ⟨by omega, by omega, hpr, fun y hy1 hy2 => ?_⟩
        by_cases hy : y = cur
        · exact hy ▸ hcurf
        · exact hmin y (by omega) hy2
      · rintro ⟨h1, h2, hpr, hmin⟩
        have hne : cur ≠ r := fun heq => by rw [← heq, hcurf] at hpr; cases hpr
        exact ⟨by omega, by omega, hpr, fun y hy1 hy2 => hmin y (by omega) hy2⟩

theorem firstMatchingAux_none (P : Nat → Bool) :
    ∀ (rem cur : Nat),
      firstMatchingAux P cur rem = none ↔ ∀ y, cur ≤ y → y < cur + rem → P y = false := by
  intro rem
  induction rem with
  | zero =>
    intro cur
    simp [firstMatchingAux]
    omega
  | succ rem ih =>
    intro cur
    unfold firstMatchingAux
    by_cases hcur : P cur = true
    · simp only [hcur, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have hf := hall cur (Nat.le_refl _) (by omega)
      rw [hcur] at hf; cases hf
    · have hcurf : P cur = false := Bool.eq_false_iff.mpr hcur
      simp only [hcurf, Bool.false_eq_true, ↓reduceIte]
      rw [ih (cur + 1)]
      constructor
      · intro hall y hy1 hy2
        by_cases hy : y = cur
        · exact hy ▸ hcurf
        · exact hall y (by omega) (by omega)
      · intro hall y hy1 hy2
        exact hall y (by omega) (by omega)

theorem firstMatching_some (H : Nat) (P : Nat → Bool) (r : Nat) :
    firstMatching H P = some r ↔ r < H ∧ P r = true ∧ ∀ y, y < r → P y = false := by
  unfold firstMatching
  rw [firstMatchingAux_some]
  simp only [Nat.zero_le, Nat.zero_add, true_and, forall_const]

theorem firstMatching_none (H : Nat) (P : Nat → Bool) :
    firstMatching H P = none ↔ ∀ y, y < H → P y = false := by
  unfold firstMatching
  rw [firstMatchingAux_none]
  simp only [Nat.zero_le, Nat.zero_add, forall_const]

/-- Start row for ClaimOdd vertical pairs in column `c` (always odd). -/
def startRow (cols : Col → List Bool) (c : Col) : Nat :=
  if (cols c).length % 2 == 1 then (cols c).length else (cols c).length + 1

theorem startRow_odd (cols : Col → List Bool) (c : Col) : startRow cols c % 2 = 1 := by
  unfold startRow
  by_cases h : (cols c).length % 2 = 1 <;> simp [h] <;> omega

theorem startRow_ge (cols : Col → List Bool) (c : Col) : (cols c).length ≤ startRow cols c := by
  unfold startRow
  split <;> omega

/-- Lowest static even0 Black threat above `startRow` in column `c` (if any). -/
def capOtherOpt (H : Nat) (cols : Col → List Bool) (c : Col) : Option Nat :=
  let st := startRow cols c
  firstMatching H (fun y => decide (st + 1 ≤ y ∧ y % 2 = 0) && isStaticBlackThreat H cols c y)

def capOther (H : Nat) (cols : Col → List Bool) (c : Col) : Nat :=
  (capOtherOpt H cols c).getD H

theorem capOther_le (H : Nat) (cols : Col → List Bool) (c : Col) :
    capOther H cols c ≤ H := by
  unfold capOther
  cases h : capOtherOpt H cols c with
  | none => exact Nat.le_refl H
  | some r =>
    simp only [Option.getD_some]
    exact Nat.le_of_lt ((firstMatching_some _ _ _).mp h).1

theorem capOther_lt_spec {H : Nat} {cols : Col → List Bool} {c : Col}
    (hlt : capOther H cols c < H) :
    startRow cols c + 1 ≤ capOther H cols c ∧
    capOther H cols c % 2 = 0 ∧
    StaticBlackThreat H cols c (capOther H cols c) := by
  unfold capOther at hlt ⊢
  cases h : capOtherOpt H cols c with
  | none => simp [h] at hlt
  | some r =>
    simp only [h, Option.getD_some] at hlt ⊢
    have hs := ((firstMatching_some _ _ _).mp h).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1.1, hs.1.2, (isStaticBlackThreat_iff H cols c r).mp hs.2⟩

/-- Lowest static odd0 Black threat in `cstar` above `len cstar`. -/
def bstarOpt (H : Nat) (cols : Col → List Bool) (cstar : Col) : Option Nat :=
  firstMatching H (fun y =>
    decide ((cols cstar).length + 1 ≤ y ∧ y % 2 = 1) && isStaticBlackThreat H cols cstar y)

/-- Lowest stacked `(odd0, even0)` static Black threat pair `(b, b+1)` in column `d` (Kind 2A). -/
def stacked2AOpt (H : Nat) (cols : Col → List Bool) (d : Col) : Option Nat :=
  firstMatching H (fun y =>
    decide ((cols d).length ≤ y ∧ y % 2 = 1) &&
    isStaticBlackThreat H cols d y && isStaticBlackThreat H cols d (y + 1))

/-- Lowest stacked `(even0, odd0)` static Black threat pair `(b, b+1)` in column `d` (Kind 2B). -/
def stacked2BOpt (H : Nat) (cols : Col → List Bool) (d : Col) : Option Nat :=
  firstMatching H (fun y =>
    decide ((cols d).length + 1 ≤ y ∧ y % 2 = 0) &&
    isStaticBlackThreat H cols d y && isStaticBlackThreat H cols d (y + 1))

/-- Base ClaimOdd White and Black cells in column `c ≠ cstar`. -/
def baseWOther (H : Nat) (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  decide (startRow cols c ≤ y ∧ y < capOther H cols c ∧ y % 2 = 1)

def baseBOther (H : Nat) (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  decide (startRow cols c ≤ y ∧ y < capOther H cols c ∧ y % 2 = 0)

/-- Partner lookup and exact validation of `pairs` partitioning `{c | len c % 2 = 0 ∧ c ≠ cstar}`. -/
def partnerOf : List (Col × Col) → Col → Option Col
  | [], _ => none
  | (a, b) :: rest, c =>
    if c == a then some b
    else if c == b then some a
    else partnerOf rest c

def pairEndpoints (pairs : List (Col × Col)) : List Col :=
  pairs.flatMap fun (a, b) => [a, b]

def validEvenPairs (cols : Col → List Bool) (cstar : Col) (pairs : List (Col × Col)) : Bool :=
  ((cols cstar).length % 2 == 0) &&
  pairs.all (fun p =>
    p.1 != p.2 && p.1 != cstar && p.2 != cstar &&
    (cols p.1).length % 2 == 0 && (cols p.2).length % 2 == 0) &&
  (Encoding.fins 6).xs.all fun c =>
    let cnt := (pairEndpoints pairs).count c
    if (cols c).length % 2 == 0 && c != cstar then cnt == 1 else cnt == 0

/-- All `2^pairs.length` cross-pair orientations. -/
def allPairOrients : List (Col × Col) → List (Col → Bool)
  | [] => [fun _ => false]
  | (a, b) :: rest =>
    let sub := allPairOrients rest
    sub.map (fun o c => if c == a then true else if c == b then false else o c) ++
    sub.map (fun o c => if c == a then false else if c == b then true else o c)

/-- Kind 1 White and Black upper-bound masks for orientation `o`. -/
def wMaxKind1 (H : Nat) (cols : Col → List Bool) (cstar : Col) (bstar : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) : Bool :=
  cellIsWhite cols c y ||
  if c == cstar then
    decide ((cols cstar).length ≤ y ∧ y < bstar ∧ y % 2 = 0)
  else if (cols c).length % 2 == 1 then
    baseWOther H cols c y
  else
    decide (y = (cols c).length ∧ o c = true) || baseWOther H cols c y

def bMaxKind1 (H : Nat) (cols : Col → List Bool) (cstar : Col) (bstar : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) : Bool :=
  cellIsBlack cols c y ||
  if c == cstar then
    decide ((cols cstar).length ≤ y ∧ y < bstar ∧ y % 2 = 1)
  else if (cols c).length % 2 == 1 then
    baseBOther H cols c y
  else
    decide (y = (cols c).length ∧ o c = false) || baseBOther H cols c y

/-- Kind 1 Timing-Aware check matching `checkOneLineTiming128` / `checkTimingOrientation128`. -/
def slotContrib (cols : Col → List Bool) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (j : Fin 4) (c : Col) : Nat :=
  let cj := a.col j
  let rj := baseY + a.dy j
  if rj < (cols cj).length then 0
  else if j == last then
    if c == cj then rj else 0
  else if (partnerOf pairs cj).isSome && rj == (cols cj).length then
    if c == cj || partnerOf pairs cj == some c then (cols c).length + 1 else 0
  else
    if c == cj then rj + 2 else 0

def rawMinH (cols : Col → List Bool) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (c : Col) : Nat :=
  (Encoding.fins 4).xs.foldl
    (fun acc j => max acc (slotContrib cols pairs a baseY last j c))
    (cols c).length

def timingMinH (cols : Col → List Bool) (pairs : List (Col × Col))
    (a : Line) (baseY : Nat) (last : Fin 4) (c : Col) : Nat :=
  let m := rawMinH cols pairs a baseY last c
  match partnerOf pairs c with
  | none => m
  | some pc =>
    if m > (cols c).length || rawMinH cols pairs a baseY last pc > (cols pc).length then
      max m ((cols c).length + 1)
    else m

def timingImpossible (H : Nat) (cols : Col → List Bool) (cstar : Col) (bstar : Nat)
    (a : Line) (baseY : Nat) (last : Fin 4) : Bool :=
  (Encoding.fins 4).xs.any fun j =>
    let cj := a.col j
    let rj := baseY + a.dy j
    (j != last) && decide ((cols cj).length ≤ rj) &&
    ((cj == cstar && rj + 1 == bstar) ||
     (cj != cstar && capOther H cols cj < H && rj + 1 == capOther H cols cj))

def checkOneLineTiming (H : Nat) (cols : Col → List Bool) (cstar : Col) (bstar : Nat)
    (pairs : List (Col × Col)) (bMax : Col → Nat → Bool) (a : Line) (baseY : Nat) : Bool :=
  let hasEmpty := (Encoding.fins 4).xs.any fun i => decide ((cols (a.col i)).length ≤ baseY + a.dy i)
  hasEmpty &&
  (Encoding.fins 4).xs.all fun last =>
    if baseY + a.dy last < (cols (a.col last)).length then true
    else if timingImpossible H cols cstar bstar a baseY last then true
    else
      let minH := timingMinH cols pairs a baseY last
      hasFourBounded H (fun c y => decide (y < minH c) && bMax c y)

def checkTimingOrientation (H : Nat) (cols : Col → List Bool) (cstar : Col) (bstar : Nat)
    (pairs : List (Col × Col)) (wMax bMax : Col → Nat → Bool) : Bool :=
  (List.range H).all fun baseY =>
    Encoding.lines.xs.all fun a =>
      if (Encoding.fins 4).xs.all (fun i => wMax (a.col i) (baseY + a.dy i)) then
        checkOneLineTiming H cols cstar bstar pairs bMax a baseY
      else true

/-- Kind 2A / 2B White upper-bound mask given `dPat` on column `d` and orientation `o`. -/
def wMaxStacked (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (o : Col → Bool) (dPat : Nat → Bool) (c : Col) (y : Nat) : Bool :=
  cellIsWhite cols c y ||
  if c == cstar then
    decide ((cols cstar).length ≤ y ∧ y < H ∧ y % 2 = 0)
  else if c == d then
    dPat y
  else if (cols c).length % 2 == 1 then
    baseWOther H cols c y
  else
    decide (y = (cols c).length ∧ o c = true) || baseWOther H cols c y

/-- Unified column-`d` White patterns for StackedOddCol (Kind 2A and Kind 2B):
    - Phase 0 (no switch): odd rows in `[hd, dCap0)`
    - Phase 1 (switched at odd `s` with `hd ≤ s < dCap1`): odd rows in `[hd, s)` plus even rows in `[s+1, dCap1)`. -/
def dPatPhase0 (hd dCap0 : Nat) (y : Nat) : Bool :=
  decide (hd ≤ y ∧ y < dCap0 ∧ y % 2 = 1)

def dPatPhase1 (hd dCap1 s : Nat) (y : Nat) : Bool :=
  decide ((hd ≤ y ∧ y < s ∧ y % 2 = 1) ∨ (s + 1 ≤ y ∧ y < dCap1 ∧ y % 2 = 0))

def checkStackedPatterns (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (pairs : List (Col × Col)) (dCap0 dCap1 : Nat) : Bool :=
  let hd := (cols d).length
  (allPairOrients pairs).all fun o =>
    (!hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase0 hd dCap0))) &&
    (List.range dCap1).all fun s =>
      if hd ≤ s && s % 2 == 1 then
        !hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 hd dCap1 s))
      else true

/-- Decidable OddPairLeaf certificate verifier matching `c4w6_odd_ccone_v2.cpp`. -/
def oddPairLeafCheck (H : Nat) (cols : Col → List Bool) (spec : OddCertSpec) : Bool :=
  (H % 2 == 1) &&
  (Encoding.fins 6).xs.all (fun c => decide ((cols c).length ≤ H)) &&
  validEvenPairs cols spec.cstar spec.pairs &&
  match spec.kind with
  | .multiCap =>
    match bstarOpt H cols spec.cstar with
    | none => false
    | some bstar =>
      (allPairOrients spec.pairs).all fun o =>
        let wMax := wMaxKind1 H cols spec.cstar bstar o
        let bMax := bMaxKind1 H cols spec.cstar bstar o
        if !hasFourBounded H wMax then true
        else spec.allowTiming && checkTimingOrientation H cols spec.cstar bstar spec.pairs wMax bMax
  | .stacked2A =>
    let d := spec.dcol
    ((cols d).length % 2 == 1) && decide ((cols d).length < H) &&
    match stacked2AOpt H cols d with
    | none => false
    | some b => checkStackedPatterns H cols spec.cstar d spec.pairs (b + 1) b
  | .stacked2B =>
    let d := spec.dcol
    ((cols d).length % 2 == 1) && decide ((cols d).length + 2 < H) &&
    match stacked2BOpt H cols d with
    | none => false
    | some b => checkStackedPatterns H cols spec.cstar d spec.pairs b (b + 1)

-- ============================================================================
-- 2. Structural Properties of `validEvenPairs` and `allPairOrients`
-- ============================================================================

def ValidPairOrient (pairs : List (Col × Col)) (o : Col → Bool) : Prop :=
  ∀ c d : Col, partnerOf pairs c = some d → o d = !(o c)

private theorem count_pairEndpoints_cons (a b : Col) (rest : List (Col × Col)) (c : Col) :
    (pairEndpoints ((a, b) :: rest)).count c =
      (if a == c then 1 else 0) + (if b == c then 1 else 0) + (pairEndpoints rest).count c := by
  simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons]
  split <;> split <;> omega

private theorem partnerOf_of_count_zero {pairs : List (Col × Col)} {c : Col}
    (h0 : (pairEndpoints pairs).count c = 0) : partnerOf pairs c = none := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rw [count_pairEndpoints_cons] at h0
    have ha : c ≠ a := by
      intro heq; subst heq; simp at h0
    have hb : c ≠ b := by
      intro heq; subst heq; simp at h0
    simp only [partnerOf, beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

private theorem partnerOf_of_count_one {pairs : List (Col × Col)}
    (hNe : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hCnt : ∀ x : Col, (pairEndpoints pairs).count x ≤ 1) :
    ∀ c : Col, (pairEndpoints pairs).count c = 1 →
      ∃ d : Col, partnerOf pairs c = some d ∧ partnerOf pairs d = some c ∧ d ≠ c ∧
        (pairEndpoints pairs).count d = 1 := by
  induction pairs with
  | nil => intro c hc; simp [pairEndpoints] at hc
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab : a ≠ b := hNe (a, b) (by simp)
    have hNeRest : ∀ q ∈ rest, q.1 ≠ q.2 := fun q hq => hNe q (by simp [hq])
    have hCntRest : ∀ x : Col, (pairEndpoints rest).count x ≤ 1 := by
      intro x
      have hx := hCnt x
      rw [count_pairEndpoints_cons] at hx
      omega
    have haRest : (pairEndpoints rest).count a = 0 := by
      have ha := hCnt a
      rw [count_pairEndpoints_cons] at ha
      simp at ha
      omega
    have hbRest : (pairEndpoints rest).count b = 0 := by
      have hb := hCnt b
      rw [count_pairEndpoints_cons] at hb
      simp at hb
      omega
    intro c hc
    by_cases hca : c = a
    · subst c
      refine ⟨b, ?_, ?_, hab.symm, ?_⟩
      · simp [partnerOf]
      · simp [partnerOf, Ne.symm hab]
      · have hb := hCnt b
        rw [count_pairEndpoints_cons] at hb ⊢
        simp [hab, hbRest]
    · by_cases hcb : c = b
      · subst c
        refine ⟨a, ?_, ?_, hab, ?_⟩
        · simp [partnerOf, Ne.symm hab]
        · simp [partnerOf]
        · have ha := hCnt a
          rw [count_pairEndpoints_cons] at ha ⊢
          simp [Ne.symm hab, haRest]
      · have hcRest : (pairEndpoints rest).count c = 1 := by
          rw [count_pairEndpoints_cons] at hc
          have h1 : (a == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
          have h2 : (b == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcb)
          simp [h1, h2] at hc
          exact hc
        obtain ⟨d, hcd, hdc, hne, hdRest⟩ := ih hNeRest hCntRest c hcRest
        have hda : d ≠ a := fun h => by subst h; omega
        have hdb : d ≠ b := fun h => by subst h; omega
        refine ⟨d, ?_, ?_, hne, ?_⟩
        · simp [partnerOf, hca, hcb, hcd]
        · simp [partnerOf, hda, hdb, hdc]
        · rw [count_pairEndpoints_cons]
          have h1 : (a == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm hda)
          have h2 : (b == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm hdb)
          simp [h1, h2, hdRest]

structure EvenPairing (cols : Col → List Bool) (cstar : Col) (pairs : List (Col × Col)) : Prop where
  cstarEven : (cols cstar).length % 2 = 0
  partner_none : ∀ c : Col, ((cols c).length % 2 = 1 ∨ c = cstar) → partnerOf pairs c = none
  partner_some : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar →
    ∃ d : Col, partnerOf pairs c = some d ∧ partnerOf pairs d = some c ∧
      d ≠ c ∧ d ≠ cstar ∧ (cols d).length % 2 = 0
  distinct_endpoints : ∀ x : Col, (pairEndpoints pairs).count x ≤ 1
  pair_ne : ∀ p ∈ pairs, p.1 ≠ p.2

theorem validEvenPairs_spec {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (hValid : validEvenPairs cols cstar pairs = true) :
    EvenPairing cols cstar pairs := by
  unfold validEvenPairs at hValid
  have hAnd1 := Bool.and_eq_true_iff.mp hValid
  have hAnd2 := Bool.and_eq_true_iff.mp hAnd1.1
  have hcstar : (cols cstar).length % 2 = 0 := beq_iff_eq.mp hAnd2.1
  have hPairs := List.all_eq_true.mp hAnd2.2
  have hCols := List.all_eq_true.mp hAnd1.2
  have hColCount (x : Col) :
      if (cols x).length % 2 = 0 ∧ x ≠ cstar then (pairEndpoints pairs).count x = 1
      else (pairEndpoints pairs).count x = 0 := by
    have hx := hCols x ((Encoding.fins 6).mem x)
    dsimp only at hx
    by_cases he : (cols x).length % 2 = 0 ∧ x ≠ cstar
    · rw [ite_eq_left he]
      have hb : (((cols x).length % 2 == 0) && (x != cstar)) = true := by simp [he.1, he.2]
      rw [ite_eq_left hb] at hx
      exact beq_iff_eq.mp hx
    · rw [ite_eq_right he]
      have hb : (((cols x).length % 2 == 0) && (x != cstar)) = false := by
        cases h1 : ((cols x).length % 2 == 0) <;> cases h2 : (x != cstar) <;> simp_all
      rw [hb] at hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      exact beq_iff_eq.mp hx
  have hCnt : ∀ x : Col, (pairEndpoints pairs).count x ≤ 1 := by
    intro x
    have hx := hColCount x
    split at hx <;> omega
  have hNe : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    have h := hPairs p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact h.1.1.1.1
  refine ⟨hcstar, ?_, ?_, hCnt, hNe⟩
  · intro c hc
    have h0 : (pairEndpoints pairs).count c = 0 := by
      have hcc := hColCount c
      have hnot : ¬ ((cols c).length % 2 = 0 ∧ c ≠ cstar) := by
        rintro ⟨he, hne⟩
        rcases hc with hodd | rfl
        · omega
        · exact hne rfl
      rwa [ite_eq_right hnot] at hcc
    exact partnerOf_of_count_zero h0
  · intro c heven hne
    have h1 : (pairEndpoints pairs).count c = 1 := by
      have hcc := hColCount c
      rwa [ite_eq_left ⟨heven, hne⟩] at hcc
    obtain ⟨d, hcd, hdc, hdne, hd1⟩ := partnerOf_of_count_one hNe hCnt c h1
    have hdEvenNe : (cols d).length % 2 = 0 ∧ d ≠ cstar := by
      have hdd := hColCount d
      by_cases hcond : (cols d).length % 2 = 0 ∧ d ≠ cstar
      · exact hcond
      · rw [ite_eq_right hcond] at hdd; omega
    exact ⟨d, hcd, hdc, hdne, hdEvenNe.2, hdEvenNe.1⟩

theorem partnerOf_symm {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs) {c d : Col} (h : partnerOf pairs c = some d) :
    partnerOf pairs d = some c ∧ d ≠ c ∧ d ≠ cstar ∧ (cols d).length % 2 = 0 ∧
    c ≠ cstar ∧ (cols c).length % 2 = 0 := by
  by_cases hc : (cols c).length % 2 = 1 ∨ c = cstar
  · rw [ep.partner_none c hc] at h; cases h
  · have hce : (cols c).length % 2 = 0 := by omega
    have hcne : c ≠ cstar := fun heq => hc (Or.inr heq)
    obtain ⟨d', hcd', hdc', hdne', hdneC', hde'⟩ := ep.partner_some c hce hcne
    rw [h] at hcd'
    cases hcd'
    exact ⟨hdc', hdne', hdneC', hde', hcne, hce⟩

theorem exists_validPairOrient {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs) : ∃ o : Col → Bool, ValidPairOrient pairs o := by
  refine ⟨fun c => match partnerOf pairs c with | none => false | some d => decide (d.val < c.val), ?_⟩
  intro c d hcd
  obtain ⟨hdc, hdne, _, _, _, _⟩ := partnerOf_symm ep hcd
  simp only [hcd, hdc]
  have hval : d.val ≠ c.val := fun h => hdne (Fin.ext h)
  by_cases hlt : d.val < c.val
  · simp [hlt, show ¬ c.val < d.val by omega]
  · simp [hlt, show c.val < d.val by omega]

private theorem allPairOrients_covers_aux (pairs : List (Col × Col))
    (hNe : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hCnt : ∀ x : Col, (pairEndpoints pairs).count x ≤ 1)
    (o : Col → Bool) (hValid : ValidPairOrient pairs o) :
    ∃ o' ∈ allPairOrients pairs,
      ∀ c : Col, (partnerOf pairs c).isSome = true → o' c = o c := by
  induction pairs with
  | nil =>
    exact ⟨fun _ => false, by simp [allPairOrients], fun c hc => by simp [partnerOf] at hc⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab : a ≠ b := hNe (a, b) (by simp)
    have hNeRest : ∀ q ∈ rest, q.1 ≠ q.2 := fun q hq => hNe q (by simp [hq])
    have hCntRest : ∀ x : Col, (pairEndpoints rest).count x ≤ 1 := by
      intro x; have hx := hCnt x; rw [count_pairEndpoints_cons] at hx; omega
    have haRest : (pairEndpoints rest).count a = 0 := by
      have ha := hCnt a; rw [count_pairEndpoints_cons] at ha; simp at ha; omega
    have hbRest : (pairEndpoints rest).count b = 0 := by
      have hb := hCnt b; rw [count_pairEndpoints_cons] at hb; simp at hb; omega
    have hValidRest : ValidPairOrient rest o := by
      intro c d hcd
      have hca : c ≠ a := fun h => by subst h; rw [partnerOf_of_count_zero haRest] at hcd; cases hcd
      have hcb : c ≠ b := fun h => by subst h; rw [partnerOf_of_count_zero hbRest] at hcd; cases hcd
      exact hValid c d (by simp [partnerOf, hca, hcb, hcd])
    obtain ⟨o', ho'Mem, ho'Agree⟩ := ih hNeRest hCntRest hValidRest
    have hob : o b = !(o a) := hValid a b (by simp [partnerOf])
    cases hoa : o a with
    | true =>
      refine ⟨fun c => if c == a then true else if c == b then false else o' c, ?_, ?_⟩
      · simp only [allPairOrients, List.mem_append, List.mem_map]
        exact Or.inl ⟨o', ho'Mem, rfl⟩
      · intro c hc
        by_cases hca : c = a
        · subst hca; simp [hoa]
        · by_cases hcb : c = b
          · subst hcb; simp [Ne.symm hab, hob, hoa]
          · simp only [beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb,
              Bool.false_eq_true, ↓reduceIte]
            apply ho'Agree c
            simpa [partnerOf, hca, hcb] using hc
    | false =>
      refine ⟨fun c => if c == a then false else if c == b then true else o' c, ?_, ?_⟩
      · simp only [allPairOrients, List.mem_append, List.mem_map]
        exact Or.inr ⟨o', ho'Mem, rfl⟩
      · intro c hc
        by_cases hca : c = a
        · subst hca; simp [hoa]
        · by_cases hcb : c = b
          · subst hcb; simp [Ne.symm hab, hob, hoa]
          · simp only [beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb,
              Bool.false_eq_true, ↓reduceIte]
            apply ho'Agree c
            simpa [partnerOf, hca, hcb] using hc

theorem allPairOrients_covers {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs) {o : Col → Bool} (hValid : ValidPairOrient pairs o) :
    ∃ o' ∈ allPairOrients pairs,
      ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o' c = o c := by
  obtain ⟨o', hMem, hAgree⟩ := allPairOrients_covers_aux pairs ep.pair_ne ep.distinct_endpoints o hValid
  refine ⟨o', hMem, fun c heven hne => ?_⟩
  obtain ⟨d, hcd, _⟩ := ep.partner_some c heven hne
  exact hAgree c (by simp [hcd])

-- ============================================================================
-- 3. Generic Static Black Threat Immediate-Win Lemma
-- ============================================================================

theorem no_four_other_of_play {p : Pos} {c : Col} {x : Bool}
    (hNo : ¬ Four p (!x)) : ¬ Four (play p c x) (!x) := by
  intro hFour
  apply hNo
  obtain ⟨w, hw⟩ := (four_window (play p c x) (!x)).mp hFour
  apply (four_window p (!x)).mpr
  refine ⟨w, fun i => ⟨(hw i).1, ?_⟩⟩
  have hi := (hw i).2
  by_cases hcol : w.col i = c
  · rw [hcol] at hi ⊢
    simp only [play, ↓reduceIte, putAxis] at hi
    by_cases hrow : w.row i + 1 = (p.col c).top
    · rw [ite_eq_left hrow] at hi
      cases x <;> cases hi
    · rwa [ite_eq_right hrow] at hi
  · simpa [play, hcol] using hi

theorem bwin_of_staticThreat {H : Nat} {cols : Col → List Bool} {t : Rank} {f : Col → Nat → Bool}
    {c : Col}
    (hBase : ∀ j, (cols j).length ≤ t j)
    (hCap : ∀ j, t j ≤ H)
    (hAgree : ∀ j y, y < (cols j).length → f j y = !(cellIsBlack cols j y))
    (hThreat : StaticBlackThreat H cols c (t c))
    (hNoW : ¬ Four (prefixPos H t f) true) :
    BWin false (prefixPos H t f) := by
  by_cases hB : Four (prefixPos H t f) false
  · exact .terminal hB hNoW
  have hFree : Free (prefixPos H t f) c := by
    change t c + 1 ≤ H
    have := hThreat.2.1
    omega
  have hLive : Live (prefixPos H t f) := ⟨hB, hNoW, c, hFree⟩
  apply BWin.black hLive c hFree
  have hNoW' : ¬ Four (play (prefixPos H t f) c false) true :=
    no_four_other_of_play (x := false) hNoW
  apply BWin.terminal _ hNoW'
  obtain ⟨hThrGe, hltH, w, k, hwkc, hwkr, hall⟩ := hThreat
  apply (four_window (play (prefixPos H t f) c false) false).mpr
  refine ⟨w, fun i => ?_⟩
  by_cases hik : i = k
  · subst hik
    rw [hwkc, hwkr]
    refine ⟨hltH, ?_⟩
    simp [play, prefixPos, prefixAxis, putAxis]
  · have hblk := hall i hik
    have hlt := cellIsBlack_lt hblk
    have hbaseI := hBase (w.col i)
    have hcapI := hCap (w.col i)
    have hfi : f (w.col i) (w.row i) = false := by
      rw [hAgree (w.col i) (w.row i) hlt, hblk]; rfl
    refine ⟨show w.row i < H by omega, ?_⟩
    by_cases hcol : w.col i = c
    · have hrowNe : w.row i + 1 ≠ t c + 1 := by
        rw [hcol] at hlt
        omega
      simp only [play, hcol, ↓reduceIte, putAxis, prefixPos, prefixAxis, hrowNe]
      have hltT : w.row i < t c := by rw [hcol] at hlt; omega
      simp [hltT, hcol ▸ hfi]
    · simp only [play, hcol, ↓reduceIte, prefixPos, prefixAxis]
      have hltT : w.row i < t (w.col i) := by omega
      simp [hltT, hfi]

-- ============================================================================
-- 4. Kind 1 Soundness (MultiCap + Optional Timing)
-- ============================================================================

private def claimKind1 (cols : Col → List Bool) (cstar : Col) (o : Col → Bool)
    (c : Col) (y : Nat) : Bool :=
  if hy : y < (cols c).length then !((cols c)[y]'hy)
  else if c == cstar then decide (y % 2 = 0)
  else if (cols c).length % 2 == 0 && y == (cols c).length then o c
  else decide (y % 2 = 1)

private theorem claimKind1_base (cols : Col → List Bool) (cstar : Col) (o : Col → Bool)
    (c : Col) (y : Nat) (hy : y < (cols c).length) :
    claimKind1 cols cstar o c y = !(cellIsBlack cols c y) := by
  unfold claimKind1
  rw [dite_eq_left hy]
  unfold cellIsBlack
  rw [List.getElem?_eq_getElem hy]
  cases (cols c)[y]'hy <;> rfl

private theorem claimKind1_initial (H : Nat) (cols : Col → List Bool) (cstar : Col) (o : Col → Bool) :
    prefixPos H (fun c => (cols c).length) (claimKind1 cols cstar o) = colsToPos H cols := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    by_cases hy : y < (cols c).length
    · simp [prefixPos, prefixAxis, colsToPos, colsToAxis, claimKind1, hy]
    · simp [prefixPos, prefixAxis, colsToPos, colsToAxis, hy]

private structure Kind1Heights (H : Nat) (cols : Col → List Bool) (cstar : Col)
    (bstar : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarBound : t cstar < bstar ∧ t cstar % 2 = 0
  otherBound : ∀ c, c ≠ cstar → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c d, partnerOf pairs c = some d →
    ((cols c).length < t c ↔ (cols d).length < t d)

private theorem kind1Heights_cap {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hbLt : bstar < H) (s : Kind1Heights H cols cstar bstar pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hc : c = cstar
  · subst hc; have := s.cstarBound.1; omega
  · exact (s.otherBound c hc).2

private theorem kind1Heights_init {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs)
    (hFit : ∀ c, (cols c).length ≤ H)
    (hbGe : (cols cstar).length + 1 ≤ bstar) :
    Kind1Heights H cols cstar bstar pairs (fun c => (cols c).length) := by
  refine ⟨fun _ => Nat.le_refl _, ⟨by omega, ep.cstarEven⟩, ?_, fun _ _ => Or.inr rfl, fun _ _ _ => by simp⟩
  intro c _
  refine ⟨fun hlt => ?_, hFit c⟩
  have hspec := capOther_lt_spec hlt
  have hst := startRow_ge cols c
  omega

private def reorientPair (_pairs : List (Col × Col)) (o : Col → Bool) (c d : Col) (j : Col) : Bool :=
  if j == c then true else if j == d then false else o j

private theorem reorientPair_valid {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs) {o : Col → Bool} (hValid : ValidPairOrient pairs o)
    {c d : Col} (hcd : partnerOf pairs c = some d) :
    ValidPairOrient pairs (reorientPair pairs o c d) := by
  obtain ⟨hdc, hdne, _, _, _, _⟩ := partnerOf_symm ep hcd
  intro x y hxy
  by_cases hxc : x = c
  · subst hxc
    rw [hcd] at hxy; cases hxy
    simp [reorientPair, hdne]
  · by_cases hxd : x = d
    · subst hxd
      rw [hdc] at hxy; cases hxy
      simp [reorientPair, hdne]
    · have hyc : y ≠ c := fun h => by
        subst h
        obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
        rw [hcd] at hyx; cases hyx
        exact hxd rfl
      have hyd : y ≠ d := fun h => by
        subst h
        obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
        rw [hdc] at hyx; cases hyx
        exact hxc rfl
      simpa [reorientPair, hxc, hxd, hyc, hyd] using hValid x y hxy

private theorem claimKind1_wMax {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (s : Kind1Heights H cols cstar bstar pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimKind1 cols cstar o col y = true) :
    wMaxKind1 H cols cstar bstar o col y = true := by
  unfold wMaxKind1
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimKind1_base cols cstar o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack] at hnb
      rw [List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimKind1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have := s.cstarBound.1
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      have hcapY : y < capOther H cols col := by
        by_cases hcapLt : capOther H cols col < H
        · have := (s.otherBound col hcs).1 hcapLt
          omega
        · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
          rw [hcapEq]
          rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
          · have := (s.otherBound col hcs).2; omega
          · exact hFree
      by_cases hodd : (cols col).length % 2 = 1
      · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
        simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
        simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
        have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
        rw [hst]
        exact ⟨by omega, hcapY, hWhite⟩
      · have hev : (cols col).length % 2 = 0 := by omega
        have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hyEq : y = (cols col).length
        · subst hyEq
          simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
          exact Or.inl ⟨rfl, hWhite⟩
        · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
          simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          right
          unfold baseWOther
          rw [decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
          rw [hst]
          exact ⟨by omega, hcapY, hWhite⟩

private theorem bMaxKind1_is_black {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool} {c : Col} {y : Nat}
    (hb : bMaxKind1 H cols cstar bstar o c y = true) :
    claimKind1 cols cstar o c y = false := by
  unfold bMaxKind1 at hb
  rcases Bool.or_eq_true_iff.mp hb with hBase | hAbove
  · have hlt := cellIsBlack_lt hBase
    rw [claimKind1_base cols cstar o c y hlt, hBase]
    rfl
  · unfold claimKind1
    by_cases hcs : c = cstar
    · subst c
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hAbove
      have hge : ¬ y < (cols cstar).length := by omega
      simp [hge, show ¬ y % 2 = 0 by omega]
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hAbove ⊢
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseBOther, decide_eq_true_eq] at hAbove
        have hst : startRow cols c = (cols c).length := by simp [startRow, hodd]
        rw [hst] at hAbove
        have hge : ¬ y < (cols c).length := by omega
        have hnotEv : ((cols c).length % 2 == 0) = false := by simp; omega
        simp [hge, hnotEv, show ¬ y % 2 = 1 by omega]
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hAbove
        rcases hAbove with ⟨rfl, hof⟩ | hB
        · have hev : (cols c).length % 2 = 0 := by omega
          simp [hev, hof]
        · unfold baseBOther at hB
          rw [decide_eq_true_eq] at hB
          have hst : startRow cols c = (cols c).length + 1 := by simp [startRow, hnotOdd]
          rw [hst] at hB
          have hge : ¬ y < (cols c).length := by omega
          have hne : (y == (cols c).length) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [hge, hne, show ¬ y % 2 = 1 by omega]

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init bound : Nat)
    (hInit : init ≤ bound) (hAll : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons a rest ih =>
    apply ih (max init (f a))
    · have ha := hAll a (by simp)
      omega
    · intro x hx
      exact hAll x (by simp [hx])

private theorem timingMinH_le_t {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (ep : EvenPairing cols cstar pairs)
    (s : Kind1Heights H cols cstar bstar pairs t)
    {a : Line} {baseY : Nat} {last : Fin 4}
    (hUpper : ∀ j : Fin 4, baseY + a.dy j ≤ t (a.col j))
    (hEarlier : ∀ j : Fin 4, j ≠ last → baseY + a.dy j < t (a.col j))
    (hWhite : ∀ j : Fin 4, claimKind1 cols cstar o (a.col j) (baseY + a.dy j) = true) :
    ∀ c : Col, timingMinH cols pairs a baseY last c ≤ t c := by
  have hRaw : ∀ c : Col, rawMinH cols pairs a baseY last c ≤ t c := by
    intro c
    apply foldl_max_le _ _ _ _ (s.extendsBase c)
    intro j _
    unfold slotContrib
    dsimp only
    let cj := a.col j
    let rj := baseY + a.dy j
    change (if rj < (cols cj).length then 0
      else if j == last then if c == cj then rj else 0
      else if (partnerOf pairs cj).isSome && rj == (cols cj).length then
        if c == cj || partnerOf pairs cj == some c then (cols c).length + 1 else 0
      else if c == cj then rj + 2 else 0) ≤ t c
    by_cases hlt : rj < (cols cj).length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hjl : j = last
      · simp only [hjl, beq_self_eq_true, ↓reduceIte]
        by_cases hccj : c = cj
        · subst c
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hUpper j
        · simp [hccj]
      · have hjlf : (j == last) = false := beq_eq_false_iff_ne.mpr hjl
        simp only [hjlf, Bool.false_eq_true, ↓reduceIte]
        have hjLtT : rj < t cj := hEarlier j hjl
        by_cases hCross : (partnerOf pairs cj).isSome = true ∧ rj = (cols cj).length
        · have hCrossB : ((partnerOf pairs cj).isSome && (rj == (cols cj).length)) = true := by
            simp [hCross.1, hCross.2]
          simp only [hCrossB, ↓reduceIte]
          by_cases hcHit : (c == cj) = true ∨ partnerOf pairs cj = some c
          · have hHitB : ((c == cj) || (partnerOf pairs cj == some c)) = true := by
              rcases hcHit with h1 | h2
              · simp [h1]
              · simp [h2]
            simp only [hHitB, ↓reduceIte]
            rcases hcHit with h1 | h2
            · have hccj : c = cj := beq_iff_eq.mp h1
              subst c
              omega
            · have hSync := s.crossSync cj c h2
              have hlt1 : (cols cj).length < t cj := by omega
              have hlt2 : (cols c).length < t c := hSync.mp hlt1
              omega
          · have hHitF : ((c == cj) || (partnerOf pairs cj == some c)) = false := by
              cases h1 : (c == cj) <;> cases h2 : (partnerOf pairs cj == some c) <;> simp_all
            simp [hHitF]
        · have hCrossF : ((partnerOf pairs cj).isSome && (rj == (cols cj).length)) = false := by
            cases h1 : (partnerOf pairs cj).isSome <;> cases h2 : (rj == (cols cj).length) <;> simp_all
          simp only [hCrossF, Bool.false_eq_true, ↓reduceIte]
          by_cases hccj : c = cj
          · subst c
            simp only [beq_self_eq_true, ↓reduceIte]
            have hwj : claimKind1 cols cstar o cj rj = true := hWhite j
            unfold claimKind1 at hwj
            rw [dite_eq_right hlt] at hwj
            by_cases hcs : cj = cstar
            · rw [hcs] at hwj hjLtT ⊢
              simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hwj
              have hte := s.cstarBound.2
              omega
            · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hwj
              have hNotCrossCell : ¬ ((cols cj).length % 2 = 0 ∧ rj = (cols cj).length) := by
                rintro ⟨hev, heq⟩
                obtain ⟨d, hcd, _⟩ := ep.partner_some cj hev hcs
                exact hCross ⟨by simp [hcd], heq⟩
              have hncB : (((cols cj).length % 2 == 0) && (rj == (cols cj).length)) = false := by
                cases h1 : ((cols cj).length % 2 == 0) <;> cases h2 : (rj == (cols cj).length) <;> simp_all
              simp only [hncB, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hwj
              have htOdd : t cj % 2 = 1 := by
                rcases s.otherParity cj hcs with hodd | hbase
                · exact hodd
                · omega
              omega
          · simp [hccj]
  intro c
  unfold timingMinH
  cases hp : partnerOf pairs c with
  | none => exact hRaw c
  | some pc =>
    dsimp only
    by_cases hTrig : rawMinH cols pairs a baseY last c > (cols c).length ∨
        rawMinH cols pairs a baseY last pc > (cols pc).length
    · have hTrigB : (decide (rawMinH cols pairs a baseY last c > (cols c).length) ||
          decide (rawMinH cols pairs a baseY last pc > (cols pc).length)) = true := by
        rcases hTrig with h1 | h2
        · simp [h1]
        · simp [h2]
      simp only [hTrigB, ↓reduceIte]
      have h1 := hRaw c
      have h2 := hRaw pc
      have hSync := s.crossSync c pc hp
      have hltC : (cols c).length < t c := by
        rcases hTrig with ha | hb
        · omega
        · exact hSync.mpr (by omega)
      omega
    · have hTrigF : (decide (rawMinH cols pairs a baseY last c > (cols c).length) ||
          decide (rawMinH cols pairs a baseY last pc > (cols pc).length)) = false := by
        have h1 : ¬ rawMinH cols pairs a baseY last c > (cols c).length := fun h => hTrig (Or.inl h)
        have h2 : ¬ rawMinH cols pairs a baseY last pc > (cols pc).length := fun h => hTrig (Or.inr h)
        simp [h1, h2]
      simp only [hTrigF, Bool.false_eq_true, ↓reduceIte]
      exact hRaw c

private theorem wMaxKind1_bound {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H) (hbLt : bstar < H) :
    ∀ c y, wMaxKind1 H cols cstar bstar o c y = true → y < H := by
  intro c y hw
  unfold wMaxKind1 at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseWOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

private theorem bMaxKind1_bound {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H) (hbLt : bstar < H) :
    ∀ c y, bMaxKind1 H cols cstar bstar o c y = true → y < H := by
  intro c y hb
  unfold bMaxKind1 at hb
  rcases Bool.or_eq_true_iff.mp hb with hB | hA
  · have := cellIsBlack_lt hB; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseBOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseBOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

private theorem wMaxKind1_agree {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o1 o2 : Col → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    wMaxKind1 H cols cstar bstar o1 = wMaxKind1 H cols cstar bstar o2 := by
  funext c y
  unfold wMaxKind1
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hodd : (cols c).length % 2 = 1
    · simp [hcs, hodd]
    · have hev : (cols c).length % 2 = 0 := by omega
      have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
      simp [hcs, hnotOdd, hAgree c hev hcs]

private theorem bMaxKind1_agree {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o1 o2 : Col → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    bMaxKind1 H cols cstar bstar o1 = bMaxKind1 H cols cstar bstar o2 := by
  funext c y
  unfold bMaxKind1
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hodd : (cols c).length % 2 = 1
    · simp [hcs, hodd]
    · have hev : (cols c).length % 2 = 0 := by omega
      have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
      simp [hcs, hnotOdd, hAgree c hev hcs]

private theorem white_safe_kind1 {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {allowTiming : Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs) (hbLt : bstar < H)
    (hOrients : ∀ o ∈ allPairOrients pairs,
      let wMax := wMaxKind1 H cols cstar bstar o
      let bMax := bMaxKind1 H cols cstar bstar o
      (!hasFourBounded H wMax || (allowTiming && checkTimingOrientation H cols cstar bstar pairs wMax bMax)) = true)
    {t : Rank} {o : Col → Bool} (hValid : ValidPairOrient pairs o)
    (s : Kind1Heights H cols cstar bstar pairs t)
    {c : Col} (hFree : t c < H)
    (hNoB : ¬ Four (prefixPos H t (claimKind1 cols cstar o)) false)
    (hNoW : ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true) :
    ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) true := by
  intro hFourW
  have hCap := kind1Heights_cap hbLt s
  obtain ⟨w, hCells⟩ := (four_prefix (bump_cap hCap hFree) _ _).mp hFourW
  obtain ⟨o', ho'Mem, ho'Agree⟩ := allPairOrients_covers ep hValid
  have hwEq : wMaxKind1 H cols cstar bstar o' = wMaxKind1 H cols cstar bstar o :=
    wMaxKind1_agree ho'Agree
  have hbEq : bMaxKind1 H cols cstar bstar o' = bMaxKind1 H cols cstar bstar o :=
    bMaxKind1_agree ho'Agree
  have hWCells : ∀ i : Fin 4, wMaxKind1 H cols cstar bstar o (w.col i) (w.row i) = true :=
    fun i => claimKind1_wMax s hFree (hCells i).1 (hCells i).2
  have hWFour : hasFourBounded H (wMaxKind1 H cols cstar bstar o') = true := by
    rw [hasFourBounded_iff (wMaxKind1_bound hOdd hFit hbLt), hasFour_window, hwEq]
    exact ⟨w, hWCells⟩
  have hCheck := hOrients o' ho'Mem
  simp only [hWFour, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCheck
  have hTiming := hCheck.2
  rw [hwEq, hbEq] at hTiming
  obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
  have hBaseLt : baseY < H := by
    obtain ⟨i0, hi0⟩ := line_has_zero_dy a
    have h0 := hWCells i0
    simp only [Encoding.win_col, Encoding.win_row, hi0, Nat.add_zero] at h0
    exact wMaxKind1_bound hOdd hFit hbLt _ _ h0
  unfold checkTimingOrientation at hTiming
  simp only [List.all_eq_true, List.mem_range] at hTiming
  have hLine := hTiming baseY hBaseLt a (Encoding.lines.mem a)
  have hCond : ∀ x ∈ (Encoding.fins 4).xs,
      wMaxKind1 H cols cstar bstar o (a.col x) (baseY + a.dy x) = true :=
    fun i _ => by simpa only [Encoding.win_col, Encoding.win_row] using hWCells i
  rw [ite_eq_left hCond] at hLine
  -- Find the newly placed cell `last`
  have hLastEx : ∃ last : Fin 4, a.col last = c ∧ baseY + a.dy last = t c := by
    apply Classical.byContradiction
    intro hNone
    apply hNoW
    apply (four_prefix hCap _ _).mpr
    refine ⟨a.win baseY, fun i => ⟨?_, (hCells i).2⟩⟩
    rcases below_bump (hCells i).1 with hOld | ⟨hCol, hRow⟩
    · exact hOld
    · simp only [Encoding.win_col, Encoding.win_row] at hCol hRow
      exact False.elim (hNone ⟨i, hCol, hCol ▸ hRow⟩)
  obtain ⟨last, hLastCol, hLastRow⟩ := hLastEx
  have hUpper : ∀ j : Fin 4, baseY + a.dy j ≤ t (a.col j) := by
    intro j
    rcases below_bump (hCells j).1 with hOld | ⟨_, hRow⟩
    · simp only [Encoding.win_col, Encoding.win_row] at hOld; omega
    · simp only [Encoding.win_col, Encoding.win_row] at hRow; omega
  have hEarlier : ∀ j : Fin 4, j ≠ last → baseY + a.dy j < t (a.col j) := by
    intro j hj
    rcases below_bump (hCells j).1 with hOld | ⟨hCol, hRow⟩
    · simpa only [Encoding.win_col, Encoding.win_row] using hOld
    · simp only [Encoding.win_col, Encoding.win_row] at hCol hRow
      exact False.elim (hj (window_injective (a.win baseY)
        (by simp [hCol, hLastCol]) (by simp [hRow, hCol, hLastRow])))
  have hLastEmpty : ¬ baseY + a.dy last < (cols (a.col last)).length := by
    rw [hLastCol, hLastRow]
    have := s.extendsBase c
    omega
  have hNotImp : timingImpossible H cols cstar bstar a baseY last = false := by
    unfold timingImpossible
    apply Bool.eq_false_iff.mpr
    intro hImp
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at hImp
    obtain ⟨j, _, ⟨hjne, _⟩, ⟨hcs, htr⟩ | ⟨⟨hncs, hcapLt⟩, htr⟩⟩ := hImp
    · have hjlt := hEarlier j hjne
      rw [hcs] at hjlt
      have := s.cstarBound.1
      omega
    · have hjlt := hEarlier j hjne
      have := (s.otherBound (a.col j) hncs).1 hcapLt
      omega
  unfold checkOneLineTiming at hLine
  have hAllLast := (Bool.and_eq_true_iff.mp hLine).2
  have hLastCheck := List.all_eq_true.mp hAllLast last ((Encoding.fins 4).mem last)
  simp only [hLastEmpty, ↓reduceIte, hNotImp, Bool.false_eq_true] at hLastCheck
  have hMinLe := timingMinH_le_t ep s hUpper hEarlier
    (fun j => by simpa only [Encoding.win_col, Encoding.win_row] using (hCells j).2)
  have hBPrefFour : hasFourProp (fun col y =>
      (decide (y < timingMinH cols pairs a baseY last col) &&
       bMaxKind1 H cols cstar bstar o col y) = true) :=
    (hasFourBounded_iff (fun col y h =>
      bMaxKind1_bound hOdd hFit hbLt col y (Bool.and_eq_true_iff.mp h).2)).mp hLastCheck
  apply hNoB
  apply (four_prefix hCap _ _).mpr
  apply (hasFour_window (fun col y => y < t col ∧ claimKind1 cols cstar o col y = false)).mp
  apply hasFour_mono _ hBPrefFour
  intro col y hy
  obtain ⟨hylt, hbmax⟩ := Bool.and_eq_true_iff.mp hy
  rw [decide_eq_true_eq] at hylt
  exact ⟨Nat.lt_of_lt_of_le hylt (hMinLe col), bMaxKind1_is_black hbmax⟩

private theorem kind1_paired_win {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {allowTiming : Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hbGe : (cols cstar).length + 1 ≤ bstar) (hbLt : bstar < H) (hbOdd : bstar % 2 = 1)
    (hbThreat : StaticBlackThreat H cols cstar bstar)
    (hOrients : ∀ o ∈ allPairOrients pairs,
      let wMax := wMaxKind1 H cols cstar bstar o
      let bMax := bMaxKind1 H cols cstar bstar o
      (!hasFourBounded H wMax || (allowTiming && checkTimingOrientation H cols cstar bstar pairs wMax bMax)) = true)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimKind1 cols cstar o)) = n →
      ValidPairOrient pairs o →
      Kind1Heights H cols cstar bstar pairs t →
      ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true →
      BWin true (prefixPos H t (claimKind1 cols cstar o)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimKind1 cols cstar o)) false
    · exact .terminal hB hNoW
    have hFreeCstar : Free (prefixPos H t (claimKind1 cols cstar o)) cstar := by
      change t cstar + 1 ≤ H
      have := s.cstarBound.1
      omega
    have hLive : Live (prefixPos H t (claimKind1 cols cstar o)) :=
      ⟨hB, hNoW, cstar, hFreeCstar⟩
    apply BWin.white hLive
    intro c hFree
    have hRoom : t c < H := hFree
    -- Case split on whether `c` is an untouched cross-pair column
    by_cases hCross : c ≠ cstar ∧ (cols c).length % 2 = 0 ∧ t c = (cols c).length
    · obtain ⟨hcs, hcev, hct⟩ := hCross
      obtain ⟨d, hcd, hdc, hdne, hdneC, hdev⟩ := ep.partner_some c hcev hcs
      have hdt : t d = (cols d).length := by
        have h1 := s.extendsBase d
        have hSync := s.crossSync c d hcd
        omega
      let o' := reorientPair pairs o c d
      have hValid' : ValidPairOrient pairs o' := reorientPair_valid ep hValid hcd
      have hSame : prefixPos H t (claimKind1 cols cstar o) =
          prefixPos H t (claimKind1 cols cstar o') := by
        apply prefix_congr
        intro j y hy
        by_cases hjc : j = c
        · subst hjc; rw [hct] at hy
          rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
        · by_cases hjd : j = d
          · subst hjd; rw [hdt] at hy
            rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
          · simp [claimKind1, o', reorientPair, hjc, hjd]
      rw [hSame] at hB hNoW hn ⊢
      have hWCell : claimKind1 cols cstar o' c (t c) = true := by
        simp [claimKind1, hct, hcs, hcev, o', reorientPair]
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o')) c true =
          prefixPos H (bump t c) (claimKind1 cols cstar o') := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 : ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) true :=
        white_safe_kind1 hOdd hFit ep hbLt hOrients hValid' s hRoom hB hNoW
      by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) false
      · exact .terminal hB1 hNoW1
      have hDfree : bump t c d < H := by
        simp only [bump, hdne, ↓reduceIte, hdt]
        have := hFit d; omega
      have hLive1 : Live (prefixPos H (bump t c) (claimKind1 cols cstar o')) :=
        ⟨hB1, hNoW1, d, hDfree⟩
      apply BWin.black hLive1 d hDfree
      have hBCell : claimKind1 cols cstar o' d (bump t c d) = false := by
        simp [bump, hdne, claimKind1, hdt, hdneC, hdev, o', reorientPair]
      have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o')) d false =
          prefixPos H (bump (bump t c) d) (claimKind1 cols cstar o') := prefix_play hBCell
      rw [hMoveB]
      have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) d) (claimKind1 cols cstar o')) true := by
        rw [← hMoveB]
        exact no_four_other_of_play (x := false) hNoW1
      have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t c) d) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hjc : j = c
          · subst hjc; simp [bump, hdne.symm, hct]
          · by_cases hjd : j = d
            · subst hjd; simp [bump, hdne, hdt]
            · simp [bump, hjc, hjd, s.extendsBase j]
        · have hcs1 : cstar ≠ c := Ne.symm hcs
          have hcs2 : cstar ≠ d := Ne.symm hdneC
          simpa [bump, hcs1, hcs2] using s.cstarBound
        · intro j hjcs
          by_cases hjc : j = c
          · subst j
            simp only [bump, hdne.symm, ↓reduceIte, hct]
            refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
            have hspec := capOther_lt_spec hcapLt
            have hst : startRow cols c = (cols c).length + 1 := by
              unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
            omega
          · by_cases hjd : j = d
            · subst j
              simp only [bump, hdne, ↓reduceIte, hdt]
              refine ⟨fun hcapLt => ?_, by have := hFit d; omega⟩
              have hspec := capOther_lt_spec hcapLt
              have hst : startRow cols d = (cols d).length + 1 := by
                unfold startRow; simp [show ¬ (cols d).length % 2 = 1 by omega]
              omega
            · simpa [bump, hjc, hjd] using s.otherBound j hjcs
        · intro j hjcs
          by_cases hjc : j = c
          · subst hjc; left; simp [bump, hdne.symm, hct]; omega
          · by_cases hjd : j = d
            · subst hjd; left; simp [bump, hdne, hdt]; omega
            · simpa [bump, hjc, hjd] using s.otherParity j hjcs
        · intro x y hxy
          by_cases hxc : x = c
          · subst hxc; rw [hcd] at hxy; cases hxy
            simp [bump, hdne, hdne.symm, hct, hdt]
          · by_cases hxd : x = d
            · subst hxd; rw [hdc] at hxy; cases hxy
              simp [bump, hdne, hdne.symm, hct, hdt]
            · have hyc : y ≠ c := fun h => by
                subst h; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                rw [hcd] at hyx; cases hyx; exact hxd rfl
              have hyd : y ≠ d := fun h => by
                subst h; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                rw [hdc] at hyx; cases hyx; exact hxc rfl
              simpa [bump, hxc, hxd, hyc, hyd] using s.crossSync x y hxy
      have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o')) hFree true
      have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o')) hDfree false
      rw [hMoveW] at hDropW
      rw [hMoveB] at hDropB
      exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
    · -- Non-cross move: either `c = cstar` or vertical ClaimOdd column `c ≠ cstar`
      have hWCell : claimKind1 cols cstar o c (t c) = true := by
        unfold claimKind1
        have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
        rw [dite_eq_right hge]
        by_cases hcs : c = cstar
        · subst hcs; simp [s.cstarBound.2]
        · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
          have hnc : ¬ ((cols c).length % 2 = 0 ∧ t c = (cols c).length) :=
            fun h => hCross ⟨hcs, h.1, h.2⟩
          have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
            cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
          simp only [hncB, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          rcases s.otherParity c hcs with hodd | hbase
          · exact hodd
          · omega
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) c true =
          prefixPos H (bump t c) (claimKind1 cols cstar o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 : ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) true :=
        white_safe_kind1 hOdd hFit ep hbLt hOrients hValid s hRoom hB hNoW
      have hCap1 := bump_cap (kind1Heights_cap hbLt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
        by_cases hj : j = c
        · subst j; simp [bump]; have := s.extendsBase c; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hcs : c = cstar
      · -- Column `cstar`
        subst c
        by_cases hTrig : t cstar + 1 = bstar
        · exact bwin_of_staticThreat (c := cstar) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig] using hbThreat) hNoW1
        · -- Non-trigger move in `cstar`: Black replies at `t cstar + 1`
          have htcLt : t cstar + 2 < bstar := by
            have := s.cstarBound.1; have := s.cstarBound.2; omega
          have hFreeB : bump t cstar cstar < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, cstar, hFreeB⟩ cstar hFreeB
          have hBCell : claimKind1 cols cstar o cstar (bump t cstar cstar) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t cstar + 1 < (cols cstar).length := by have := s.extendsBase cstar; omega
            have hodd1 : ¬ (t cstar + 1) % 2 = 0 := by have := s.cstarBound.2; omega
            simp [hge, hodd1]
          have hMoveB : play (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) cstar false =
              prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t cstar) cstar) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hj : j = cstar
              · subst j; simp [bump]; have := s.extendsBase cstar; omega
              · simp [bump, hj, s.extendsBase j]
            · simp only [bump, ↓reduceIte]; exact ⟨htcLt, by have := s.cstarBound.2; omega⟩
            · intro j hj; simpa [bump, hj] using s.otherBound j hj
            · intro j hj; simpa [bump, hj] using s.otherParity j hj
            · intro x y hxy
              obtain ⟨_, _, _, _, hxne, _⟩ := partnerOf_symm ep hxy
              obtain ⟨_, _, hyne, _, _, _⟩ := partnerOf_symm ep hxy
              simpa [bump, hxne, hyne] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t cstar) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW
          rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
      · -- Column `c ≠ cstar` (vertical ClaimOdd pair)
        have htcOdd : t c % 2 = 1 := by
          rcases s.otherParity c hcs with hodd | hbase
          · exact hodd
          · by_cases hev : (cols c).length % 2 = 0
            · exact False.elim (hCross ⟨hcs, hev, hbase⟩)
            · omega
        by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
        · have hspec := capOther_lt_spec hTrig.1
          exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
        · -- Non-trigger move in `c ≠ cstar`: Black replies at `t c + 1` (even)
          have hFreeB : bump t c c < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
          have hBCell : claimKind1 cols cstar o c (bump t c c) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
            have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
            have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
            simp [hge, hcs, hneBase, hev1]
          have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o)) c false =
              prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t c) c) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hj : j = c
              · subst j; simp [bump]; have := s.extendsBase c; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hcs] using s.cstarBound
            · intro j hjcs
              by_cases hj : j = c
              · subst j
                simp only [bump, ↓reduceIte]
                refine ⟨fun hcapLt => ?_, by omega⟩
                have hcapEv := (capOther_lt_spec hcapLt).2.1
                have htcLtCap := (s.otherBound c hcs).1 hcapLt
                have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                omega
              · simpa [bump, hj] using s.otherBound j hjcs
            · intro j hjcs
              by_cases hj : j = c
              · subst j; left; simp [bump]; omega
              · simpa [bump, hj] using s.otherParity j hjcs
            · intro x y hxy
              by_cases hxc : x = c
              · subst x
                obtain ⟨_, _, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                have hyne : y ≠ c := (partnerOf_symm ep hxy).2.1
                have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                  show (cols c).length < t c + 1 + 1 by omega]
              · by_cases hyc : y = c
                · subst y
                  obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · simpa [bump, hxc, hyc] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW
          rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2

-- ============================================================================
-- 5. Unified Kind 2A & Kind 2B Soundness (StackedOddCol)
-- ============================================================================

private def claimPhase1 (cols : Col → List Bool) (cstar d : Col) (sRow : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) : Bool :=
  if hy : y < (cols c).length then !((cols c)[y]'hy)
  else if c == cstar then decide (y % 2 = 0)
  else if c == d then
    if y < sRow then decide (y % 2 = 1)
    else if y == sRow then false
    else decide (y % 2 = 0)
  else if (cols c).length % 2 == 0 && y == (cols c).length then o c
  else decide (y % 2 = 1)

private theorem claimPhase1_base (cols : Col → List Bool) (cstar d : Col) (sRow : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) (hy : y < (cols c).length) :
    claimPhase1 cols cstar d sRow o c y = !(cellIsBlack cols c y) := by
  unfold claimPhase1
  rw [dite_eq_left hy]
  unfold cellIsBlack
  rw [List.getElem?_eq_getElem hy]
  cases (cols c)[y]'hy <;> rfl

private theorem wMaxStacked_bound {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (hdBound : ∀ y, dPat y = true → y < H) :
    ∀ c y, wMaxStacked H cols cstar d o dPat c y = true → y < H := by
  intro c y hw
  unfold wMaxStacked at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      exact hA.2.1
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hcd : c = d
      · subst hcd
        simp only [beq_self_eq_true, ↓reduceIte] at hA
        exact hdBound y hA
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hodd : (cols c).length % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
          have := capOther_le H cols c; omega
        · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            baseWOther] at hA
          rcases hA with ⟨rfl, _⟩ | hB
          · have := hFit c; omega
          · have := capOther_le H cols c; omega

private theorem wMaxStacked_agree {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o1 o2 : Col → Bool} {dPat : Nat → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    wMaxStacked H cols cstar d o1 dPat = wMaxStacked H cols cstar d o2 dPat := by
  funext c y
  unfold wMaxStacked
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hcd : c = d
    · simp [hcd]
    · by_cases hodd : (cols c).length % 2 = 1
      · simp [hcs, hcd, hodd]
      · have hev : (cols c).length % 2 = 0 := by omega
        have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp [hcs, hcd, hnotOdd, hAgree c hev hcs]

private structure Phase1Heights (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (dCap1 sRow : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarFull : t cstar = H
  dBound : sRow + 1 ≤ t d ∧ t d < dCap1 ∧ t d % 2 = 0
  otherBound : ∀ c, c ≠ cstar → c ≠ d → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → c ≠ d → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c e, partnerOf pairs c = some e →
    ((cols c).length < t c ↔ (cols e).length < t e)

private theorem phase1Heights_cap {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hdCap1Lt : dCap1 < H) (s : Phase1Heights H cols cstar d dCap1 sRow pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hcs : c = cstar
  · subst c; rw [s.cstarFull]; exact Nat.le_refl _
  · by_cases hcd : c = d
    · subst c; have := s.dBound.2.1; omega
    · exact (s.otherBound c hcs hcd).2

private theorem claimPhase1_wMax {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (s : Phase1Heights H cols cstar d dCap1 sRow pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimPhase1 cols cstar d sRow o col y = true) :
    wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow) col y = true := by
  unfold wMaxStacked
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimPhase1_base cols cstar d sRow o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack, List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimPhase1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have hyLtH : y < H := by
        rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
        · rw [s.cstarFull] at h1; exact h1
        · exact hFree
      exact ⟨by omega, hyLtH, hWhite⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      by_cases hcd : col = d
      · subst hcd
        simp only [beq_self_eq_true, ↓reduceIte] at hWhite ⊢
        unfold dPatPhase1
        rw [decide_eq_true_eq]
        have hyLtCap : y < dCap1 := by have := s.dBound.2.1; omega
        by_cases hys : y < sRow
        · simp only [hys, ↓reduceIte, decide_eq_true_eq] at hWhite
          exact Or.inl ⟨by omega, hys, hWhite⟩
        · by_cases hyeq : y = sRow
          · simp [hyeq] at hWhite
          · simp only [hys, beq_eq_false_iff_ne.mpr hyeq, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hWhite
            exact Or.inr ⟨by omega, hyLtCap, hWhite⟩
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
        have hcapY : y < capOther H cols col := by
          by_cases hcapLt : capOther H cols col < H
          · have := (s.otherBound col hcs hcd).1 hcapLt; omega
          · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
            rw [hcapEq]
            rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
            · have := (s.otherBound col hcs hcd).2; omega
            · exact hFree
        by_cases hodd : (cols col).length % 2 = 1
        · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
          simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
          rw [hst]; exact ⟨by omega, hcapY, hWhite⟩
        · have hev : (cols col).length % 2 = 0 := by omega
          have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          by_cases hyEq : y = (cols col).length
          · subst hyEq
            simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
            exact Or.inl ⟨rfl, hWhite⟩
          · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
            simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
            right
            unfold baseWOther; rw [decide_eq_true_eq]
            have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
            rw [hst]; exact ⟨by omega, hcapY, hWhite⟩

private theorem phase1_win {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hdOdd : (cols d).length % 2 = 1) (hdCap1Lt : dCap1 < H) (hdCap1Odd : dCap1 % 2 = 1)
    (hsRowLt : sRow < dCap1)
    (hdThreat1 : StaticBlackThreat H cols d dCap1)
    (hNoW4 : ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow)) = false)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimPhase1 cols cstar d sRow o)) = n →
      ValidPairOrient pairs o →
      Phase1Heights H cols cstar d dCap1 sRow pairs t →
      ¬ Four (prefixPos H t (claimPhase1 cols cstar d sRow o)) true →
      BWin true (prefixPos H t (claimPhase1 cols cstar d sRow o)) := by
  have hdNeCstar : d ≠ cstar := fun h => by subst h; have := ep.cstarEven; omega
  have hdPatBound : ∀ y, dPatPhase1 (cols d).length dCap1 sRow y = true → y < H := by
    intro y hy
    unfold dPatPhase1 at hy
    rw [decide_eq_true_eq] at hy
    rcases hy with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · omega
    · omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimPhase1 cols cstar d sRow o)) false
    · exact .terminal hB hNoW
    have hFreeD : Free (prefixPos H t (claimPhase1 cols cstar d sRow o)) d := by
      change t d + 1 ≤ H; have := s.dBound.2.1; omega
    apply BWin.white ⟨hB, hNoW, d, hFreeD⟩
    intro c hFree
    have hRoom : t c < H := hFree
    have hNeCstar : c ≠ cstar := fun h => by subst c; rw [s.cstarFull] at hRoom; omega
    have whiteSafe (o' : Col → Bool) (hVal' : ValidPairOrient pairs o')
        (hNoW' : ¬ Four (prefixPos H t (claimPhase1 cols cstar d sRow o')) true) :
        ¬ Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) true := by
      intro hFourW
      obtain ⟨w, hCells⟩ := (four_prefix (bump_cap (phase1Heights_cap hdCap1Lt s) hRoom) _ _).mp hFourW
      obtain ⟨o'', ho''Mem, ho''Agree⟩ := allPairOrients_covers ep hVal'
      have hwEq := wMaxStacked_agree (H := H) (d := d) (dPat := dPatPhase1 (cols d).length dCap1 sRow) ho''Agree
      have hFourM : hasFourBounded H (wMaxStacked H cols cstar d o'' (dPatPhase1 (cols d).length dCap1 sRow)) = true := by
        rw [hasFourBounded_iff (wMaxStacked_bound hOdd hFit hdPatBound), hasFour_window, hwEq]
        exact ⟨w, fun i => claimPhase1_wMax s hRoom (hCells i).1 (hCells i).2⟩
      rw [hNoW4 o'' ho''Mem] at hFourM; cases hFourM
    by_cases hcd : c = d
    · -- Move in column `d`
      subst c
      have hWCell : claimPhase1 cols cstar d sRow o d (t d) = true := by
        have hge : ¬ t d < (cols d).length := by have := s.extendsBase d; omega
        have hgtS : ¬ t d < sRow := by have := s.dBound.1; omega
        have hneS : (t d == sRow) = false := beq_eq_false_iff_ne.mpr (by have := s.dBound.1; omega)
        simp [claimPhase1, hge, hNeCstar, hgtS, hneS, s.dBound.2.2]
      have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o)) d true =
          prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 := whiteSafe o hValid hNoW
      have hCap1 := bump_cap (phase1Heights_cap hdCap1Lt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t d j := fun j => by
        by_cases hj : j = d
        · subst j; simp [bump]; have := s.extendsBase d; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hTrig : t d + 1 = dCap1
      · exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimPhase1_base cols cstar d sRow o)
          (by simpa [bump, hTrig] using hdThreat1) hNoW1
      · have htdLt : t d + 2 < dCap1 := by have := s.dBound.2.1; have := s.dBound.2.2; omega
        have hFreeB : bump t d d < H := by simp [bump]; omega
        by_cases hB1 : Four (prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) false
        · exact .terminal hB1 hNoW1
        apply BWin.black ⟨hB1, hNoW1, d, hFreeB⟩ d hFreeB
        have hBCell : claimPhase1 cols cstar d sRow o d (bump t d d) = false := by
          simp only [bump, ↓reduceIte, claimPhase1]
          have hge : ¬ t d + 1 < (cols d).length := by have := s.extendsBase d; omega
          have hgtS : ¬ t d + 1 < sRow := by have := s.dBound.1; omega
          have hneS : (t d + 1 == sRow) = false := beq_eq_false_iff_ne.mpr (by have := s.dBound.1; omega)
          have hodd1 : ¬ (t d + 1) % 2 = 0 := by have := s.dBound.2.2; omega
          simp [hge, hNeCstar, hgtS, hneS, hodd1]
        have hMoveB : play (prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) d false =
            prefixPos H (bump (bump t d) d) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t d) d) (claimPhase1 cols cstar d sRow o)) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t d) d) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; by_cases hj : j = d
            · subst j; simp [bump]; have := s.extendsBase d; omega
            · simp [bump, hj, s.extendsBase j]
          · simpa [bump, Ne.symm hNeCstar] using s.cstarFull
          · simp only [bump, ↓reduceIte]
            exact ⟨by have := s.dBound.1; omega, htdLt, by have := s.dBound.2.2; omega⟩
          · intro j hjcs hjd; simpa [bump, hjd] using s.otherBound j hjcs hjd
          · intro j hjcs hjd; simpa [bump, hjd] using s.otherParity j hjcs hjd
          · intro x y hxy
            obtain ⟨_, _, _, hyev, _, hxev⟩ := partnerOf_symm ep hxy
            have hxd : x ≠ d := fun h => by subst h; omega
            have hyd : y ≠ d := fun h => by subst h; omega
            simpa [bump, hxd, hyd] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o)) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) hFreeB false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
    · -- Move in column `c ∉ {cstar, d}`
      by_cases hCross : (cols c).length % 2 = 0 ∧ t c = (cols c).length
      · obtain ⟨hcev, hct⟩ := hCross
        obtain ⟨e, hce, hec, hene, heneC, heev⟩ := ep.partner_some c hcev hNeCstar
        have hed : e ≠ d := fun h => by subst h; omega
        have het : t e = (cols e).length := by
          have h1 := s.extendsBase e
          have hSync := s.crossSync c e hce
          omega
        let o' := reorientPair pairs o c e
        have hValid' := reorientPair_valid ep hValid hce
        have hSame : prefixPos H t (claimPhase1 cols cstar d sRow o) =
            prefixPos H t (claimPhase1 cols cstar d sRow o') := by
          apply prefix_congr
          intro j y hy
          by_cases hjc : j = c
          · subst hjc; rw [hct] at hy
            rw [claimPhase1_base _ _ _ _ _ _ _ hy, claimPhase1_base _ _ _ _ _ _ _ hy]
          · by_cases hje : j = e
            · subst hje; rw [het] at hy
              rw [claimPhase1_base _ _ _ _ _ _ _ hy, claimPhase1_base _ _ _ _ _ _ _ hy]
            · simp [claimPhase1, o', reorientPair, hjc, hje]
        rw [hSame] at hB hNoW hn ⊢
        have hWCell : claimPhase1 cols cstar d sRow o' c (t c) = true := by
          simp [claimPhase1, hct, hNeCstar, hcd, hcev, o', reorientPair]
        have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o')) c true =
            prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o') := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o' hValid' hNoW
        by_cases hB1 : Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) false
        · exact .terminal hB1 hNoW1
        have hEfree : bump t c e < H := by simp only [bump, hene, ↓reduceIte, het]; have := hFit e; omega
        apply BWin.black ⟨hB1, hNoW1, e, hEfree⟩ e hEfree
        have hBCell : claimPhase1 cols cstar d sRow o' e (bump t c e) = false := by
          simp [bump, hene, claimPhase1, het, heneC, hed, heev, o', reorientPair]
        have hMoveB : play (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) e false =
            prefixPos H (bump (bump t c) e) (claimPhase1 cols cstar d sRow o') := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) e) (claimPhase1 cols cstar d sRow o')) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t c) e) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            by_cases hjc : j = c
            · subst hjc; simp [bump, hene.symm, hct]
            · by_cases hje : j = e
              · subst hje; simp [bump, hene, het]
              · simp [bump, hjc, hje, s.extendsBase j]
          · simpa [bump, Ne.symm hNeCstar, Ne.symm heneC] using s.cstarFull
          · simpa [bump, Ne.symm hcd, Ne.symm hed] using s.dBound
          · intro j hjcs hjd
            by_cases hjc : j = c
            · subst j
              simp only [bump, hene.symm, ↓reduceIte, hct]
              refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
              have hspec := capOther_lt_spec hcapLt
              have hst : startRow cols c = (cols c).length + 1 := by
                unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
              omega
            · by_cases hje : j = e
              · subst j
                simp only [bump, hene, ↓reduceIte, het]
                refine ⟨fun hcapLt => ?_, by have := hFit e; omega⟩
                have hspec := capOther_lt_spec hcapLt
                have hst : startRow cols e = (cols e).length + 1 := by
                  unfold startRow; simp [show ¬ (cols e).length % 2 = 1 by omega]
                omega
              · simpa [bump, hjc, hje] using s.otherBound j hjcs hjd
          · intro j hjcs hjd
            by_cases hjc : j = c
            · subst j; left; simp [bump, hene.symm, hct]; omega
            · by_cases hje : j = e
              · subst j; left; simp [bump, hene, het]; omega
              · simpa [bump, hjc, hje] using s.otherParity j hjcs hjd
          · intro x y hxy
            by_cases hxc : x = c
            · subst x; rw [hce] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
            · by_cases hxe : x = e
              · subst x; rw [hec] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
              · have hyc : y ≠ c := fun h => by
                  subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                  rw [hce] at hyx; cases hyx; exact hxe rfl
                have hye : y ≠ e := fun h => by
                  subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                  rw [hec] at hyx; cases hyx; exact hxc rfl
                simpa [bump, hxc, hxe, hyc, hye] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o')) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) hEfree false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
      · -- Vertical ClaimOdd column `c ∉ {cstar, d}`
        have htcOdd : t c % 2 = 1 := by
          rcases s.otherParity c hNeCstar hcd with hodd | hbase
          · exact hodd
          · by_cases hev : (cols c).length % 2 = 0
            · exact False.elim (hCross ⟨hev, hbase⟩)
            · omega
        have hWCell : claimPhase1 cols cstar d sRow o c (t c) = true := by
          have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
          have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
            cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
          simp [claimPhase1, hge, hNeCstar, hcd, hncB, htcOdd]
        have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o)) c true =
            prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o) := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o hValid hNoW
        have hCap1 := bump_cap (phase1Heights_cap hdCap1Lt s) hRoom
        have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
          by_cases hj : j = c
          · subst j; simp [bump]; have := s.extendsBase c; omega
          · simp [bump, hj, s.extendsBase j]
        by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
        · have hspec := capOther_lt_spec hTrig.1
          exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimPhase1_base cols cstar d sRow o)
            (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
        · have hFreeB : bump t c c < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
          have hBCell : claimPhase1 cols cstar d sRow o c (bump t c c) = false := by
            simp only [bump, ↓reduceIte, claimPhase1]
            have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
            have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
            have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
            simp [hge, hNeCstar, hcd, hneBase, hev1]
          have hMoveB : play (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) c false =
              prefixPos H (bump (bump t c) c) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimPhase1 cols cstar d sRow o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t c) c) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; by_cases hj : j = c
              · subst j; simp [bump]; have := s.extendsBase c; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hNeCstar] using s.cstarFull
            · simpa [bump, Ne.symm hcd] using s.dBound
            · intro j hjcs hjd
              by_cases hj : j = c
              · subst j
                simp only [bump, ↓reduceIte]
                refine ⟨fun hcapLt => ?_, by omega⟩
                have hcapEv := (capOther_lt_spec hcapLt).2.1
                have htcLtCap := (s.otherBound c hNeCstar hcd).1 hcapLt
                have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                omega
              · simpa [bump, hj] using s.otherBound j hjcs hjd
            · intro j hjcs hjd
              by_cases hj : j = c
              · subst j; left; simp [bump]; omega
              · simpa [bump, hj] using s.otherParity j hjcs hjd
            · intro x y hxy
              by_cases hxc : x = c
              · subst x
                obtain ⟨_, hyne, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                  show (cols c).length < t c + 1 + 1 by omega]
              · by_cases hyc : y = c
                · subst y
                  obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · simpa [bump, hxc, hyc] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) hFreeB false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2

private structure Phase0Heights (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (dCap0 : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarBound : t cstar < H ∧ t cstar % 2 = 0
  dBound : t d < dCap0 ∧ t d % 2 = 1
  otherBound : ∀ c, c ≠ cstar → c ≠ d → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → c ≠ d → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c e, partnerOf pairs c = some e →
    ((cols c).length < t c ↔ (cols e).length < t e)

private theorem phase0Heights_cap {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hdCap0Lt : dCap0 < H) (s : Phase0Heights H cols cstar d dCap0 pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hcs : c = cstar
  · subst hcs; have := s.cstarBound.1; omega
  · by_cases hcd : c = d
    · subst hcd; have := s.dBound.1; omega
    · exact (s.otherBound c hcs hcd).2

private theorem claimKind1_wMax_phase0 {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (hdOdd : (cols d).length % 2 = 1)
    (s : Phase0Heights H cols cstar d dCap0 pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimKind1 cols cstar o col y = true) :
    wMaxStacked H cols cstar d o (dPatPhase0 (cols d).length dCap0) col y = true := by
  unfold wMaxStacked
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimKind1_base cols cstar o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack, List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimKind1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have := s.cstarBound.1
      exact ⟨by omega, by omega, hWhite⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      by_cases hcd : col = d
      · subst col
        have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
        simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
        simp only [beq_self_eq_true, ↓reduceIte, dPatPhase0, decide_eq_true_eq]
        have := s.dBound.1
        exact ⟨by omega, by omega, hWhite⟩
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
        have hcapY : y < capOther H cols col := by
          by_cases hcapLt : capOther H cols col < H
          · have := (s.otherBound col hcs hcd).1 hcapLt; omega
          · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
            rw [hcapEq]
            rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
            · have := (s.otherBound col hcs hcd).2; omega
            · exact hFree
        by_cases hodd : (cols col).length % 2 = 1
        · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
          simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
          rw [hst]; exact ⟨by omega, hcapY, hWhite⟩
        · have hev : (cols col).length % 2 = 0 := by omega
          have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          by_cases hyEq : y = (cols col).length
          · subst hyEq
            simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
            exact Or.inl ⟨rfl, hWhite⟩
          · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
            simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
            right
            unfold baseWOther; rw [decide_eq_true_eq]
            have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
            rw [hst]; exact ⟨by omega, hcapY, hWhite⟩

private theorem stacked_phase0_win {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 dCap1 : Nat} {pairs : List (Col × Col)}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hdOdd : (cols d).length % 2 = 1)
    (hdCap0Ge : (cols d).length + 1 ≤ dCap0) (hdCap0Lt : dCap0 < H) (hdCap0Ev : dCap0 % 2 = 0)
    (hdThreat0 : StaticBlackThreat H cols d dCap0)
    (hdCap1Lt : dCap1 < H) (hdCap1Odd : dCap1 % 2 = 1)
    (hdThreat1 : StaticBlackThreat H cols d dCap1)
    (hdCapRel : dCap0 ≤ dCap1 + 1)
    (hCheck : checkStackedPatterns H cols cstar d pairs dCap0 dCap1 = true)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimKind1 cols cstar o)) = n →
      ValidPairOrient pairs o →
      Phase0Heights H cols cstar d dCap0 pairs t →
      ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true →
      BWin true (prefixPos H t (claimKind1 cols cstar o)) := by
  have hdNeCstar : d ≠ cstar := fun h => by subst h; have := ep.cstarEven; omega
  have hCheckAll := List.all_eq_true.mp hCheck
  have hNoW4_0 : ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase0 (cols d).length dCap0)) = false := by
    intro o ho
    have h1 := (Bool.and_eq_true_iff.mp (hCheckAll o ho)).1
    simpa using h1
  have hNoW4_1 : ∀ sRow, (cols d).length ≤ sRow → sRow < dCap1 → sRow % 2 = 1 →
      ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow)) = false := by
    intro sRow hs1 hs2 hs3 o ho
    have h2 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hCheckAll o ho)).2 sRow (List.mem_range.mpr hs2)
    have hcond : (decide ((cols d).length ≤ sRow) && (sRow % 2 == 1)) = true := by simp [hs1, hs3]
    simp only [hcond, ↓reduceIte, Bool.not_eq_true'] at h2
    exact h2
  have hdPat0Bound : ∀ y, dPatPhase0 (cols d).length dCap0 y = true → y < H := by
    intro y hy; unfold dPatPhase0 at hy; rw [decide_eq_true_eq] at hy; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimKind1 cols cstar o)) false
    · exact .terminal hB hNoW
    have hFreeCstar : Free (prefixPos H t (claimKind1 cols cstar o)) cstar := by
      change t cstar + 1 ≤ H; have := s.cstarBound.1; omega
    apply BWin.white ⟨hB, hNoW, cstar, hFreeCstar⟩
    intro c hFree
    have hRoom : t c < H := hFree
    have whiteSafe (o' : Col → Bool) (hVal' : ValidPairOrient pairs o') :
        ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) true := by
      intro hFourW
      obtain ⟨w, hCells⟩ := (four_prefix (bump_cap (phase0Heights_cap hdCap0Lt s) hRoom) _ _).mp hFourW
      obtain ⟨o'', ho''Mem, ho''Agree⟩ := allPairOrients_covers ep hVal'
      have hwEq := wMaxStacked_agree (H := H) (d := d) (dPat := dPatPhase0 (cols d).length dCap0) ho''Agree
      have hFourM : hasFourBounded H (wMaxStacked H cols cstar d o'' (dPatPhase0 (cols d).length dCap0)) = true := by
        rw [hasFourBounded_iff (wMaxStacked_bound hOdd hFit hdPat0Bound), hasFour_window, hwEq]
        exact ⟨w, fun i => claimKind1_wMax_phase0 hdOdd s hRoom (hCells i).1 (hCells i).2⟩
      rw [hNoW4_0 o'' ho''Mem] at hFourM; cases hFourM
    by_cases hcs : c = cstar
    · -- Move in `cstar`
      subst c
      have hWCell : claimKind1 cols cstar o cstar (t cstar) = true := by
        have hge : ¬ t cstar < (cols cstar).length := by have := s.extendsBase cstar; omega
        simp [claimKind1, hge, s.cstarBound.2]
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) cstar true =
          prefixPos H (bump t cstar) (claimKind1 cols cstar o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 := whiteSafe o hValid
      have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t cstar j := fun j => by
        by_cases hj : j = cstar
        · subst j; simp [bump]; have := s.extendsBase cstar; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hTop : t cstar + 1 = H
      · -- White hit the ceiling of `cstar`! Black SWITCHES into column `d` at `sRow = t d`!
        let sRow := t d
        have hsGe : (cols d).length ≤ sRow := s.extendsBase d
        have hsOdd : sRow % 2 = 1 := s.dBound.2
        have hsLt0 : sRow < dCap0 := s.dBound.1
        by_cases hEqCap1 : sRow = dCap1
        · -- Immediate win in column `d` at `dCap1`! (Kind 2A when `sRow = b`)
          exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hdNeCstar, show t d = dCap1 from hEqCap1] using hdThreat1) hNoW1
        · -- Switch into Phase 1(`sRow`)!
          have hsLt1 : sRow < dCap1 := by omega
          have hSame1 : prefixPos H (bump t cstar) (claimKind1 cols cstar o) =
              prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o) := by
            apply prefix_congr
            intro j y hy
            by_cases hjd : j = d
            · subst j
              simp only [bump, hdNeCstar, ↓reduceIte] at hy
              have hys : y < sRow := hy
              unfold claimKind1 claimPhase1
              by_cases hlt : y < (cols d).length
              · simp [hlt]
              · have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
                simp [hlt, hdNeCstar, hys, hnotEv]
            · simp [claimKind1, claimPhase1, hjd]
          rw [hSame1] at hNoW1 ⊢
          by_cases hB1 : Four (prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o)) false
          · exact .terminal hB1 hNoW1
          have hFreeD : bump t cstar d < H := by simp only [bump, hdNeCstar, ↓reduceIte]; omega
          apply BWin.black ⟨hB1, hNoW1, d, hFreeD⟩ d hFreeD
          have hBCell : claimPhase1 cols cstar d sRow o d (bump t cstar d) = false := by
            simp only [bump, hdNeCstar, ↓reduceIte, claimPhase1]
            have hge : ¬ t d < (cols d).length := by omega
            rw [dite_eq_right hge]
            simp [hdNeCstar, show t d = sRow from rfl]
          have hMoveB : play (prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o)) d false =
              prefixPos H (bump (bump t cstar) d) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) d) (claimPhase1 cols cstar d sRow o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hP1 : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t cstar) d) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hjd : j = d
              · subst j; simp [bump, hdNeCstar]; omega
              · by_cases hjc : j = cstar
                · subst j; simp [bump, Ne.symm hdNeCstar]; have := s.extendsBase cstar; omega
                · simp [bump, hjd, hjc, s.extendsBase j]
            · simp [bump, Ne.symm hdNeCstar, hTop]
            · simp only [bump, hdNeCstar, ↓reduceIte]
              exact ⟨Nat.le_refl _, by omega, by omega⟩
            · intro j hjcs hjd; simpa [bump, hjcs, hjd] using s.otherBound j hjcs hjd
            · intro j hjcs hjd; simpa [bump, hjcs, hjd] using s.otherParity j hjcs hjd
            · intro x y hxy
              obtain ⟨_, _, hyneC, hyev, hxneC, hxev⟩ := partnerOf_symm ep hxy
              have hxd : x ≠ d := fun h => by subst h; omega
              have hyd : y ≠ d := fun h => by subst h; omega
              simpa [bump, hxneC, hyneC, hxd, hyd] using s.crossSync x y hxy
          exact phase1_win hOdd hFit ep hdOdd hdCap1Lt hdCap1Odd hsLt1 hdThreat1
            (hNoW4_1 sRow hsGe hsLt1 hsOdd) _ _ o rfl hValid hP1 hNoW2
      · -- Non-ceiling move in `cstar`: Black replies at `t cstar + 1`
        have htcLt : t cstar + 2 < H := by have := s.cstarBound.1; have := s.cstarBound.2; omega
        have hFreeB : bump t cstar cstar < H := by simp [bump]; omega
        by_cases hB1 : Four (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) false
        · exact .terminal hB1 hNoW1
        apply BWin.black ⟨hB1, hNoW1, cstar, hFreeB⟩ cstar hFreeB
        have hBCell : claimKind1 cols cstar o cstar (bump t cstar cstar) = false := by
          simp only [bump, ↓reduceIte, claimKind1]
          have hge : ¬ t cstar + 1 < (cols cstar).length := by have := s.extendsBase cstar; omega
          have hodd1 : ¬ (t cstar + 1) % 2 = 0 := by have := s.cstarBound.2; omega
          simp [hge, hodd1]
        have hMoveB : play (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) cstar false =
            prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o) := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o)) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t cstar) cstar) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; by_cases hj : j = cstar
            · subst j; simp [bump]; have := s.extendsBase cstar; omega
            · simp [bump, hj, s.extendsBase j]
          · simp only [bump, ↓reduceIte]; exact ⟨htcLt, by have := s.cstarBound.2; omega⟩
          · simpa [bump, hdNeCstar] using s.dBound
          · intro j hjcs hjd; simpa [bump, hjcs] using s.otherBound j hjcs hjd
          · intro j hjcs hjd; simpa [bump, hjcs] using s.otherParity j hjcs hjd
          · intro x y hxy
            obtain ⟨_, _, hyneC, _, hxneC, _⟩ := partnerOf_symm ep hxy
            simpa [bump, hxneC, hyneC] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t cstar) (claimKind1 cols cstar o)) hFreeB false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
    · -- Move in column `c ≠ cstar`
      by_cases hcd : c = d
      · -- Move in column `d` (Phase 0)
        subst c
        have hWCell : claimKind1 cols cstar o d (t d) = true := by
          have hge : ¬ t d < (cols d).length := by have := s.extendsBase d; omega
          have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
          simp [claimKind1, hge, hdNeCstar, hnotEv, s.dBound.2]
        have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) d true =
            prefixPos H (bump t d) (claimKind1 cols cstar o) := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o hValid
        have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
        have hBase1 : ∀ j, (cols j).length ≤ bump t d j := fun j => by
          by_cases hj : j = d
          · subst j; simp [bump]; have := s.extendsBase d; omega
          · simp [bump, hj, s.extendsBase j]
        by_cases hTrig : t d + 1 = dCap0
        · exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig] using hdThreat0) hNoW1
        · have htdLt : t d + 2 < dCap0 := by have := s.dBound.1; have := s.dBound.2; omega
          have hFreeB : bump t d d < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t d) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, d, hFreeB⟩ d hFreeB
          have hBCell : claimKind1 cols cstar o d (bump t d d) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t d + 1 < (cols d).length := by have := s.extendsBase d; omega
            have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
            have hev1 : ¬ (t d + 1) % 2 = 1 := by have := s.dBound.2; omega
            simp [hge, hdNeCstar, hnotEv, hev1]
          have hMoveB : play (prefixPos H (bump t d) (claimKind1 cols cstar o)) d false =
              prefixPos H (bump (bump t d) d) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t d) d) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t d) d) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; by_cases hj : j = d
              · subst j; simp [bump]; have := s.extendsBase d; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hdNeCstar] using s.cstarBound
            · simp only [bump, ↓reduceIte]; exact ⟨htdLt, by have := s.dBound.2; omega⟩
            · intro j hjcs hjd; simpa [bump, hjd] using s.otherBound j hjcs hjd
            · intro j hjcs hjd; simpa [bump, hjd] using s.otherParity j hjcs hjd
            · intro x y hxy
              obtain ⟨_, _, _, hyev, _, hxev⟩ := partnerOf_symm ep hxy
              have hxd : x ≠ d := fun h => by subst h; omega
              have hyd : y ≠ d := fun h => by subst h; omega
              simpa [bump, hxd, hyd] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t d) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
      · -- Move in `c ∉ {cstar, d}`
        by_cases hCross : (cols c).length % 2 = 0 ∧ t c = (cols c).length
        · obtain ⟨hcev, hct⟩ := hCross
          obtain ⟨e, hce, hec, hene, heneC, heev⟩ := ep.partner_some c hcev hcs
          have hed : e ≠ d := fun h => by subst h; omega
          have het : t e = (cols e).length := by
            have h1 := s.extendsBase e; have hSync := s.crossSync c e hce; omega
          let o' := reorientPair pairs o c e
          have hValid' := reorientPair_valid ep hValid hce
          have hSame : prefixPos H t (claimKind1 cols cstar o) =
              prefixPos H t (claimKind1 cols cstar o') := by
            apply prefix_congr
            intro j y hy
            by_cases hjc : j = c
            · subst j; rw [hct] at hy
              rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
            · by_cases hje : j = e
              · subst j; rw [het] at hy
                rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
              · simp [claimKind1, o', reorientPair, hjc, hje]
          rw [hSame] at hB hNoW hn ⊢
          have hWCell : claimKind1 cols cstar o' c (t c) = true := by
            simp [claimKind1, hct, hcs, hcev, o', reorientPair]
          have hMoveW : play (prefixPos H t (claimKind1 cols cstar o')) c true =
              prefixPos H (bump t c) (claimKind1 cols cstar o') := prefix_play hWCell
          rw [hMoveW]
          have hNoW1 := whiteSafe o' hValid'
          by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) false
          · exact .terminal hB1 hNoW1
          have hEfree : bump t c e < H := by simp only [bump, hene, ↓reduceIte, het]; have := hFit e; omega
          apply BWin.black ⟨hB1, hNoW1, e, hEfree⟩ e hEfree
          have hBCell : claimKind1 cols cstar o' e (bump t c e) = false := by
            simp [bump, hene, claimKind1, het, heneC, heev, o', reorientPair]
          have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o')) e false =
              prefixPos H (bump (bump t c) e) (claimKind1 cols cstar o') := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) e) (claimKind1 cols cstar o')) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t c) e) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hjc : j = c
              · subst j; simp [bump, hene.symm, hct]
              · by_cases hje : j = e
                · subst j; simp [bump, hene, het]
                · simp [bump, hjc, hje, s.extendsBase j]
            · simpa [bump, Ne.symm hcs, Ne.symm heneC] using s.cstarBound
            · simpa [bump, Ne.symm hcd, Ne.symm hed] using s.dBound
            · intro j hjcs hjd
              by_cases hjc : j = c
              · subst j
                simp only [bump, hene.symm, ↓reduceIte, hct]
                refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
                have hspec := capOther_lt_spec hcapLt
                have hst : startRow cols c = (cols c).length + 1 := by
                  unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
                omega
              · by_cases hje : j = e
                · subst j
                  simp only [bump, hene, ↓reduceIte, het]
                  refine ⟨fun hcapLt => ?_, by have := hFit e; omega⟩
                  have hspec := capOther_lt_spec hcapLt
                  have hst : startRow cols e = (cols e).length + 1 := by
                    unfold startRow; simp [show ¬ (cols e).length % 2 = 1 by omega]
                  omega
                · simpa [bump, hjc, hje] using s.otherBound j hjcs hjd
            · intro j hjcs hjd
              by_cases hjc : j = c
              · subst j; left; simp [bump, hene.symm, hct]; omega
              · by_cases hje : j = e
                · subst j; left; simp [bump, hene, het]; omega
                · simpa [bump, hjc, hje] using s.otherParity j hjcs hjd
            · intro x y hxy
              by_cases hxc : x = c
              · subst x; rw [hce] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
              · by_cases hxe : x = e
                · subst x; rw [hec] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
                · have hyc : y ≠ c := fun h => by
                    subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                    rw [hce] at hyx; cases hyx; exact hxe rfl
                  have hye : y ≠ e := fun h => by
                    subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                    rw [hec] at hyx; cases hyx; exact hxc rfl
                  simpa [bump, hxc, hxe, hyc, hye] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o')) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o')) hEfree false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
        · -- Vertical ClaimOdd column `c ∉ {cstar, d}`
          have htcOdd : t c % 2 = 1 := by
            rcases s.otherParity c hcs hcd with hodd | hbase
            · exact hodd
            · by_cases hev : (cols c).length % 2 = 0
              · exact False.elim (hCross ⟨hev, hbase⟩)
              · omega
          have hWCell : claimKind1 cols cstar o c (t c) = true := by
            have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
            have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
              cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
            simp [claimKind1, hge, hcs, hncB, htcOdd]
          have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) c true =
              prefixPos H (bump t c) (claimKind1 cols cstar o) := prefix_play hWCell
          rw [hMoveW]
          have hNoW1 := whiteSafe o hValid
          have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
          have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
            by_cases hj : j = c
            · subst j; simp [bump]; have := s.extendsBase c; omega
            · simp [bump, hj, s.extendsBase j]
          by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
          · have hspec := capOther_lt_spec hTrig.1
            exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimKind1_base cols cstar o)
              (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
          · have hFreeB : bump t c c < H := by simp [bump]; omega
            by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) false
            · exact .terminal hB1 hNoW1
            apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
            have hBCell : claimKind1 cols cstar o c (bump t c c) = false := by
              simp only [bump, ↓reduceIte, claimKind1]
              have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
              have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
              have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
              simp [hge, hcs, hneBase, hev1]
            have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o)) c false =
                prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o) := prefix_play hBCell
            rw [hMoveB]
            have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o)) true := by
              rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
            have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t c) c) := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j; by_cases hj : j = c
                · subst j; simp [bump]; have := s.extendsBase c; omega
                · simp [bump, hj, s.extendsBase j]
              · simpa [bump, Ne.symm hcs] using s.cstarBound
              · simpa [bump, Ne.symm hcd] using s.dBound
              · intro j hjcs hjd
                by_cases hj : j = c
                · subst j
                  simp only [bump, ↓reduceIte]
                  refine ⟨fun hcapLt => ?_, by omega⟩
                  have hcapEv := (capOther_lt_spec hcapLt).2.1
                  have htcLtCap := (s.otherBound c hcs hcd).1 hcapLt
                  have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                  omega
                · simpa [bump, hj] using s.otherBound j hjcs hjd
              · intro j hjcs hjd
                by_cases hj : j = c
                · subst j; left; simp [bump]; omega
                · simpa [bump, hj] using s.otherParity j hjcs hjd
              · intro x y hxy
                by_cases hxc : x = c
                · subst x
                  obtain ⟨_, hyne, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · by_cases hyc : y = c
                  · subst y
                    obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                    have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                    simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                      show (cols c).length < t c + 1 + 1 by omega]
                  · simpa [bump, hxc, hyc] using s.crossSync x y hxy
            have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
            have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o)) hFreeB false
            rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
            exact ih _ (by omega) _ o rfl hValid hNextH hNoW2

-- ============================================================================
-- 6. Top-Level Soundness Theorems
-- ============================================================================

/-- Main Soundness Theorem on `(H, cols)` (needing only `¬ Four (colsToPos H cols) true`):
    If `oddPairLeafCheck H cols spec = true`, then Black forces a win at WTM (`BWin true`). -/
theorem oddPairLeafCheck_cols_sound {H : Nat} {cols : Col → List Bool} {spec : OddCertSpec}
    (hNoW : ¬ Four (colsToPos H cols) true)
    (hOk : oddPairLeafCheck H cols spec = true) :
    BWin true (colsToPos H cols) := by
  unfold oddPairLeafCheck at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨⟨hOdd, hFitAll⟩, hPairs⟩, hKind⟩ := hOk
  have hFit : ∀ c : Col, (cols c).length ≤ H := fun c => hFitAll c ((Encoding.fins 6).mem c)
  have ep := validEvenPairs_spec hPairs
  obtain ⟨o, hValid⟩ := exists_validPairOrient ep
  have hInit := claimKind1_initial H cols spec.cstar o
  rw [← hInit] at hNoW ⊢
  cases hSpecKind : spec.kind with
  | multiCap =>
    simp only [hSpecKind] at hKind
    cases hB : bstarOpt H cols spec.cstar with
    | none => simp [hB] at hKind
    | some bstar =>
      simp only [hB, List.all_eq_true] at hKind
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBArith := of_decide_eq_true hBProps.1
      have hBThreat := (isStaticBlackThreat_iff H cols spec.cstar bstar).mp hBProps.2
      have hOrients : ∀ o' ∈ allPairOrients spec.pairs,
          let wMax := wMaxKind1 H cols spec.cstar bstar o'
          let bMax := bMaxKind1 H cols spec.cstar bstar o'
          (!hasFourBounded H wMax ||
            (spec.allowTiming && checkTimingOrientation H cols spec.cstar bstar spec.pairs wMax bMax)) = true := by
        intro o' ho'
        have hk := hKind o' ho'
        by_cases hw : hasFourBounded H (wMaxKind1 H cols spec.cstar bstar o') = true
        · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
          simp [hw, hk]
        · have hwf : hasFourBounded H (wMaxKind1 H cols spec.cstar bstar o') = false :=
            Bool.eq_false_iff.mpr hw
          simp [hwf]
      exact kind1_paired_win hOdd hFit ep hBArith.1 hBSpec.1 hBArith.2 hBThreat hOrients
        _ _ o rfl hValid (kind1Heights_init ep hFit hBArith.1) hNoW
  | stacked2A =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind
    obtain ⟨⟨hdOdd, _⟩, hSt⟩ := hKind
    cases hB : stacked2AOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBProps1 := Bool.and_eq_true_iff.mp hBProps.1
      have hBArith := of_decide_eq_true hBProps1.1
      have hBThreat1 := (isStaticBlackThreat_iff H cols spec.dcol b).mp hBProps1.2
      have hBThreat0 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hInit0 : Phase0Heights H cols spec.cstar spec.dcol (b + 1) spec.pairs (fun c => (cols c).length) := by
        refine ⟨fun _ => Nat.le_refl _, ⟨by have := hFit spec.cstar; have := ep.cstarEven; omega, ep.cstarEven⟩,
          ⟨by omega, hdOdd⟩, ?_, fun _ _ _ => Or.inr rfl, fun _ _ _ => by simp⟩
        intro c _ _
        refine ⟨fun hcapLt => ?_, hFit c⟩
        have hspec := capOther_lt_spec hcapLt
        have hst := startRow_ge cols c
        omega
      exact stacked_phase0_win hOdd hFit ep hdOdd (by omega) hBThreat0.2.1 (by omega) hBThreat0
        hBSpec.1 hBArith.2 hBThreat1 (Nat.le_refl _) hSt _ _ o rfl hValid hInit0 hNoW
  | stacked2B =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind
    obtain ⟨⟨hdOdd, _⟩, hSt⟩ := hKind
    cases hB : stacked2BOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBProps1 := Bool.and_eq_true_iff.mp hBProps.1
      have hBArith := of_decide_eq_true hBProps1.1
      have hBThreat0 := (isStaticBlackThreat_iff H cols spec.dcol b).mp hBProps1.2
      have hBThreat1 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hInit0 : Phase0Heights H cols spec.cstar spec.dcol b spec.pairs (fun c => (cols c).length) := by
        refine ⟨fun _ => Nat.le_refl _, ⟨by have := hFit spec.cstar; have := ep.cstarEven; omega, ep.cstarEven⟩,
          ⟨by omega, hdOdd⟩, ?_, fun _ _ _ => Or.inr rfl, fun _ _ _ => by simp⟩
        intro c _ _
        refine ⟨fun hcapLt => ?_, hFit c⟩
        have hspec := capOther_lt_spec hcapLt
        have hst := startRow_ge cols c
        omega
      exact stacked_phase0_win hOdd hFit ep hdOdd hBArith.1 hBSpec.1 hBArith.2 hBThreat0
        hBThreat1.2.1 (by omega) hBThreat1 (by omega) hSt _ _ o rfl hValid hInit0 hNoW

/-- Exact Soundness Theorem on any live physical WTM `SW.Pos`:
    For odd height `p.h`, if `oddPairLeafCheck p.h (posToCols p) spec = true`, then `BWin true p`. -/
theorem oddPairLeafCheck_sound {p : Pos} {spec : OddCertSpec}
    (hStacks : ∀ c, Stack (p.col c))
    (hLive : Live p)
    (hOk : oddPairLeafCheck p.h (posToCols p) spec = true) :
    BWin true p := by
  have hEq := colsToPos_posToCols p hStacks
  rw [← hEq]
  exact oddPairLeafCheck_cols_sound (hEq.symm ▸ hLive.2.1) hOk

end C4W6OddWin

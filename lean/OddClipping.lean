/-
  OddClipping.lean
  Packed SW representation (`OddRep`), per-coordinate Tight Clipping (`oddTightK`) for
  all three All-Odd-Heights `OddPairLeaf` leaf classes (Kind 1 MultiCap + Timing,
  Kind 2A/2B StackedOddCol), and the kernel-computable C-cone leaf verifier
  `oddConeLeafCheck` / `oddConeLeafCheckP` covering all 3 cone classes:
    1. Frozen (`frozen spec`)
    2. Pure-Air (`pureAir spec`)
    3. Stone-Shape Maximal Chains (`stoneChains hasAir chainSpecs`)

  Exact proven per-coordinate box bound:
    `oddTightK g r = (oddUpperAt g r - oddLowerAt g r + 13) / 2`
  which satisfies:
    - `2 * oddTightK g r ≥ oddUpperAt g r - oddLowerAt g r + 12` (covers ground bounds `[-12, +8]`)
    - Global upper bound `oddTightK g r ≤ h / 2 + 6` for all valid stone cuts (`level ≥ 2`, `h ≥ 2`),
      and unconditionally `oddTightK g r ≤ h / 2 + 7` — strictly tighter than `h / 2 + 8`.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddAirMonotonicity
import TightClipping
import ShapeLattice

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)
open PairLeaf180.TightClipping

-- ============================================================================
-- 1. Packed Board Representation (`PackedCol`, `OddRep`) & Fast SW Primitives
-- ============================================================================

structure PackedCol where
  len : Nat
  black : Nat
  deriving DecidableEq, Repr

structure OddRep where
  h : Nat
  cols : Col → PackedCol

instance instDecidableEqOddRep : DecidableEq OddRep := fun a b =>
  decidable_of_iff (a.h = b.h ∧ ∀ c, a.cols c = b.cols c) (by
    constructor
    · obtain ⟨ah, ac⟩ := a
      obtain ⟨bh, bc⟩ := b
      rintro ⟨hh, hc⟩
      exact (congrArg (fun v => OddRep.mk v ac) hh).trans (congrArg (OddRep.mk bh) (funext hc))
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩)

def six {α : Type} (a b c d e f : α) (j : Col) : α :=
  match j.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def allCols (f : Col → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

def anyCols (f : Col → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4 || f 5

theorem allCols_iff {f : Col → Bool} : allCols f = true ↔ ∀ c, f c = true := by
  constructor
  · intro h c
    simp only [allCols, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    match c with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
  · intro h
    simp only [allCols, h, Bool.and_self]

theorem anyCols_iff {f : Col → Bool} : anyCols f = true ↔ ∃ c, f c = true := by
  constructor
  · intro h
    simp only [anyCols, Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨c, h⟩
    simp only [anyCols, Bool.or_eq_true]
    match c with
    | ⟨0, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    | ⟨1, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    | ⟨2, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    | ⟨3, _⟩ => exact Or.inl (Or.inl (Or.inr h))
    | ⟨4, _⟩ => exact Or.inl (Or.inr h)
    | ⟨5, _⟩ => exact Or.inr h

def lowBits (n : Nat) : Nat := 2 ^ n - 1

def bit (m y : Nat) : Bool := Nat.beq ((m >>> y) &&& 1) 1

theorem bit_eq (m y : Nat) : bit m y = m.testBit y := by
  unfold bit
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> y) with e | e <;> rw [e] <;> rfl

def bandBits (lo hi : Nat) : Nat := if lo ≤ hi then lowBits hi ^^^ lowBits lo else 0

theorem bandBits_bit (lo hi y : Nat) : (bandBits lo hi).testBit y = decide (lo ≤ y ∧ y < hi) := by
  unfold bandBits
  by_cases ord : lo ≤ hi
  · simp only [ord, ↓reduceIte, Nat.testBit_xor, lowBits, Nat.testBit_two_pow_sub_one]
    by_cases a : y < lo <;> by_cases b : y < hi <;> simp [a, b] <;> omega
  · simp only [ord, ↓reduceIte, Nat.zero_testBit]
    symm
    apply decide_eq_false
    omega

def maskRows (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let low := maskRows f n
    if f n then low ||| 2 ^ n else low

theorem maskRows_bit (f : Nat → Bool) (n y : Nat) :
    (maskRows f n).testBit y = (decide (y < n) && f y) := by
  induction n with
  | zero => simp [maskRows]
  | succ n ih =>
    simp only [maskRows]
    by_cases eq : n = y
    · subst n
      cases e : f y <;> simp [e, Nat.testBit_or, ih]
    · have lt : y < n + 1 ↔ y < n := by omega
      cases f n <;> simp [eq, Nat.testBit_or, ih, lt]

def packedAxis (s : PackedCol) : Axis where
  top := s.len + 1
  read
    | 0 => .floor
    | y + 1 => if y < s.len then .stone (!(s.black.testBit y)) else .air

@[simp] theorem packedAxis_top (s : PackedCol) : (packedAxis s).top = s.len + 1 := rfl
@[simp] theorem packedAxis_zero (s : PackedCol) : (packedAxis s).read 0 = .floor := rfl
theorem packedAxis_succ (s : PackedCol) (y : Nat) :
    (packedAxis s).read (y + 1) = if y < s.len then .stone (!(s.black.testBit y)) else .air := rfl

theorem packedAxis_stack (s : PackedCol) : Stack (packedAxis s) := by
  refine ⟨Nat.zero_lt_succ _, rfl, ?_, ?_⟩
  · intro r pos below
    cases r with
    | zero => omega
    | succ y =>
      change y + 1 < s.len + 1 at below
      exact ⟨!(s.black.testBit y), ite_eq_left (by omega)⟩
  · intro r above
    cases r with
    | zero => simp at above
    | succ y =>
      change s.len + 1 ≤ y + 1 at above
      exact ite_eq_right (by omega)

def OddRep.board (p : OddRep) : Board6 :=
  ⟨fun c => (p.cols c).len, fun c y => (p.cols c).black.testBit y⟩

def OddRep.pos (p : OddRep) : Pos :=
  ⟨p.h, fun c => packedAxis (p.cols c)⟩

def OddRep.colsList (p : OddRep) : Col → List Bool :=
  fun c => List.ofFn fun i : Fin (p.cols c).len => (p.cols c).black.testBit i.val

def OddRep.Fits (p : OddRep) : Prop :=
  ∀ c, (p.cols c).len ≤ p.h ∧ (p.cols c).black < 2 ^ (p.cols c).len

instance (p : OddRep) : Decidable p.Fits :=
  decidable_of_iff (allCols (fun c => Nat.ble (p.cols c).len p.h &&
    decide ((p.cols c).black < 2 ^ (p.cols c).len)) = true) (by
    simp only [allCols_iff, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, OddRep.Fits])

@[simp] theorem OddRep.pos_h (p : OddRep) : p.pos.h = p.h := rfl
theorem OddRep.pos_col (p : OddRep) (c : Col) : p.pos.col c = packedAxis (p.cols c) := rfl

theorem OddRep.pos_stacks (p : OddRep) : ∀ c, Stack (p.pos.col c) :=
  fun c => packedAxis_stack (p.cols c)

theorem OddRep.posToCols_eq (p : OddRep) : posToCols p.pos = p.colsList := by
  funext c
  apply List.ext_getElem
  · simp [posToCols, OddRep.colsList, OddRep.pos, packedAxis]
  · intro i h1 h2
    simp only [posToCols, OddRep.colsList, List.getElem_ofFn, OddRep.pos, packedAxis]
    have hi : i < (p.cols c).len := by simp [OddRep.colsList] at h2; exact h2
    rw [ite_eq_left hi]
    cases (p.cols c).black.testBit i <;> rfl

theorem OddRep.pos_eq_colsToPos (p : OddRep) : p.pos = colsToPos p.h p.colsList := by
  rw [← p.posToCols_eq]
  exact (colsToPos_posToCols p.pos p.pos_stacks).symm

def posToOddRep (p : Pos) : OddRep :=
  ⟨p.h, fun c =>
    let len := (p.col c).top - 1
    ⟨len, maskRows (fun y => (p.col c).read (y + 1) == .stone false) len⟩⟩

theorem posToOddRep_pos (p : Pos) (hs : ∀ c, Stack (p.col c)) :
    (posToOddRep p).pos = p := by
  refine Pos.ext rfl (funext fun c => ?_)
  have hpos := (hs c).positive
  apply Axis.ext
  · change ((p.col c).top - 1) + 1 = (p.col c).top
    omega
  · funext r
    cases r with
    | zero => exact (hs c).floor.symm
    | succ y =>
      change (if y < (p.col c).top - 1 then
        Cell.stone (!((maskRows (fun z => (p.col c).read (z + 1) == .stone false)
          ((p.col c).top - 1)).testBit y)) else Cell.air) = (p.col c).read (y + 1)
      by_cases hy : y < (p.col c).top - 1
      · rw [ite_eq_left hy, maskRows_bit]
        simp only [hy, decide_true, Bool.true_and]
        obtain ⟨x, hx⟩ := (hs c).material (y + 1) (by omega) (by omega)
        cases x <;> simp [hx]
      · rw [ite_eq_right hy]
        exact ((hs c).air (y + 1) (by omega)).symm

def mirrorOddRep (p : OddRep) : OddRep :=
  ⟨p.h, fun c => p.cols (mirrorCol c)⟩

theorem mirrorOddRep_pos (p : OddRep) : (mirrorOddRep p).pos = mirrorPos p.pos := rfl

def orientOddRep (p : OddRep) (mir : Bool) : OddRep :=
  bif mir then mirrorOddRep p else p

def oriented (p : Pos) (mir : Bool) : Pos :=
  if mir then mirrorPos p else p

theorem orientOddRep_pos (p : OddRep) (mir : Bool) :
    (orientOddRep p mir).pos = oriented p.pos mir := by
  cases mir <;> rfl

-- Bitboard 4-in-a-row check

private def lineMask (m : Col → Nat) (a : Line) : Nat :=
  let atSlot := fun i => m (a.col i) >>> a.dy i
  atSlot 0 &&& atSlot 1 &&& atSlot 2 &&& atSlot 3

private theorem line_bit (m : Col → Nat) (a : Line) (y : Nat) :
    (lineMask m a).testBit y = true ↔ ∀ i, (m (a.col i)).testBit (y + a.dy i) = true := by
  simp only [lineMask, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm _ y]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
      Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3, fun i => i.elim0⟩⟩⟩⟩
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private theorem ne_zero_bits (n : Nat) : n ≠ 0 ↔ ∃ i, n.testBit i = true := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : n.testBit i with
    | false => simp
    | true => exact False.elim (h ⟨i, e⟩)
  · rintro ⟨i, hi⟩ rfl
    simp at hi

private def verticalFour (a : Nat) : Bool :=
  (a &&& (a >>> 1) &&& (a >>> 2) &&& (a >>> 3)) != 0

private def spanFour (a b c d : Nat) : Bool :=
  ((a &&& b &&& c &&& d) != 0) ||
  ((a &&& (b >>> 1) &&& (c >>> 2) &&& (d >>> 3)) != 0) ||
  (((a >>> 3) &&& (b >>> 2) &&& (c >>> 1) &&& d) != 0)

def maskFour (m : Col → Nat) : Bool :=
  let a := m 0
  let b := m 1
  let c := m 2
  let d := m 3
  let e := m 4
  let f := m 5
  verticalFour a || verticalFour b || verticalFour c || verticalFour d || verticalFour e ||
    verticalFour f || spanFour a b c d || spanFour b c d e || spanFour c d e f

private theorem maskFour_lines (m : Col → Nat) :
    maskFour m = (Encoding.lines.xs.any fun a => lineMask m a != 0) := by
  let line (a : Line) := lineMask m a != 0
  change _ = ([.v 0, .v 1, .v 2, .v 3, .v 4, .v 5, .hz 0, .hz 1, .hz 2,
    .up 0, .up 1, .up 2, .dn 0, .dn 1, .dn 2] : List Line).any line
  change (line (.v 0) || line (.v 1) || line (.v 2) || line (.v 3) || line (.v 4) || line (.v 5) ||
    (line (.hz 0) || line (.up 0) || line (.dn 0)) || (line (.hz 1) || line (.up 1) || line (.dn 1)) ||
    (line (.hz 2) || line (.up 2) || line (.dn 2))) = _
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  ac_rfl

theorem maskFour_spec (m : Col → Nat) :
    maskFour m = true ↔ hasFourProp (fun c y => (m c).testBit y = true) := by
  rw [Encoding.four_iff, maskFour_lines]
  simp only [List.any_eq_true, bne_iff_ne, ne_zero_bits]
  constructor
  · rintro ⟨a, _, y, hy⟩
    exact ⟨y, a, (line_bit ..).mp hy⟩
  · rintro ⟨y, a, hy⟩
    exact ⟨a, Encoding.lines.mem a, y, (line_bit ..).mpr hy⟩

def oddRepFour (p : OddRep) (x : Bool) : Bool :=
  maskFour fun c =>
    let occupied := lowBits (min p.h (p.cols c).len)
    let black := occupied &&& (p.cols c).black
    if x then occupied ^^^ black else black

theorem oddRepFour_spec (p : OddRep) (x : Bool) :
    oddRepFour p x = true ↔ Four p.pos x := by
  rw [oddRepFour, maskFour_spec, hasFour_window, four_window]
  have hbit (c : Col) (y : Nat) :
      ((let occupied := lowBits (min p.h (p.cols c).len)
        let black := occupied &&& (p.cols c).black
        if x then occupied ^^^ black else black).testBit y = true) ↔
      (y < p.pos.h ∧ (p.pos.col c).read (y + 1) = .stone x) := by
    simp only [OddRep.pos_h, OddRep.pos_col, packedAxis_succ]
    cases x <;> by_cases hh : y < p.h <;> by_cases hl : y < (p.cols c).len <;>
      cases eb : (p.cols c).black.testBit y <;>
      simp [hh, hl, eb, lowBits, Nat.testBit_and, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, Nat.lt_min]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, fun i => (hbit _ _).mp (hw i)⟩
  · rintro ⟨w, hw⟩; exact ⟨w, fun i => (hbit _ _).mpr (hw i)⟩

def oddFreeP (p : OddRep) (c : Col) : Bool := Nat.ble ((p.cols c).len + 1) p.h

theorem oddFreeP_iff (p : OddRep) (c : Col) : oddFreeP p c = true ↔ Free p.pos c := by
  simp [oddFreeP, Nat.ble_eq, Free, OddRep.pos, packedAxis]

def oddAnyFreeP (p : OddRep) : Bool := anyCols (oddFreeP p)

theorem oddAnyFreeP_iff (p : OddRep) : oddAnyFreeP p = true ↔ ∃ c, Free p.pos c := by
  simp [oddAnyFreeP, anyCols_iff, oddFreeP_iff]

def oddLiveCheck (p : OddRep) : Bool :=
  !oddRepFour p false && !oddRepFour p true && oddAnyFreeP p

theorem oddLiveCheck_iff (p : OddRep) : oddLiveCheck p = true ↔ Live p.pos := by
  simp only [oddLiveCheck, Bool.and_eq_true, Bool.not_eq_true', oddAnyFreeP_iff, Live]
  constructor
  · rintro ⟨⟨hb, hw⟩, hf⟩
    exact ⟨fun h => Bool.noConfusion (hb.symm.trans ((oddRepFour_spec p false).mpr h)),
      fun h => Bool.noConfusion (hw.symm.trans ((oddRepFour_spec p true).mpr h)), hf⟩
  · rintro ⟨hb, hw, hf⟩
    exact ⟨⟨Bool.eq_false_iff.mpr fun h => hb ((oddRepFour_spec p false).mp h),
      Bool.eq_false_iff.mpr fun h => hw ((oddRepFour_spec p true).mp h)⟩, hf⟩

-- Packed SW marks, allowed ranks, stretch, play, and variants

private instance (h : Nat) (f : Nat → Cell) (y : Nat) : Decidable (Mark h f y) := by
  unfold Mark; infer_instance

private def markFrom (h : Nat) (f : Nat → Cell) : Nat → Nat → Nat
  | 0, y => y
  | fuel + 1, y => if Mark h f y then y else markFrom h f fuel (y + 1)

private theorem markFrom_eq {h : Nat} {f : Nat → Cell} {u : Nat} (mu : Mark h f u) :
    ∀ fuel y, y ≤ u → u < y + fuel → (∀ z, y ≤ z → z < u → ¬ Mark h f z) →
      markFrom h f fuel y = u := by
  intro fuel
  induction fuel with
  | zero => intro y le lt _; omega
  | succ fuel ih =>
    intro y le lt gap
    unfold markFrom
    by_cases my : Mark h f y
    · rw [ite_eq_left my]
      by_cases eq : y = u
      · exact eq
      · exact absurd my (gap y (Nat.le_refl y) (by omega))
    · rw [ite_eq_right my]
      have ne : y ≠ u := fun e => my (e ▸ mu)
      exact ih (y + 1) (by omega) (by omega) (fun z lo hi => gap z (by omega) hi)

private theorem markFrom_spec {h : Nat} {f : Nat → Cell} : ∀ fuel y,
    (∃ z, y ≤ z ∧ z < y + fuel ∧ Mark h f z) →
      y ≤ markFrom h f fuel y ∧ Mark h f (markFrom h f fuel y) ∧
        ∀ z, y ≤ z → z < markFrom h f fuel y → ¬ Mark h f z := by
  intro fuel
  induction fuel with
  | zero => rintro y ⟨z, lo, hi, _⟩; omega
  | succ fuel ih =>
    rintro y ⟨z, lo, hi, mz⟩
    unfold markFrom
    by_cases my : Mark h f y
    · rw [ite_eq_left my]
      exact ⟨Nat.le_refl y, my, fun z lo hi => absurd hi (by omega)⟩
    · rw [ite_eq_right my]
      have ne : z ≠ y := fun e => my (e ▸ mz)
      obtain ⟨le, mk, gap⟩ := ih (y + 1) ⟨z, by omega, by omega, mz⟩
      refine ⟨by omega, mk, fun w lo hi => ?_⟩
      by_cases e : w = y
      · exact e ▸ my
      · exact gap w (by omega) hi

private theorem next_mark {h : Nat} {f : Nat → Cell} {l : Nat} (hl : l ≤ h) :
    ∃ u, l < u ∧ u ≤ h + 1 ∧ Mark h f u ∧ ∀ y, l < y → y < u → ¬ Mark h f y := by
  obtain ⟨le, mk, gap⟩ := markFrom_spec (h := h) (f := f) (h + 1) (l + 1)
    ⟨h + 1, by omega, by omega, .inl rfl⟩
  refine ⟨_, by omega, ?_, mk, fun y lo hi => gap y (by omega) hi⟩
  apply Nat.le_of_not_lt
  intro big
  exact gap (h + 1) (by omega) big (.inl rfl)

private theorem band_upper {h : Nat} {s : Axis} {l u : Nat} (b : Band h s l u) :
    markFrom h s.read (h + 1) (l + 1) = u :=
  markFrom_eq b.1.2.1 (h + 1) (l + 1) (by have := b.1.2.2.1; omega)
    (by have := b.2.2.1; omega) (fun z lo hi => b.1.2.2.2 z (by omega) hi)

private def markMask (h : Nat) (s : PackedCol) : Nat :=
  let occ := lowBits s.len <<< 1
  let blk := (s.black &&& lowBits s.len) <<< 1
  (((occ ^^^ (occ <<< 2)) ||| (blk ^^^ (blk <<< 2)) ||| (2 ^ 1 ||| 2 ^ 2)) &&& lowBits (h + 1)) |||
    (2 ^ (h + 1) ||| 2 ^ (h + 2))

private theorem markMask_bit (h : Nat) (s : PackedCol) (y : Nat) :
    (markMask h s).testBit y = true ↔ Mark h (packedAxis s).read y := by
  simp only [markMask, Mark, lowBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  rcases y with _ | _ | _ | y
  · simp
  · simp only [show (0 + 1 : Nat) = 1 from rfl, packedAxis_succ]
    constructor
    · intro _
      by_cases h0 : h = 0
      · exact .inl (by omega)
      · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
        split <;> simp
    · intro _
      by_cases h0 : h = 0
      · simp [h0]
      · left; refine ⟨by simp, by omega⟩
  · have ne : (packedAxis s).read (1 + 1) ≠ (packedAxis s).read 0 := by
      rw [packedAxis_zero, packedAxis_succ]; split <;> simp
    simp only [show (0 + 1 + 1 : Nat) = 1 + 1 from rfl, show (1 + 1 : Nat) - 2 = 0 from rfl]
    constructor
    · intro _
      by_cases h0 : h ≤ 1
      · omega
      · exact .inr (.inr ⟨by omega, by omega, ne⟩)
    · intro _
      by_cases h0 : h ≤ 1
      · omega
      · left; exact ⟨.inr (.inr trivial), by omega⟩
  · have e1 : y + 1 + 1 + 1 - 1 = y + 1 + 1 := by omega
    have e3 : y + 1 + 1 + 1 - 2 = y + 1 := by omega
    simp only [e1, e3, show y + 1 + 1 + 1 ≥ 1 by omega, show y + 1 + 1 + 1 ≥ 2 by omega,
      show y + 1 ≥ 1 by omega, decide_true, Bool.true_and, show y + 1 + 1 = y + 2 from rfl,
      packedAxis_succ]
    by_cases a : y + 2 < s.len <;> by_cases b : y < s.len <;>
      cases e5 : s.black.testBit (y + 2) <;> cases e4 : s.black.testBit y <;>
      simp [a, b, e4] <;> omega

private theorem shift_low_zero (m a n : Nat) :
    ((m >>> a) &&& lowBits n) = 0 ↔ ∀ i, i < n → m.testBit (a + i) = false := by
  constructor
  · intro z i hi
    have := congrArg (fun x => x.testBit i) z
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, lowBits, Nat.testBit_two_pow_sub_one,
      Nat.zero_testBit] at this
    simpa [hi] using this
  · intro hz
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, lowBits, Nat.testBit_two_pow_sub_one,
      Nat.zero_testBit]
    by_cases hi : i < n
    · simp [hz i hi]
    · simp [hi]

private theorem change_iff {s : PackedCol} {l : Nat} (two : 2 ≤ l) (le : l ≤ s.len) :
    (packedAxis s).read l ≠ (packedAxis s).read (l - 1) ↔
      s.black.testBit (l - 1) ≠ s.black.testBit (l - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, show j + 2 = (j + 1) + 1 by omega,
    packedAxis_succ, packedAxis_succ, ite_eq_left (by omega), ite_eq_left (by omega)]
  constructor
  · intro ne e; exact ne (by rw [e])
  · intro ne e
    apply ne
    have := congrArg (fun c => match c with | Cell.stone x => x | _ => false) e
    simpa using this

private def changeMask (h : Nat) (s : PackedCol) : Nat :=
  let bl := s.black &&& lowBits s.len
  ((bl ^^^ (bl <<< 1)) <<< 1) &&& bandBits 2 (s.len + 1) &&& lowBits (h + 1)

private theorem changeMask_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (changeMask h s).testBit l = true ↔
      2 ≤ l ∧ l ≤ s.len ∧ l ≤ h ∧ s.black.testBit (l - 1) ≠ s.black.testBit (l - 2) := by
  simp only [changeMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, bandBits_bit,
    lowBits, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  by_cases rng : 2 ≤ l ∧ l ≤ s.len ∧ l ≤ h
  · obtain ⟨two, le, lh⟩ := rng
    simp only [show l ≥ 1 by omega, show l - 1 < s.len by omega, show l - 1 ≥ 1 by omega,
      show l - 1 - 1 = l - 2 by omega, show l - 2 < s.len by omega, decide_true, Bool.and_true,
      Bool.true_and, show 2 ≤ l ∧ l < s.len + 1 by omega, show l < h + 1 by omega, and_true,
      true_and, le, lh]
    cases s.black.testBit (l - 1) <;> cases s.black.testBit (l - 2) <;> simp
  · constructor
    · rintro ⟨⟨_, ⟨a, b⟩⟩, c⟩; omega
    · rintro ⟨a, b, c, _⟩; omega

private def stoneLows (h : Nat) (s : PackedCol) : Nat :=
  let m := markMask h s
  let cand := m &&& changeMask h s
  cand ^^^ (cand &&& ((m >>> 1) ||| (m >>> 2) ||| (m >>> 3)))

private theorem stoneLows_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (stoneLows h s).testBit l = true ↔
      (2 ≤ l ∧ l ≤ s.len ∧ l ≤ h ∧ s.black.testBit (l - 1) ≠ s.black.testBit (l - 2)) ∧
      Mark h (packedAxis s).read l ∧ ¬ Mark h (packedAxis s).read (l + 1) ∧
      ¬ Mark h (packedAxis s).read (l + 2) ∧ ¬ Mark h (packedAxis s).read (l + 3) := by
  have xorAnd (a b : Bool) : (a ^^ (a && b)) = (a && !b) := by cases a <;> cases b <;> rfl
  simp only [stoneLows, Nat.testBit_xor, Nat.testBit_and, xorAnd, Nat.testBit_or,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    markMask_bit, changeMask_bit, Nat.add_comm 1 l, Nat.add_comm 2 l, Nat.add_comm 3 l]
  have nb (y : Nat) : (markMask h s).testBit y = false ↔ ¬ Mark h (packedAxis s).read y := by
    rw [← markMask_bit]; simp
  simp only [nb]
  constructor
  · rintro ⟨⟨mk, chg⟩, ⟨n1, n2⟩, n3⟩; exact ⟨chg, mk, n1, n2, n3⟩
  · rintro ⟨chg, mk, n1, n2, n3⟩; exact ⟨⟨mk, chg⟩, ⟨n1, n2⟩, n3⟩

private def airLow (h : Nat) (s : PackedCol) : Nat :=
  let m := markMask h s
  bif Nat.ble (s.len + 6) (h + 1) && bit m (s.len + 2) &&
      Nat.beq ((m >>> (s.len + 3)) &&& lowBits (h - s.len - 2)) 0
    then 2 ^ (s.len + 2) else 0

private theorem airLow_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (airLow h s).testBit l = true ↔
      l = s.len + 2 ∧ s.len + 6 ≤ h + 1 ∧ Mark h (packedAxis s).read (s.len + 2) ∧
      ∀ i, i < h - s.len - 2 → ¬ Mark h (packedAxis s).read (s.len + 3 + i) := by
  have air (c : Bool) (n : Nat) : (bif c then 2 ^ n else 0).testBit l = (c && decide (n = l)) := by
    cases c <;> simp [Nat.testBit_two_pow]
  simp only [airLow, air, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, bit_eq, markMask_bit,
    shift_low_zero, decide_eq_true_eq, ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨d.symm, a, b, c⟩
  · rintro ⟨d, a, b, c⟩; exact ⟨⟨⟨a, b⟩, c⟩, d.symm⟩

private def lowerMask (h : Nat) (s : PackedCol) : Nat := stoneLows h s ||| airLow h s

private theorem lowerMask_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (lowerMask h s).testBit l = true ↔ ∃ u, Band h (packedAxis s) l u ∧ l + 4 ≤ u := by
  rw [lowerMask, Nat.testBit_or, Bool.or_eq_true, stoneLows_bit, airLow_bit]
  constructor
  · rintro (⟨⟨two, le, lh, chg⟩, mk, n1, n2, n3⟩ | ⟨rfl, wide, mk, gap⟩)
    · obtain ⟨u, lt, cap, mu, between⟩ := next_mark (f := (packedAxis s).read) lh
      have wide : l + 4 ≤ u := by
        apply Nat.le_of_not_lt
        intro small
        have near : u = l + 1 ∨ u = l + 2 ∨ u = l + 3 := by omega
        rcases near with rfl | rfl | rfl
        · exact n1 mu
        · exact n2 mu
        · exact n3 mu
      exact ⟨u, ⟨⟨mk, mu, lt, between⟩, two, cap,
        .inl ⟨by simp only [packedAxis_top]; omega, (change_iff two le).mpr chg⟩⟩, wide⟩
    · refine ⟨h + 1, ⟨⟨mk, .inl rfl, by omega, fun y lo hi => ?_⟩, by omega, Nat.le_refl _,
        .inr ⟨by simp only [packedAxis_top], rfl⟩⟩, by omega⟩
      have := gap (y - (s.len + 3)) (by omega)
      rwa [show s.len + 3 + (y - (s.len + 3)) = y by omega] at this
  · rintro ⟨u, ⟨⟨ml, mu, lt, between⟩, two, cap, kind⟩, wide⟩
    rcases kind with ⟨top, chg⟩ | ⟨top, ceil⟩
    · simp only [packedAxis_top] at top
      left
      exact ⟨⟨two, by omega, by omega, (change_iff two (by omega)).mp chg⟩, ml,
        between _ (by omega) (by omega), between _ (by omega) (by omega),
        between _ (by omega) (by omega)⟩
    · simp only [packedAxis_top] at top
      subst ceil
      right
      refine ⟨by omega, by omega, by rwa [show s.len + 2 = l by omega], fun i hi => ?_⟩
      exact between _ (by omega) (by omega)

private def bitsDown : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    bif Nat.beq w 0 then acc else
      let t := Nat.log2 w
      bitsDown fuel (w ^^^ 2 ^ t) (t :: acc)

private theorem filter_range_bound {w n : Nat} (hw : w < 2 ^ n) :
    ∀ N, n ≤ N → (List.range N).filter (w.testBit ·) = (List.range n).filter (w.testBit ·) := by
  intro N le
  induction N with
  | zero => rw [show n = 0 by omega]
  | succ N ih =>
    by_cases e : n = N + 1
    · rw [e]
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      have : w.testBit N = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

private theorem bitsDown_eq : ∀ fuel w acc, w < 2 ^ fuel →
    bitsDown fuel w acc = (List.range fuel).filter (w.testBit ·) ++ acc := by
  intro fuel
  induction fuel with
  | zero => intro w acc _; simp [bitsDown]
  | succ fuel ih =>
    intro w acc hw
    unfold bitsDown
    by_cases w0 : w = 0
    · subst w0; simp
    · have hb : Nat.beq w 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact w0 (Nat.eq_of_beq_eq_true h)
      simp only [hb, Bool.cond_false]
      have tle : Nat.log2 w ≤ fuel := Nat.lt_succ_iff.mp ((Nat.log2_lt w0).mpr hw)
      have top : w < 2 ^ (Nat.log2 w + 1) := Nat.lt_log2_self
      have low : 2 ^ (Nat.log2 w) ≤ w := Nat.log2_self_le w0
      have bt : w.testBit (Nat.log2 w) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by rw [Nat.pow_succ] at top; omega)]
        rfl
      have below (i : Nat) (hi : i < Nat.log2 w) :
          (w ^^^ 2 ^ (Nat.log2 w)).testBit i = w.testBit i := by
        simp [Nat.testBit_xor, show Nat.log2 w ≠ i by omega]
      have small : w ^^^ 2 ^ (Nat.log2 w) < 2 ^ (Nat.log2 w) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases e : i = Nat.log2 w
        · subst e; simp [bt]
        · have : w.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [this, show Nat.log2 w ≠ i by omega]
      rw [ih _ _ (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) tle)),
        filter_range_bound small fuel tle, filter_range_bound top (fuel + 1) (by omega),
        List.range_succ, List.filter_append,
        List.filter_congr (fun i hi => below i (List.mem_range.mp hi))]
      simp [bt]

private theorem lowerMask_lt (h : Nat) (s : PackedCol) : lowerMask h s < 2 ^ (h + 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Bool.eq_false_iff]
  intro hb
  obtain ⟨u, ⟨⟨_, _, lt, _⟩, _, cap, _⟩, _⟩ := (lowerMask_bit h s i).mp hb
  omega

private def colLows (h : Nat) (s : PackedCol) : List Nat := bitsDown (h + 1) (lowerMask h s) []

private theorem mem_colLows {h : Nat} {s : PackedCol} {l : Nat} :
    l ∈ colLows h s ↔ ∃ u, Band h (packedAxis s) l u ∧ l + 4 ≤ u := by
  rw [colLows, bitsDown_eq _ _ _ (lowerMask_lt h s), List.append_nil, List.mem_filter,
    List.mem_range, lowerMask_bit]
  constructor
  · exact And.right
  · rintro ⟨u, bu, hw⟩
    have lt := bu.1.2.2.1
    have cap := bu.2.2.1
    exact ⟨by omega, u, bu, hw⟩

private theorem clear_iff {h : Nat} {s : PackedCol} {l u : Nat}
    (adj : Adj h (packedAxis s).read l u) (x : Nat) :
    (markMask h s &&& bandBits (l + 1) x) = 0 ↔ x ≤ u := by
  constructor
  · intro z
    apply Nat.le_of_not_lt
    intro lt
    have := congrArg (fun n => n.testBit u) z
    simp only [Nat.testBit_and, bandBits_bit, Nat.zero_testBit,
      (markMask_bit h s u).mpr adj.2.1, Bool.true_and, decide_eq_false_iff_not] at this
    exact this ⟨by have := adj.2.2.1; omega, lt⟩
  · intro le
    apply Nat.eq_of_testBit_eq
    intro y
    simp only [Nat.testBit_and, bandBits_bit, Nat.zero_testBit]
    by_cases r : l + 1 ≤ y ∧ y < x
    · have : (markMask h s).testBit y = false := by
        rw [Bool.eq_false_iff]
        intro hm
        exact adj.2.2.2 y (by omega) (by omega) ((markMask_bit h s y).mp hm)
      simp [this]
    · simp [r]

private def mx (a b : Nat) : Nat := bif Nat.ble a b then b else a

private theorem mx_le {a b U : Nat} : mx a b ≤ U ↔ a ≤ U ∧ b ≤ U := by
  unfold mx
  by_cases hab : a ≤ b
  · rw [Nat.ble_eq_true_of_le hab, Bool.cond_true]; omega
  · have e : Nat.ble a b = false := by
      rw [Bool.eq_false_iff]; intro h; exact hab (Nat.le_of_ble_eq_true h)
    rw [e, Bool.cond_false]; omega

private def hiOf (k : Rank) (j : Col) : Nat :=
  match j.val with
  | 0 => mx (k 0 + 4) (mx (k 1 + 2) (mx (k 2 + 3) (k 3 + 4)))
  | 1 => mx (k 0 + 2) (mx (k 1 + 4) (mx (k 2 + 2) (mx (k 3 + 3) (k 4 + 4))))
  | 2 => mx (k 0 + 3) (mx (k 1 + 2) (mx (k 2 + 4) (mx (k 3 + 2) (mx (k 4 + 3) (k 5 + 4)))))
  | 3 => mx (k 0 + 4) (mx (k 1 + 3) (mx (k 2 + 2) (mx (k 3 + 4) (mx (k 4 + 2) (k 5 + 3)))))
  | 4 => mx (k 1 + 4) (mx (k 2 + 3) (mx (k 3 + 2) (mx (k 4 + 4) (k 5 + 2))))
  | _ => mx (k 2 + 4) (mx (k 3 + 3) (mx (k 4 + 2) (k 5 + 4)))

private theorem hiOf_le {k : Rank} {j : Col} {U : Nat} :
    hiOf k j ≤ U ↔ ∀ i, dist i j ≤ 3 → k i + need i j ≤ U := by
  match j with
  | ⟨0, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i d
      match i with
      | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
      | ⟨4, _⟩ => exact absurd d (by simp [dist]) | ⟨5, _⟩ => exact absurd d (by simp [dist])
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]),
        H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist])⟩
  | ⟨1, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ i d
      match i with
      | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
      | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact absurd d (by simp [dist])
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]),
        H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]),
        H ⟨4, by decide⟩ (by simp [dist])⟩
  | ⟨2, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2
      | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]),
        H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]),
        H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨3, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2
      | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]),
        H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]),
        H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨4, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0, _⟩ => exact absurd d (by simp [dist])
      | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
      | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
    · intro H
      exact ⟨H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]),
        H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist]),
        H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨5, _⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0, _⟩ => exact absurd d (by simp [dist]) | ⟨1, _⟩ => exact absurd d (by simp [dist])
      | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
    · intro H
      exact ⟨H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]),
        H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩

private def prod6 {α : Type} (L : Col → List α) : List (Col → α) :=
  (L 0).flatMap fun a => (L 1).flatMap fun b => (L 2).flatMap fun c =>
    (L 3).flatMap fun d => (L 4).flatMap fun e => (L 5).map fun f => six a b c d e f

private theorem mem_prod6 {α : Type} (L : Col → List α) (f : Col → α) :
    f ∈ prod6 L ↔ ∀ c, f c ∈ L c := by
  simp only [prod6, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, g, hg, rfl⟩ col
    match col with
    | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb | ⟨2, _⟩ => exact hc
    | ⟨3, _⟩ => exact hd | ⟨4, _⟩ => exact he | ⟨5, _⟩ => exact hg
  · intro h
    refine ⟨f 0, h 0, f 1, h 1, f 2, h 2, f 3, h 3, f 4, h 4, f 5, h 5, ?_⟩
    funext col
    match col with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

private def sepP (p : OddRep) (k : Rank) : Bool :=
  allCols fun j => Nat.beq (markMask p.h (p.cols j) &&& bandBits (k j + 1) (hiOf k j)) 0

private theorem sepP_iff {p : OddRep} {k u : Rank}
    (adj : ∀ c, Adj p.h (packedAxis (p.cols c)).read (k c) (u c)) :
    sepP p k = true ↔ ∀ i j, dist i j ≤ 3 → k i + need i j ≤ u j := by
  simp only [sepP, allCols_iff, Nat.beq_eq, clear_iff (adj _), hiOf_le]
  exact ⟨fun h i j d => h j i d, fun h j i d => h i j d⟩

def allowedRanksP (p : OddRep) : List Rank :=
  (prod6 fun c => colLows p.h (p.cols c)).filter (sepP p)

theorem mem_allowedRanksP {p : OddRep} {k : Rank} :
    k ∈ allowedRanksP p ↔ Allowed p.pos k := by
  simp only [allowedRanksP, List.mem_filter, mem_prod6, mem_colLows]
  constructor
  · rintro ⟨bs, sep⟩
    let u : Rank := fun c => markFrom p.h (packedAxis (p.cols c)).read (p.h + 1) (k c + 1)
    have band (c : Col) : Band p.h (packedAxis (p.cols c)) (k c) (u c) := by
      obtain ⟨v, b, _⟩ := bs c
      change Band _ _ _ (markFrom _ _ _ _)
      rw [band_upper b]
      exact b
    exact ⟨u, ⟨band, (sepP_iff (fun c => (band c).1)).mp sep⟩⟩
  · rintro ⟨u, b⟩
    exact ⟨fun c => ⟨u c, b.band c, width b c⟩, (sepP_iff (fun c => (b.band c).1)).mpr b.sep⟩

def allowedCheckP (p : OddRep) (k : Rank) : Bool :=
  allCols (fun c => bit (lowerMask p.h (p.cols c)) (k c)) && sepP p k

theorem allowedCheckP_iff {p : OddRep} {k : Rank} :
    allowedCheckP p k = true ↔ Allowed p.pos k := by
  simp only [allowedCheckP, Bool.and_eq_true, allCols_iff, bit_eq, lowerMask_bit]
  constructor
  · rintro ⟨bs, sep⟩
    let u : Rank := fun c => markFrom p.h (packedAxis (p.cols c)).read (p.h + 1) (k c + 1)
    have band (c : Col) : Band p.h (packedAxis (p.cols c)) (k c) (u c) := by
      obtain ⟨v, b, _⟩ := bs c
      change Band _ _ _ (markFrom _ _ _ _)
      rw [band_upper b]
      exact b
    exact ⟨u, ⟨band, (sepP_iff (fun c => (band c).1)).mp sep⟩⟩
  · rintro ⟨u, b⟩
    exact ⟨fun c => ⟨u c, b.band c, width b c⟩, (sepP_iff (fun c => (b.band c).1)).mpr b.sep⟩

def stretchCol (s : PackedCol) (a : Nat) : PackedCol :=
  bif Nat.ble a s.len then ⟨s.len + 2, (s.black &&& lowBits a) ||| ((s.black >>> (a - 2)) <<< a)⟩ else s

private theorem cut_packedAxis {s : PackedCol} {a : Nat} (two : 2 ≤ a) (ne : a ≠ s.len + 1) :
    cutAxis (packedAxis s) a = packedAxis (stretchCol s a) := by
  show (⟨up a (s.len + 1), fun y => (packedAxis s).read (down a y)⟩ : Axis) = _
  unfold stretchCol
  by_cases le : a ≤ s.len
  · rw [Nat.ble_eq_true_of_le le, Bool.cond_true]
    apply Axis.ext
    · show up a (s.len + 1) = s.len + 2 + 1
      unfold up; split <;> omega
    · funext y
      show (packedAxis s).read (down a y) = _
      unfold down
      rcases y with _ | y
      · rw [ite_eq_left (Nat.zero_le a)]; rfl
      · by_cases ya : y + 1 ≤ a
        · rw [ite_eq_left ya, packedAxis_succ, packedAxis_succ, ite_eq_left (by omega : y < s.len),
            ite_eq_left (by omega : y < s.len + 2)]
          have : ((s.black &&& lowBits a) ||| ((s.black >>> (a - 2)) <<< a)).testBit y =
              s.black.testBit y := by
            simp [Nat.testBit_or, Nat.testBit_shiftLeft, lowBits, show y < a by omega,
              show ¬ a ≤ y by omega]
          rw [this]
        · rw [ite_eq_right ya]
          obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
          rw [show z + 2 + 1 - 2 = z + 1 by omega, packedAxis_succ, packedAxis_succ]
          by_cases zl : z < s.len
          · rw [ite_eq_left zl, ite_eq_left (by omega : z + 2 < s.len + 2)]
            have : ((s.black &&& lowBits a) ||| ((s.black >>> (a - 2)) <<< a)).testBit (z + 2) =
                s.black.testBit z := by
              simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
                lowBits, show ¬ (z + 2 < a) by omega,
                show a ≤ z + 2 by omega, show a - 2 + (z + 2 - a) = z by omega]
            rw [this]
          · rw [ite_eq_right zl, ite_eq_right (by omega : ¬ (z + 2 < s.len + 2))]
  · have e : Nat.ble a s.len = false := by
      rw [Bool.eq_false_iff]; intro h; exact le (Nat.le_of_ble_eq_true h)
    rw [e, Bool.cond_false]
    apply Axis.ext
    · show up a (s.len + 1) = s.len + 1
      unfold up; split <;> omega
    · funext y
      show (packedAxis s).read (down a y) = _
      unfold down
      by_cases ya : y ≤ a
      · rw [ite_eq_left ya]
      · rw [ite_eq_right ya]
        obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
        rw [show z + 3 - 2 = z + 1 by omega, show z + 3 = (z + 2) + 1 by omega,
          packedAxis_succ, packedAxis_succ, ite_eq_right (by omega), ite_eq_right (by omega)]

def playCol (s : PackedCol) (x : Bool) : PackedCol :=
  ⟨s.len + 1, (s.black &&& lowBits s.len) ||| (bif x then 0 else 2 ^ s.len)⟩

private theorem put_packedAxis (s : PackedCol) (x : Bool) :
    putAxis (packedAxis s) x = packedAxis (playCol s x) := by
  show (⟨s.len + 1 + 1, fun y => if y = s.len + 1 then Cell.stone x else (packedAxis s).read y⟩ : Axis) = _
  apply Axis.ext
  · rfl
  · funext y
    show (if y = s.len + 1 then Cell.stone x else (packedAxis s).read y) = (packedAxis (playCol s x)).read y
    rcases y with _ | y
    · rw [ite_eq_right (by omega)]; rfl
    · rw [packedAxis_succ, packedAxis_succ]
      show _ = if y < s.len + 1 then
        Cell.stone (!((s.black &&& lowBits s.len) ||| (bif x then 0 else 2 ^ s.len)).testBit y)
        else Cell.air
      by_cases e : y = s.len
      · subst e
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        cases x <;> simp [Nat.testBit_or, lowBits]
      · rw [ite_eq_right (by omega)]
        by_cases yl : y < s.len
        · rw [ite_eq_left yl, ite_eq_left (by omega)]
          cases x <;> simp [Nat.testBit_or, lowBits, yl, Ne.symm e]
        · rw [ite_eq_right yl, ite_eq_right (by omega)]

def stretchOddRep (p : OddRep) (k : Rank) : OddRep :=
  ⟨p.h + 2, fun c => stretchCol (p.cols c) (k c)⟩

theorem stretchOddRep_pos {p : OddRep} {k : Rank} (hk : Allowed p.pos k) :
    stretch p.pos k = (stretchOddRep p k).pos := by
  obtain ⟨u, b⟩ := hk
  refine Pos.ext rfl (funext fun c => ?_)
  obtain ⟨_, two, _, kind⟩ := b.band c
  change cutAxis (p.pos.col c) (k c) = (stretchOddRep p k).pos.col c
  rw [OddRep.pos_col, OddRep.pos_col]
  apply cut_packedAxis two
  rw [OddRep.pos_col, packedAxis_top] at kind
  rcases kind with ⟨lt, _⟩ | ⟨e, _⟩ <;> omega

def playOddRep (p : OddRep) (c : Col) (x : Bool) : OddRep :=
  ⟨p.h, fun j => bif Nat.beq j.val c.val then playCol (p.cols j) x else p.cols j⟩

theorem playOddRep_pos (p : OddRep) (c : Col) (x : Bool) :
    play p.pos c x = (playOddRep p c x).pos := by
  refine Pos.ext rfl (funext fun j => ?_)
  change (if j = c then putAxis (p.pos.col j) x else p.pos.col j) = (playOddRep p c x).pos.col j
  rw [OddRep.pos_col, OddRep.pos_col]
  have beq_col : Nat.beq j.val c.val = decide (j = c) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff, Fin.ext_iff]
  simp only [playOddRep, beq_col]
  by_cases e : j = c
  · rw [ite_eq_left e, decide_eq_true e, Bool.cond_true, put_packedAxis]
  · rw [ite_eq_right e, decide_eq_false e, Bool.cond_false]

def colSame (a b : PackedCol) : Bool :=
  Nat.beq a.len b.len && Nat.beq (a.black &&& lowBits a.len) (b.black &&& lowBits b.len)

theorem colSame_iff {s t : PackedCol} : colSame s t = true ↔ packedAxis s = packedAxis t := by
  simp only [colSame, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨len, mask⟩
    apply Axis.ext
    · simp [len]
    · funext y
      rcases y with _ | y
      · rfl
      · rw [packedAxis_succ, packedAxis_succ, len]
        by_cases yl : y < t.len
        · rw [ite_eq_left yl, ite_eq_left yl]
          have := congrArg (fun n => n.testBit y) mask
          simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, len, yl, decide_true,
            Bool.and_true] at this
          rw [this]
        · rw [ite_eq_right yl, ite_eq_right yl]
  · intro e
    have len : s.len = t.len := by
      have := congrArg Axis.top e
      simp only [packedAxis_top] at this
      omega
    refine ⟨len, Nat.eq_of_testBit_eq fun y => ?_⟩
    simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, len]
    by_cases yl : y < t.len
    · have := congrArg (fun a => a.read (y + 1)) e
      simp only [packedAxis_succ, len, yl, ↓reduceIte, Cell.stone.injEq, Bool.not_inj_iff] at this
      simp [this, yl]
    · simp [yl]

def sameOddRepP (a b : OddRep) : Bool :=
  Nat.beq a.h b.h && allCols fun c => colSame (a.cols c) (b.cols c)

theorem sameOddRepP_iff {a b : OddRep} : sameOddRepP a b = true ↔ a.pos = b.pos := by
  simp only [sameOddRepP, Bool.and_eq_true, Nat.beq_eq, allCols_iff, colSame_iff]
  constructor
  · rintro ⟨hh, cols⟩
    exact Pos.ext hh (funext fun c => by rw [OddRep.pos_col, OddRep.pos_col, cols c])
  · intro e
    refine ⟨congrArg Pos.h e, fun c => ?_⟩
    have := congrArg (fun q => q.col c) e
    simpa only [OddRep.pos_col] using this

def successorsP (p : OddRep) : List OddRep :=
  (allowedRanksP p).map (stretchOddRep p)

theorem mem_successorsP_pos {p : OddRep} {q : Pos} :
    (∃ s ∈ successorsP p, s.pos = q) ↔ OneStep p.pos q := by
  simp only [successorsP, List.mem_map, mem_allowedRanksP, OneStep]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, stretchOddRep_pos hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨stretchOddRep p k, ⟨k, hk, rfl⟩, (stretchOddRep_pos hk).symm⟩

def variantsFromP (before : List OddRep) (p : OddRep) (c : Col) (x : Bool) : List OddRep :=
  let a := playOddRep p c x
  match before with
  | [] => [a]
  | s :: ss =>
    let after := successorsP a
    let played := ((s :: ss).filter fun q => oddFreeP q c).map (fun q => playOddRep q c x)
    a :: played.filter (fun v => !(after.any (sameOddRepP · v)))

def variantsListP (p : OddRep) (c : Col) (x : Bool) : List OddRep :=
  variantsFromP (successorsP p) p c x

theorem mem_variantsListP {p : OddRep} {c : Col} {x : Bool} {v : Pos} :
    (∃ q ∈ variantsListP p c x, q.pos = v) ↔ Variant p.pos c x v := by
  have hAny (q : OddRep) :
      (successorsP (playOddRep p c x)).any (sameOddRepP · q) = true ↔
        OneStep (play p.pos c x) q.pos := by
    rw [List.any_eq_true, playOddRep_pos, ← mem_successorsP_pos]
    constructor
    · rintro ⟨s, hs, eq⟩; exact ⟨s, hs, sameOddRepP_iff.mp eq⟩
    · rintro ⟨s, hs, eq⟩; exact ⟨s, hs, sameOddRepP_iff.mpr eq⟩
  unfold variantsListP variantsFromP
  cases hbef : successorsP p with
  | nil =>
    simp only [List.mem_singleton, Variant]
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact Or.inl (playOddRep_pos p c x).symm
    · rintro (rfl | ⟨k, hk, _, _, _⟩)
      · exact ⟨playOddRep p c x, rfl, (playOddRep_pos p c x).symm⟩
      · have hmem : stretchOddRep p k ∈ successorsP p :=
          List.mem_map.mpr ⟨k, mem_allowedRanksP.mpr hk, rfl⟩
        rw [hbef] at hmem; cases hmem
  | cons s ss =>
    simp only [List.mem_cons, List.mem_filter, List.mem_map, Bool.not_eq_true']
    constructor
    · rintro ⟨q, rfl | ⟨⟨r, ⟨hr, hfree⟩, rfl⟩, hno⟩, rfl⟩
      · exact Or.inl (playOddRep_pos p c x).symm
      · have hr' : r ∈ successorsP p := by rw [hbef]; exact List.mem_cons.mpr hr
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr'
        have hkA : Allowed p.pos k := mem_allowedRanksP.mp hk
        have hst : (stretchOddRep p k).pos = stretch p.pos k := (stretchOddRep_pos hkA).symm
        refine Or.inr ⟨k, hkA, hst ▸ (oddFreeP_iff _ c).mp hfree, ?_, ?_⟩
        · rw [← playOddRep_pos, hst]
        · intro hone
          have hpos : (playOddRep (stretchOddRep p k) c x).pos = play (stretch p.pos k) c x := by
            rw [← playOddRep_pos, hst]
          have ht := (hAny (playOddRep (stretchOddRep p k) c x)).mpr (hpos.symm ▸ hone)
          rw [ht] at hno; cases hno
    · rintro (rfl | ⟨k, hk, hfree, rfl, hno⟩)
      · exact ⟨playOddRep p c x, Or.inl rfl, (playOddRep_pos p c x).symm⟩
      · have hr : stretchOddRep p k ∈ s :: ss := by
          rw [← hbef]; exact List.mem_map.mpr ⟨k, mem_allowedRanksP.mpr hk, rfl⟩
        have hst : (stretchOddRep p k).pos = stretch p.pos k := (stretchOddRep_pos hk).symm
        refine ⟨playOddRep (stretchOddRep p k) c x, Or.inr ⟨⟨stretchOddRep p k,
          ⟨List.mem_cons.mp hr, (oddFreeP_iff _ c).mpr (hst.symm ▸ hfree)⟩, rfl⟩, ?_⟩, ?_⟩
        · apply Bool.eq_false_iff.mpr
          intro ht
          apply hno
          have := (hAny _).mp ht
          rwa [← playOddRep_pos, hst] at this
        · rw [← playOddRep_pos, hst]

def walkCheckP (v p : OddRep) : List Rank → Bool
  | [] => sameOddRepP p v
  | k :: ks => allowedCheckP p k && walkCheckP v (stretchOddRep p k) ks

theorem walkCheckP_sound {v p : OddRep} {ks : List Rank}
    (ok : walkCheckP v p ks = true) : Cone p.pos v.pos := by
  induction ks generalizing p with
  | nil =>
    exact (sameOddRepP_iff.mp ok) ▸ Cone.base p.pos
  | cons k ks ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    have hk : Allowed p.pos k := allowedCheckP_iff.mp ha
    exact Cone.step k hk (stretchOddRep_pos hk ▸ ih hb)

-- ============================================================================
-- 2. OddFrame, Per-Coordinate Bounds `oddTightK`, and Anchor Ranges
-- ============================================================================

structure OddFrame (h k : Nat) where
  base : Board6
  chain : Encoding.Chain base k
  fits : ∀ c, base.ht c ≤ h
  odd : h % 2 = 1

noncomputable abbrev OddFrame.board {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) : Board6 :=
  Encoding.seriesBoard g.base g.chain n

noncomputable def OddFrame.cols {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) : Col → List Bool :=
  fun c => List.ofFn fun i : Fin ((g.board n).ht c) => (g.board n).stoneB c i.val

theorem OddFrame.board_ink {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) (x : Nat) :
    (g.board n).stoneB c x = true ↔ Encoding.ink g.chain n c x := by
  classical
  simp [OddFrame.board, Encoding.seriesBoard]

@[simp] theorem OddFrame.cols_len {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    (g.cols n c).length = Encoding.rowOf g.chain n c (g.base.ht c) := by
  simp [OddFrame.cols, OddFrame.board, Encoding.seriesBoard]

@[simp] theorem OddFrame.cols_parity {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    (g.cols n c).length % 2 = g.base.ht c % 2 := by
  rw [OddFrame.cols_len]
  change (g.base.ht c + 2 * Encoding.weight _ _ _ _) % 2 = _
  omega

theorem OddFrame.cols_fits {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (air : Nat) (c : Col) :
    (g.cols n c).length ≤ Encoding.ceiling h k n air := by
  rw [OddFrame.cols_len, Encoding.rowOf_anchor]
  have hs := sumPrefix_mono n (Encoding.cutN_le (Encoding.levelAt g.chain c) (g.base.ht c) k)
  have hb := g.fits c
  unfold Encoding.ceiling
  omega

theorem OddFrame.cellIsBlack_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) (y : Nat) :
    cellIsBlack (g.cols n) c y = true ↔
      y < Encoding.rowOf g.chain n c (g.base.ht c) ∧ Encoding.ink g.chain n c y := by
  rw [C4W6OddWin.cellIsBlack_iff]
  simp only [OddFrame.cols, List.length_ofFn, List.getElem_ofFn, OddFrame.board_ink]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem OddFrame.cellIsWhite_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) (y : Nat) :
    cellIsWhite (g.cols n) c y = true ↔
      y < Encoding.rowOf g.chain n c (g.base.ht c) ∧ ¬ Encoding.ink g.chain n c y := by
  rw [C4W6OddWin.cellIsWhite_iff]
  simp only [OddFrame.cols, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨hy, hf⟩
    exact ⟨hy, fun h => by have := (g.board_ink n c y).mpr h; rw [this] at hf; cases hf⟩
  · rintro ⟨hy, hn⟩
    refine ⟨hy, Bool.eq_false_iff.mpr fun ht => hn ((g.board_ink n c y).mp ht)⟩

def oddUpperCol {h k : Nat} (g : OddFrame h k) (r : Nat) (c : Col) : Nat :=
  if hr : r < k then min ((g.chain.shape ⟨r, hr⟩).level c) (g.base.ht c) else 0

def oddUpperAt {h k : Nat} (g : OddFrame h k) (r : Nat) : Nat :=
  (Encoding.fins 6).xs.foldl (fun acc c => max acc (oddUpperCol g r c)) 0

def oddLowerCol {h k : Nat} (g : OddFrame h k) (r : Nat) (c : Col) : Nat :=
  if hr : r < k then
    if (g.chain.shape ⟨r, hr⟩).level c ≤ g.base.ht c then (g.chain.shape ⟨r, hr⟩).level c else h
  else h

def oddLowerAt {h k : Nat} (g : OddFrame h k) (r : Nat) : Nat :=
  (Encoding.fins 6).xs.foldl (fun acc c => min acc (oddLowerCol g r c)) h

/-- Exact proven per-coordinate box bound for `OddPairLeaf`:
    `oddTightK g r = (oddUpperAt g r - oddLowerAt g r + 13) / 2`. -/
def oddTightK {h k : Nat} (g : OddFrame h k) (r : Nat) : Nat :=
  (oddUpperAt g r - oddLowerAt g r + 13) / 2

private theorem foldl_max_spec' {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ hx => by cases hx⟩
  | cons y ys ih =>
    have hys := ih (max init (f y))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hys.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right _ _) hys.1
    · exact hys.2 x hx'

private theorem foldl_max_le' {α : Type} (f : α → Nat) (xs : List α) (init U : Nat)
    (hInit : init ≤ U) (hAll : ∀ x ∈ xs, f x ≤ U) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ U := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons y ys ih =>
    exact ih (max init (f y)) (Nat.max_le.mpr ⟨hInit, hAll y (by simp)⟩)
      (fun x hx => hAll x (by simp [hx]))

private theorem foldl_min_spec' {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => min acc (f x)) init ≤ init ∧
    ∀ x ∈ xs, xs.foldl (fun acc x => min acc (f x)) init ≤ f x := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ hx => by cases hx⟩
  | cons y ys ih =>
    have hys := ih (min init (f y))
    refine ⟨Nat.le_trans hys.1 (Nat.min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans hys.1 (Nat.min_le_right _ _)
    · exact hys.2 x hx'

private theorem foldl_min_ge' {α : Type} (f : α → Nat) (xs : List α) (init L : Nat)
    (hInit : L ≤ init) (hAll : ∀ x ∈ xs, L ≤ f x) :
    L ≤ xs.foldl (fun acc x => min acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons y ys ih =>
    exact ih (min init (f y)) (Nat.le_min.mpr ⟨hInit, hAll y (by simp)⟩)
      (fun x hx => hAll x (by simp [hx]))

theorem oddUpperCol_le_upperAt {h k : Nat} (g : OddFrame h k) (r : Nat) (c : Col) :
    oddUpperCol g r c ≤ oddUpperAt g r :=
  (foldl_max_spec' (oddUpperCol g r) (Encoding.fins 6).xs 0).2 c ((Encoding.fins 6).mem c)

theorem oddUpperAt_le_h {h k : Nat} (g : OddFrame h k) (r : Nat) :
    oddUpperAt g r ≤ h := by
  apply foldl_max_le' _ _ _ _ (Nat.zero_le h)
  intro c _
  unfold oddUpperCol
  split
  · exact Nat.le_trans (Nat.min_le_right _ _) (g.fits c)
  · exact Nat.zero_le h

theorem oddLowerAt_le_h {h k : Nat} (g : OddFrame h k) (r : Nat) :
    oddLowerAt g r ≤ h :=
  (foldl_min_spec' (oddLowerCol g r) (Encoding.fins 6).xs h).1

theorem oddLowerAt_le_lowerCol {h k : Nat} (g : OddFrame h k) (r : Nat) (c : Col) :
    oddLowerAt g r ≤ oddLowerCol g r c :=
  (foldl_min_spec' (oddLowerCol g r) (Encoding.fins 6).xs h).2 c ((Encoding.fins 6).mem c)

theorem oddTightK_bound {h k : Nat} (g : OddFrame h k) (r : Nat) :
    (oddUpperAt g r : Int) - (oddLowerAt g r : Int) + 12 ≤ 2 * (oddTightK g r : Int) := by
  unfold oddTightK
  omega

theorem oddTightK_le_half_plus_7 {h k : Nat} (g : OddFrame h k) (r : Nat) :
    oddTightK g r ≤ h / 2 + 7 := by
  unfold oddTightK
  have hu := oddUpperAt_le_h g r
  have hodd := g.odd
  omega

theorem oddTightK_le_half_plus_6 {h k : Nat} (g : OddFrame h k)
    (hTwo : ∀ (j : Fin k) (c : Col), 2 ≤ (g.chain.shape j).level c) (hGe2 : 2 ≤ h) (r : Nat) :
    oddTightK g r ≤ h / 2 + 6 := by
  have hlo2 : 2 ≤ oddLowerAt g r := by
    apply foldl_min_ge' _ _ _ _ hGe2
    intro c _
    unfold oddLowerCol
    split
    · next hr =>
      split
      · exact hTwo ⟨r, hr⟩ c
      · exact hGe2
    · exact hGe2
  unfold oddTightK
  have hu := oddUpperAt_le_h g r
  have hodd := g.odd
  omega

-- Standard anchors of `OddFrame` and their `AnchorRange` proofs

def oddZeroA (h k : Nat) : Anchor h k := ⟨0, 0, Nat.zero_le h, Nat.zero_le k⟩

def oddCeilA (h k : Nat) : Anchor h k := ⟨h, k, Nat.le_refl h, Nat.le_refl k⟩

def oddOldA {h k : Nat} (g : OddFrame h k) (c : Col) (x : Nat) (hx : x ≤ h) : Anchor h k :=
  ⟨x, Encoding.cutN (Encoding.levelAt g.chain c) x k, hx, Encoding.cutN_le _ _ _⟩

def oddTopA {h k : Nat} (g : OddFrame h k) (c : Col) : Anchor h k :=
  oddOldA g c (g.base.ht c) (g.fits c)

def oddEdgeA {h k : Nat} (g : OddFrame h k) (c : Col) (j : Fin k) (t : Nat) (ht : t ≤ k) :
    Anchor h k :=
  ⟨Encoding.gapBase g.chain c j, t, Nat.le_trans (Nat.min_le_right _ _) (g.fits c), ht⟩

theorem oddAnchorRange_zero {h k : Nat} (g : OddFrame h k) :
    AnchorRange (oddLowerAt g) (oddUpperAt g) (oddZeroA h k) := by
  refine ⟨fun _ _ _ => Nat.zero_le _, fun r hr => ?_⟩
  change r < 0 at hr; omega

theorem oddAnchorRange_ceil {h k : Nat} (g : OddFrame h k) :
    AnchorRange (oddLowerAt g) (oddUpperAt g) (oddCeilA h k) := by
  refine ⟨fun r hr1 hr2 => ?_, fun r _ => oddLowerAt_le_h g r⟩
  change k ≤ r at hr1; omega

theorem oddAnchorRange_old {h k : Nat} (g : OddFrame h k) (c : Col) (x : Nat)
    (hx : x ≤ g.base.ht c) (hxH : x ≤ h) :
    AnchorRange (oddLowerAt g) (oddUpperAt g) (oddOldA g c x hxH) := by
  refine ⟨?_, ?_⟩
  · intro r hr1 hr2
    change Encoding.cutN (Encoding.levelAt g.chain c) x k ≤ r at hr1
    have hnot : ¬ (g.chain.shape ⟨r, hr2⟩).level c ≤ x := by
      intro hle
      have hlt : r < Encoding.cutN (Encoding.levelAt g.chain c) x k :=
        (Encoding.stone_gap_prefix g.chain c x ⟨r, hr2⟩).mpr hle
      omega
    have hup : x ≤ oddUpperCol g r c := by
      unfold oddUpperCol
      rw [dite_eq_left hr2]
      exact Nat.le_min.mpr ⟨by omega, hx⟩
    exact Nat.le_trans hup (oddUpperCol_le_upperAt g r c)
  · intro r hr
    change r < Encoding.cutN (Encoding.levelAt g.chain c) x k at hr
    have hrk : r < k := Nat.lt_of_lt_of_le hr (Encoding.cutN_le _ _ _)
    have hle : (g.chain.shape ⟨r, hrk⟩).level c ≤ x :=
      (Encoding.stone_gap_prefix g.chain c x ⟨r, hrk⟩).mp hr
    have hlo : oddLowerCol g r c ≤ x := by
      unfold oddLowerCol
      rw [dite_eq_left hrk, ite_eq_left (Nat.le_trans hle hx)]
      exact hle
    exact Nat.le_trans (oddLowerAt_le_lowerCol g r c) hlo

theorem oddAnchorRange_top {h k : Nat} (g : OddFrame h k) (c : Col) :
    AnchorRange (oddLowerAt g) (oddUpperAt g) (oddTopA g c) :=
  oddAnchorRange_old g c (g.base.ht c) (Nat.le_refl _) (g.fits c)

theorem oddAnchorRange_edge {h k : Nat} (g : OddFrame h k) (c : Col) (j : Fin k)
    (t : Nat) (ht : t ≤ k) (hAct : (g.chain.shape j).level c ≤ g.base.ht c)
    (htRange : t = j.val ∨ t = j.val + 1) :
    AnchorRange (oddLowerAt g) (oddUpperAt g) (oddEdgeA g c j t ht) := by
  have hgb : Encoding.gapBase g.chain c j = (g.chain.shape j).level c := Nat.min_eq_left hAct
  refine ⟨?_, ?_⟩
  · intro r hr1 hr2
    change t ≤ r at hr1
    have hjr : j.val ≤ r := by rcases htRange with rfl | rfl <;> omega
    have hsort := g.chain.sorted j ⟨r, hr2⟩ hjr c
    have hup : Encoding.gapBase g.chain c j ≤ oddUpperCol g r c := by
      unfold oddUpperCol
      rw [dite_eq_left hr2, hgb]
      exact Nat.le_min.mpr ⟨hsort, hAct⟩
    exact Nat.le_trans hup (oddUpperCol_le_upperAt g r c)
  · intro r hr
    change r < t at hr
    have hrk : r < k := Nat.lt_of_lt_of_le hr ht
    have hrj : r ≤ j.val := by rcases htRange with rfl | rfl <;> omega
    have hsort := g.chain.sorted ⟨r, hrk⟩ j hrj c
    have hlo : oddLowerCol g r c ≤ Encoding.gapBase g.chain c j := by
      unfold oddLowerCol
      rw [dite_eq_left hrk, ite_eq_left (Nat.le_trans hsort hAct), hgb]
      exact hsort
    exact Nat.le_trans (oddLowerAt_le_lowerCol g r c) hlo

-- ============================================================================
-- 3. Asymmetric Per-Coordinate QE for Ground Bound `[-12, +8]`
-- ============================================================================

def OddAtomGround {h k : Nat} : DiffAtom h k → Prop
  | .mod2 (.anchor _) _ => True
  | .diff (.anchor _) (.anchor _) c => -12 ≤ c ∧ c ≤ 8
  | _ => False

def Atom1 (L_lo L_hi U_lo U_hi : Int) {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) (.anchor _) c => -12 ≤ c ∧ c ≤ 8
  | .diff (.anchor _) .varY c => L_lo ≤ c ∧ c ≤ L_hi
  | .diff .varY (.anchor _) c => U_lo ≤ c ∧ c ≤ U_hi
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

def OddAtomPhi {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) (.anchor _) c => -12 ≤ c ∧ c ≤ 8
  | .diff (.anchor _) .varY c => -1 ≤ c ∧ c ≤ 3
  | .diff .varY (.anchor _) c => -8 ≤ c ∧ c ≤ 3
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

def OddAtomPsi {h k : Nat} : DiffAtom h k → Prop
  | .mod2 _ _ => True
  | .diff (.anchor _) (.anchor _) c => -9 ≤ c ∧ c ≤ 6
  | .diff (.anchor _) .varZ c => -1 ≤ c ∧ c ≤ 3
  | .diff .varZ (.anchor _) c => -7 ≤ c ∧ c ≤ 3
  | .diff .varZ .varY c => -4 ≤ c ∧ c ≤ 4
  | .diff (.anchor _) .varY c => -1 ≤ c ∧ c ≤ 3
  | .diff .varY (.anchor _) c => -3 ≤ c ∧ c ≤ 0
  | .diff .varY .varY _ => True
  | .diff .varZ .varZ _ => True
  | .diff _ _ _ => False

def OddAtomDZ {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) (.anchor _) c => -9 ≤ c ∧ c ≤ 6
  | .diff (.anchor _) .varY c => -6 ≤ c ∧ c ≤ 7
  | .diff .varY (.anchor _) c => -3 ≤ c ∧ c ≤ 0
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

private def A1LB (L_lo L_hi : Int) {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ L_lo ≤ x.2 ∧ x.2 ≤ L_hi

private def A1UB (U_lo U_hi : Int) {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ U_lo ≤ x.2 ∧ x.2 ≤ U_hi

private theorem splitClause_varY_atom1 {h k : Nat} (L_lo L_hi U_lo U_hi : Int) (p : Bool) :
    ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
      (∀ x ∈ rest, Atom1 L_lo L_hi U_lo U_hi x) →
      (∀ x ∈ lbs0, A1LB L_lo L_hi x) →
      (∀ x ∈ ubs0, A1UB U_lo U_hi x) →
      (∀ x ∈ indep0, OddAtomGround x) →
      ∀ lbs ubs indep, splitClause .varY p rest lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
        (∀ x ∈ lbs, A1LB L_lo L_hi x) ∧
        (∀ x ∈ ubs, A1UB U_lo U_hi x) ∧
        (∀ x ∈ indep, OddAtomGround x) := by
  intro rest
  induction rest with
  | nil =>
    intro lbs0 ubs0 indep0 _ hl hu hi' lbs ubs indep hs
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨hl, hu, hi'⟩
  | cons x xs ih =>
    intro lbs0 ubs0 indep0 hrest hl hu hi' lbs ubs indep hs
    have hx := hrest x (by simp)
    have hxs : ∀ z ∈ xs, Atom1 L_lo L_hi U_lo U_hi z := fun z hz => hrest z (by simp [hz])
    cases x with
    | mod2 t q =>
      simp only [splitClause] at hs
      cases t with
      | anchor α =>
        have hf : (Term.anchor α == (.varY : Term h k)) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs
        exact ih _ _ _ hxs hl hu
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; trivial; exact hi' z hr)
          _ _ _ hs
      | varZ => exact False.elim (hx rfl)
      | varY =>
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
    | diff t1 t2 c =>
      simp only [splitClause] at hs
      cases t1 with
      | varZ => cases t2 <;> simp [Atom1] at hx
      | varY =>
        cases t2 with
        | varZ => simp [Atom1] at hx
        | varY =>
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hs
          split at hs
          · exact ih _ _ _ hxs hl hu hi' _ _ _ hs
          · contradiction
        | anchor β =>
          simp only [Atom1] at hx
          have hxub : A1UB U_lo U_hi (Term.anchor β, c) := ⟨trivial, hx⟩
          have hf2 : (Term.anchor β == (.varY : Term h k)) = false := rfl
          have ht1 : ((.varY : Term h k) == .varY) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
      | anchor α =>
        cases t2 with
        | varZ => simp [Atom1] at hx
        | varY =>
          simp only [Atom1] at hx
          have hxlb : A1LB L_lo L_hi (Term.anchor α, c) := ⟨trivial, hx⟩
          have ht2 : ((.varY : Term h k) == .varY) = true := rfl
          simp only [↓reduceIte, ht2] at hs
          exact ih _ _ _ hxs
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxlb; exact hl z hr)
            hu hi' _ _ _ hs
        | anchor β =>
          simp only [Atom1] at hx
          have hg : OddAtomGround (DiffAtom.diff (Term.anchor α) (Term.anchor β) c) := hx
          have hf2 : (Term.anchor β == (.varY : Term h k)) = false := rfl
          have hf3 : (Term.anchor α == (.varY : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hg; exact hi' z hr)
            _ _ _ hs

private theorem expandLBBranches_varY_atom1 {h k : Nat} {L_lo L_hi U_lo U_hi : Int}
    (hSumLo : -12 ≤ L_lo + U_lo - 1) (hSumHi : L_hi + U_hi ≤ 8) (p : Bool)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, A1LB L_lo L_hi x) (hUbs : ∀ x ∈ ubs, A1UB U_lo U_hi x)
    (hIndep : ∀ a ∈ indep, OddAtomGround a) :
    DNFProp OddAtomGround (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have pair_ok : ∀ (lb ub : Term h k × Int) (d : Int),
        A1LB L_lo L_hi lb → A1UB U_lo U_hi ub → (-1 ≤ d ∧ d ≤ 0) →
        OddAtomGround (DiffAtom.diff lb.1 ub.1 (lb.2 + ub.2 + d)) := by
      rintro ⟨t1, c1⟩ ⟨t2, c2⟩ d ⟨ht1, hc1⟩ ⟨ht2, hc2⟩ hd
      cases t1 with
      | varY | varZ => simp [IsAnchor] at ht1
      | anchor α =>
        cases t2 with
        | varY | varZ => simp [IsAnchor] at ht2
        | anchor β => simp only [OddAtomGround]; omega
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, A1LB L_lo L_hi x) → DNFProp OddAtomGround cls →
        DNFProp OddAtomGround (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hcls
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        have hmod : ∀ q, OddAtomGround (DiffAtom.mod2 x.1 q) := by
          intro q
          cases hx1 : x.1 with
          | anchor _ => trivial
          | varY => simp [A1LB, IsAnchor, hx1] at hx
          | varZ => simp [A1LB, IsAnchor, hx1] at hx
        intro cl hcl a ha
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa using pair_ok x ub 0 hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa [Int.sub_eq_add_neg] using pair_ok x ub (-1) hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

theorem elimVarDNF_varY_atom1 {h k : Nat} {L_lo L_hi U_lo U_hi : Int}
    (hSumLo : -12 ≤ L_lo + U_lo - 1) (hSumHi : L_hi + U_hi ≤ 8)
    {d : List (List (DiffAtom h k))} (hd : DNFProp (Atom1 L_lo L_hi U_lo U_hi) d) :
    DNFProp OddAtomGround (elimVarDNF Term.varY d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause Term.varY p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have hInv := splitClause_varY_atom1 L_lo L_hi U_lo U_hi p cl [] [] [] (hd cl hcl)
      (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_varY_atom1 hSumLo hSumHi p hInv.1 hInv.2.1 hInv.2.2 cl' hmem2 a ha

private def OPsiLB {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 3

private def OPsiUB {h k : Nat} (x : Term h k × Int) : Prop :=
  (IsAnchor x.1 ∧ -7 ≤ x.2 ∧ x.2 ≤ 3) ∨ (x.1 = .varY ∧ -4 ≤ x.2 ∧ x.2 ≤ 4)

private theorem splitClause_varZ_oddPsi {h k : Nat} (p : Bool) :
    ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
      (∀ x ∈ rest, OddAtomPsi x) →
      (∀ x ∈ lbs0, OPsiLB x) →
      (∀ x ∈ ubs0, OPsiUB x) →
      (∀ x ∈ indep0, OddAtomDZ x) →
      ∀ lbs ubs indep, splitClause .varZ p rest lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
        (∀ x ∈ lbs, OPsiLB x) ∧ (∀ x ∈ ubs, OPsiUB x) ∧ (∀ x ∈ indep, OddAtomDZ x) := by
  intro rest
  induction rest with
  | nil =>
    intro lbs0 ubs0 indep0 _ hl hu hi' lbs ubs indep hs
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨hl, hu, hi'⟩
  | cons x xs ih =>
    intro lbs0 ubs0 indep0 hrest hl hu hi' lbs ubs indep hs
    have hx := hrest x (by simp)
    have hxs : ∀ z ∈ xs, OddAtomPsi z := fun z hz => hrest z (by simp [hz])
    cases x with
    | mod2 t q =>
      simp only [splitClause] at hs
      cases t with
      | varZ =>
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
      | anchor α =>
        have hf : (Term.anchor α == (.varZ : Term h k)) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs
        exact ih _ _ _ hxs hl hu
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hr
            · simp [OddAtomDZ]
            · exact hi' z hr)
          _ _ _ hs
      | varY =>
        have hf : ((.varY : Term h k) == .varZ) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs
        exact ih _ _ _ hxs hl hu
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hr
            · simp [OddAtomDZ]
            · exact hi' z hr)
          _ _ _ hs
    | diff t1 t2 c =>
      simp only [splitClause] at hs
      cases t1 with
      | varZ =>
        cases t2 with
        | varZ =>
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hs
          split at hs
          · exact ih _ _ _ hxs hl hu hi' _ _ _ hs
          · contradiction
        | anchor β =>
          simp only [OddAtomPsi] at hx
          have hxub : OPsiUB (Term.anchor β, c) := Or.inl ⟨trivial, hx⟩
          have hf2 : (Term.anchor β == (.varZ : Term h k)) = false := rfl
          have ht1 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
        | varY =>
          simp only [OddAtomPsi] at hx
          have hxub : OPsiUB ((.varY : Term h k), c) := Or.inr ⟨rfl, hx⟩
          have hf2 : ((.varY : Term h k) == .varZ) = false := rfl
          have ht1 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
      | anchor α =>
        cases t2 with
        | varZ =>
          simp only [OddAtomPsi] at hx
          have hxlb : OPsiLB (Term.anchor α, c) := ⟨trivial, hx⟩
          have ht2 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [↓reduceIte, ht2] at hs
          exact ih _ _ _ hxs
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxlb; exact hl z hr)
            hu hi' _ _ _ hs
        | anchor β =>
          simp only [OddAtomPsi] at hx
          have hdz : OddAtomDZ (DiffAtom.diff (Term.anchor α) (Term.anchor β) c) := hx
          have hf2 : (Term.anchor β == (.varZ : Term h k)) = false := rfl
          have hf3 : (Term.anchor α == (.varZ : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs
        | varY =>
          simp only [OddAtomPsi] at hx
          have hdz : OddAtomDZ (DiffAtom.diff (Term.anchor α) .varY c) := by
            simp only [OddAtomDZ]; omega
          have hf2 : ((.varY : Term h k) == .varZ) = false := rfl
          have hf3 : (Term.anchor α == (.varZ : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs
      | varY =>
        cases t2 with
        | varZ => simp [OddAtomPsi] at hx
        | anchor β =>
          simp only [OddAtomPsi] at hx
          have hdz : OddAtomDZ (DiffAtom.diff .varY (Term.anchor β) c) := hx
          have hf2 : (Term.anchor β == (.varZ : Term h k)) = false := rfl
          have hf3 : ((.varY : Term h k) == .varZ) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs
        | varY =>
          have hdz : OddAtomDZ (DiffAtom.diff .varY (.varY : Term h k) c) := trivial
          have hf2 : ((.varY : Term h k) == .varZ) = false := rfl
          simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs

private theorem expandLBBranches_varZ_oddPsi {h k : Nat} (p : Bool)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, OPsiLB x) (hUbs : ∀ x ∈ ubs, OPsiUB x)
    (hIndep : ∀ a ∈ indep, OddAtomDZ a) :
    DNFProp OddAtomDZ (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have pair_ok : ∀ (lb ub : Term h k × Int) (d : Int),
        OPsiLB lb → OPsiUB ub → (-1 ≤ d ∧ d ≤ 0) →
        OddAtomDZ (DiffAtom.diff lb.1 ub.1 (lb.2 + ub.2 + d)) := by
      rintro ⟨t1, c1⟩ ⟨t2, c2⟩ d ⟨ht1, hc1⟩ h2 hd
      cases t1 with
      | varY | varZ => simp [IsAnchor] at ht1
      | anchor α =>
        rcases h2 with ⟨ht2, hc2⟩ | ⟨rfl, hc2⟩
        · cases t2 with
          | varY | varZ => simp [IsAnchor] at ht2
          | anchor β => simp only [OddAtomDZ]; omega
        · simp only [OddAtomDZ]; omega
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, OPsiLB x) → DNFProp OddAtomDZ cls →
        DNFProp OddAtomDZ (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hcls
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        have hmod : ∀ q, OddAtomDZ (DiffAtom.mod2 x.1 q) := by
          intro q
          cases hx1 : x.1 with
          | anchor _ => simp [OddAtomDZ]
          | varY => simp [OddAtomDZ]
          | varZ => simp [OPsiLB, IsAnchor, hx1] at hx
        intro cl hcl a ha
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa using pair_ok x ub 0 hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa [Int.sub_eq_add_neg] using pair_ok x ub (-1) hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

theorem elimVarDNF_varZ_oddPsi {h k : Nat} {d : List (List (DiffAtom h k))}
    (hd : DNFProp OddAtomPsi d) : DNFProp OddAtomDZ (elimVarDNF Term.varZ d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause Term.varZ p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have hInv := splitClause_varZ_oddPsi p cl [] [] [] (hd cl hcl)
      (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_varZ_oddPsi p hInv.1 hInv.2.1 hInv.2.2 cl' hmem2 a ha

theorem odd_clipping_ground_atom {h k : Nat} {lo hi K : Nat → Nat} (n : Nat → Nat)
    {a : DiffAtom h k} (hAnch : AtomAnchors lo hi a) (hG : OddAtomGround a)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 12 ≤ 2 * (K r : Int)) :
    evalAtom n 0 0 a ↔ evalAtom (clipVecPer K n) 0 0 a := by
  cases a with
  | diff t1 t2 c =>
    cases t1 with
    | anchor α =>
      cases t2 with
      | anchor β =>
        simp only [evalAtom, evalTerm]
        exact clipping_preserves_anchor_diff_per (C_lo := 12) (C_hi := 8)
          n α β hAnch.1 hAnch.2 hG
          (fun r hr => ⟨hK r hr, by have := hK r hr; omega⟩)
      | varY | varZ => simp [OddAtomGround] at hG
    | varY | varZ => simp [OddAtomGround] at hG
  | mod2 t p =>
    cases t with
    | anchor α => simp only [evalAtom, evalTerm, clipping_preserves_anchor_mod2_per K n α]
    | varY | varZ => simp [OddAtomGround] at hG

theorem odd_clipping_ground_dnf {h k : Nat} {lo hi K : Nat → Nat} (n : Nat → Nat)
    {d : List (List (DiffAtom h k))}
    (hAnch : DNFProp (AtomAnchors lo hi) d) (hG : DNFProp OddAtomGround d)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 12 ≤ 2 * (K r : Int)) :
    evalDNF n 0 0 d ↔ evalDNF (clipVecPer K n) 0 0 d := by
  constructor
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h =>
      (odd_clipping_ground_atom n (hAnch cl hcl a h) (hG cl hcl a h) hK).mp (ha a h)⟩
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h =>
      (odd_clipping_ground_atom n (hAnch cl hcl a h) (hG cl hcl a h) hK).mpr (ha a h)⟩

theorem odd_clipping_ground_iff {h k : Nat} {lo hi K : Nat → Nat} (n : Nat → Nat)
    (e : BExpr h k)
    (hAnch : ExprDNFProp (AtomAnchors lo hi) true e)
    (hG : ExprDNFProp OddAtomGround true e)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 12 ≤ 2 * (K r : Int)) :
    evalBExpr n 0 0 e ↔ evalBExpr (clipVecPer K n) 0 0 e := by
  rw [← (eval_toDNF_both n 0 0 e).1, ← (eval_toDNF_both (clipVecPer K n) 0 0 e).1]
  exact odd_clipping_ground_dnf n (dnfProp_toDNF_both.1 hAnch) (dnfProp_toDNF_both.1 hG) hK

theorem odd_clipping_exists1_iff {h k : Nat} {lo hi K : Nat → Nat}
    {L_lo L_hi U_lo U_hi : Int}
    (hSumLo : -12 ≤ L_lo + U_lo - 1) (hSumHi : L_hi + U_hi ≤ 8)
    (n : Nat → Nat) (e : BExpr h k)
    (hAnch : ExprDNFProp (AtomAnchors lo hi) true e)
    (hGood : ExprDNFProp (Atom1 L_lo L_hi U_lo U_hi) true e)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 12 ≤ 2 * (K r : Int)) :
    (∃ y : Int, evalBExpr n y 0 e) ↔ (∃ y : Int, evalBExpr (clipVecPer K n) y 0 e) := by
  let dY := toDNFPos e
  let dG := elimVarDNF Term.varY dY
  have hGAnch : DNFProp (AtomAnchors lo hi) dG :=
    elimVarDNF_keeps_anchors Term.varY (dnfProp_toDNF_both.1 hAnch)
  have hGGood : DNFProp OddAtomGround dG :=
    elimVarDNF_varY_atom1 hSumLo hSumHi (dnfProp_toDNF_both.1 hGood)
  have hEquiv (m : Nat → Nat) : (∃ y : Int, evalBExpr m y 0 e) ↔ evalDNF m 0 0 dG := by
    calc
      (∃ y : Int, evalBExpr m y 0 e) ↔ (∃ y : Int, evalDNF m y 0 dY) :=
        exists_congr fun y => (eval_toDNF_both m y 0 e).1.symm
      _ ↔ evalDNF m 0 0 dG := elimVarDNF_varY_sound m dY
  rw [hEquiv n, hEquiv (clipVecPer K n)]
  exact odd_clipping_ground_dnf n hGAnch hGGood hK

theorem odd_clipping_forall_exists_iff {h k : Nat} {lo hi K : Nat → Nat}
    (n : Nat → Nat) (Phi Psi : BExpr h k)
    (hPhiAnch : ExprDNFProp (AtomAnchors lo hi) true Phi)
    (hPsiAnch : ExprDNFProp (AtomAnchors lo hi) true Psi)
    (hPhiGood : ExprDNFProp OddAtomPhi true Phi)
    (hPsiGood : ExprDNFProp OddAtomPsi true Psi)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 12 ≤ 2 * (K r : Int)) :
    (∀ y : Int, evalBExpr n y 0 Phi → ∃ z : Int, evalBExpr n y z Psi) ↔
    (∀ y : Int, evalBExpr (clipVecPer K n) y 0 Phi →
      ∃ z : Int, evalBExpr (clipVecPer K n) y z Psi) := by
  let dZ := elimVarDNF Term.varZ (toDNFPos Psi)
  have hdZ_anch : DNFProp (AtomAnchors lo hi) dZ :=
    elimVarDNF_keeps_anchors Term.varZ (dnfProp_toDNF_both.1 hPsiAnch)
  have hdZ_good : DNFProp OddAtomDZ dZ :=
    elimVarDNF_varZ_oddPsi (dnfProp_toDNF_both.1 hPsiGood)
  have hdZ_eval (m : Nat → Nat) (y : Int) :
      (∃ z : Int, evalBExpr m y z Psi) ↔ evalDNF m y 0 dZ := by
    calc
      (∃ z : Int, evalBExpr m y z Psi) ↔ (∃ z : Int, evalDNF m y z (toDNFPos Psi)) :=
        exists_congr fun z => (eval_toDNF_both m y z Psi).1.symm
      _ ↔ evalDNF m y 0 dZ := elimVarDNF_varZ_sound m y (toDNFPos Psi)
  let badExpr : BExpr h k := .conj Phi (.neg (dnfToBExpr dZ))
  have hBadAnch : ExprDNFProp (AtomAnchors lo hi) true badExpr :=
    ⟨hPhiAnch, exprDNFProp_dnfToBExpr_neg (dnfProp_mono (fun _ => atomAnchors_negAtom) hdZ_anch)⟩
  have hPhiToA1 : ∀ a : DiffAtom h k, OddAtomPhi a → Atom1 (-1) 3 (-8) 5 a := by
    intro a ha
    cases a with
    | mod2 t q => exact ha
    | diff t1 t2 c =>
      cases t1 <;> cases t2 <;> simp only [OddAtomPhi, Atom1] at ha ⊢ <;> first | exact ha | omega
  have hNegDZToA1 : ∀ a : DiffAtom h k, OddAtomDZ a → Atom1 (-1) 3 (-8) 5 (negAtom a) := by
    intro a ha
    cases a with
    | mod2 t q => exact ha
    | diff t1 t2 c =>
      cases t1 <;> cases t2 <;> simp only [OddAtomDZ, negAtom, Atom1] at ha ⊢ <;> first | exact ha | omega
  have hBadGood : ExprDNFProp (Atom1 (-1) 3 (-8) 5) true badExpr :=
    ⟨exprDNFProp_mono hPhiToA1 hPhiGood,
      exprDNFProp_dnfToBExpr_neg (dnfProp_mono hNegDZToA1 hdZ_good)⟩
  have hEquiv (m : Nat → Nat) :
      (∀ y : Int, evalBExpr m y 0 Phi → ∃ z : Int, evalBExpr m y z Psi) ↔
      ¬ (∃ y : Int, evalBExpr m y 0 badExpr) := by
    constructor
    · rintro h ⟨y, h1, h2⟩
      exact h2 ((eval_dnfToBExpr m y 0 dZ).mpr ((hdZ_eval m y).mp (h y h1)))
    · intro hn y h1
      exact Classical.byContradiction fun h2 =>
        hn ⟨y, h1, fun h3 => h2 ((hdZ_eval m y).mpr ((eval_dnfToBExpr m y 0 dZ).mp h3))⟩
  rw [hEquiv n, hEquiv (clipVecPer K n)]
  exact not_congr (odd_clipping_exists1_iff (by omega) (by omega) n badExpr hBadAnch hBadGood hK)

-- ============================================================================
-- 4. Static Threat Anchor Lemma & Full Clipping Theorem for `OddPairLeaf`
-- ============================================================================

noncomputable section

private theorem evalAnchor_zero {h k : Nat} (n : Nat → Nat) :
    evalAnchor n (oddZeroA h k) = 0 := by
  simp [oddZeroA, evalAnchor, sumPrefix]

private theorem evalAnchor_ceil {h k : Nat} (n : Nat → Nat) :
    evalAnchor n (oddCeilA h k) = (Encoding.ceiling h k n 0 : Int) := by
  simp [oddCeilA, evalAnchor, Encoding.ceiling]

private theorem evalAnchor_old {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col)
    (x : Nat) (hx : x ≤ h) :
    evalAnchor n (oddOldA g c x hx) = (Encoding.rowOf g.chain n c x : Int) := by
  simp only [oddOldA, evalAnchor, Encoding.rowOf_anchor]
  omega

private theorem evalAnchor_top {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    evalAnchor n (oddTopA g c) = (Encoding.rowOf g.chain n c (g.base.ht c) : Int) :=
  evalAnchor_old g n c (g.base.ht c) (g.fits c)

private theorem evalAnchor_edge {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col)
    (j : Fin k) (t : Nat) (ht : t ≤ k) :
    evalAnchor n (oddEdgeA g c j t ht) =
      (Encoding.gapBase g.chain c j + 2 * sumPrefix n t : Int) := by
  simp only [oddEdgeA, evalAnchor]

private theorem evalTerm_anchor {h k : Nat} (n : Nat → Nat) (y z : Int) (α : Anchor h k) :
    evalTerm n y z (.anchor α) = evalAnchor n α := rfl

private def bFlag {h k : Nat} (P : Prop) : BExpr h k :=
  open Classical in if P then .tt else .ff

private def bAny {h k : Nat} {α : Type} : List α → (α → BExpr h k) → BExpr h k
  | [], _ => .ff
  | x :: xs, f => .disj (f x) (bAny xs f)

private def bAll {h k : Nat} {α : Type} : List α → (α → BExpr h k) → BExpr h k
  | [], _ => .tt
  | x :: xs, f => .conj (f x) (bAll xs f)

private def bLe {h k : Nat} (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) : BExpr h k :=
  .atom (.diff t1 t2 (o2 - o1))

private def bLt {h k : Nat} (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) : BExpr h k :=
  .atom (.diff t1 t2 (o2 - o1 - 1))

private def bEq {h k : Nat} (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) : BExpr h k :=
  .conj (bLe t1 o1 t2 o2) (bLe t2 o2 t1 o1)

private def shiftPar (off : Int) (par : Bool) : Bool :=
  if off % 2 == 0 then par else !par

private def bMod2 {h k : Nat} (t : Term h k) (off : Int) (par : Bool) : BExpr h k :=
  .atom (.mod2 t (shiftPar off par))

private theorem eval_bFlag {h k : Nat} (n : Nat → Nat) (y z : Int) (P : Prop) :
    evalBExpr n y z (bFlag P : BExpr h k) ↔ P := by
  classical
  unfold bFlag
  by_cases hp : P <;> simp [hp, evalBExpr]

private theorem eval_bAny {h k : Nat} {α : Type} (n : Nat → Nat) (y z : Int)
    (xs : List α) (f : α → BExpr h k) :
    evalBExpr n y z (bAny xs f) ↔ ∃ x ∈ xs, evalBExpr n y z (f x) := by
  induction xs with
  | nil => simp [bAny, evalBExpr]
  | cons a rest ih =>
    simp only [bAny, evalBExpr, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hfx⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, hfx⟩
    · rintro ⟨x, rfl | hx, hfx⟩
      · exact Or.inl hfx
      · exact Or.inr ⟨x, hx, hfx⟩

private theorem eval_bAll {h k : Nat} {α : Type} (n : Nat → Nat) (y z : Int)
    (xs : List α) (f : α → BExpr h k) :
    evalBExpr n y z (bAll xs f) ↔ ∀ x ∈ xs, evalBExpr n y z (f x) := by
  induction xs with
  | nil => simp [bAll, evalBExpr]
  | cons a rest ih =>
    simp only [bAll, evalBExpr, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, hr⟩ x (rfl | hx)
      · exact ha
      · exact hr x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

private theorem eval_bLe {h k : Nat} (n : Nat → Nat) (y z : Int)
    (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) :
    evalBExpr n y z (bLe t1 o1 t2 o2) ↔ evalTerm n y z t1 + o1 ≤ evalTerm n y z t2 + o2 := by
  simp only [bLe, evalBExpr, evalAtom]
  omega

private theorem eval_bLt {h k : Nat} (n : Nat → Nat) (y z : Int)
    (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) :
    evalBExpr n y z (bLt t1 o1 t2 o2) ↔ evalTerm n y z t1 + o1 < evalTerm n y z t2 + o2 := by
  simp only [bLt, evalBExpr, evalAtom]
  omega

private theorem eval_bEq {h k : Nat} (n : Nat → Nat) (y z : Int)
    (t1 : Term h k) (o1 : Int) (t2 : Term h k) (o2 : Int) :
    evalBExpr n y z (bEq t1 o1 t2 o2) ↔ evalTerm n y z t1 + o1 = evalTerm n y z t2 + o2 := by
  simp only [bEq, evalBExpr, eval_bLe]
  omega

private theorem eval_bMod2 {h k : Nat} (n : Nat → Nat) (y z : Int)
    (t : Term h k) (off : Int) (par : Bool) :
    evalBExpr n y z (bMod2 t off par) ↔ (evalTerm n y z t + off) % 2 = if par then 1 else 0 := by
  simp only [bMod2, evalBExpr, evalAtom, shiftPar]
  cases par <;> by_cases h0 : off % 2 = 0 <;> simp [h0] <;> omega

private theorem edp_bFlag {h k : Nat} {P : DiffAtom h k → Prop} {pos : Bool} (Q : Prop) :
    ExprDNFProp P pos (bFlag Q : BExpr h k) := by
  classical
  unfold bFlag; by_cases hq : Q <;> simp [hq, ExprDNFProp]

private theorem edp_bAny {h k : Nat} {α : Type} {P : DiffAtom h k → Prop} {pos : Bool}
    {xs : List α} {f : α → BExpr h k} (hf : ∀ x ∈ xs, ExprDNFProp P pos (f x)) :
    ExprDNFProp P pos (bAny xs f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨hf a (by simp), ih fun x hx => hf x (by simp [hx])⟩

private theorem edp_bAll {h k : Nat} {α : Type} {P : DiffAtom h k → Prop} {pos : Bool}
    {xs : List α} {f : α → BExpr h k} (hf : ∀ x ∈ xs, ExprDNFProp P pos (f x)) :
    ExprDNFProp P pos (bAll xs f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨hf a (by simp), ih fun x hx => hf x (by simp [hx])⟩

private theorem edp_bLe_anch {h k : Nat} {lo hi : Nat → Nat} {pos : Bool}
    {t1 t2 : Term h k} {o1 o2 : Int}
    (h1 : TermAnchors lo hi t1) (h2 : TermAnchors lo hi t2) :
    ExprDNFProp (AtomAnchors lo hi) pos (bLe t1 o1 t2 o2) := by
  cases pos
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h2⟩

private theorem edp_bLt_anch {h k : Nat} {lo hi : Nat → Nat} {pos : Bool}
    {t1 t2 : Term h k} {o1 o2 : Int}
    (h1 : TermAnchors lo hi t1) (h2 : TermAnchors lo hi t2) :
    ExprDNFProp (AtomAnchors lo hi) pos (bLt t1 o1 t2 o2) := by
  cases pos
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h2⟩

private theorem edp_bEq_anch {h k : Nat} {lo hi : Nat → Nat} {pos : Bool}
    {t1 t2 : Term h k} {o1 o2 : Int}
    (h1 : TermAnchors lo hi t1) (h2 : TermAnchors lo hi t2) :
    ExprDNFProp (AtomAnchors lo hi) pos (bEq t1 o1 t2 o2) :=
  ⟨edp_bLe_anch h1 h2, edp_bLe_anch h2 h1⟩

private theorem edp_bMod2_anch {h k : Nat} {lo hi : Nat → Nat} {pos : Bool}
    {t : Term h k} {off : Int} {par : Bool}
    (ht : TermAnchors lo hi t) :
    ExprDNFProp (AtomAnchors lo hi) pos (bMod2 t off par) := by
  cases pos <;> exact ht

-- Stone & static-threat BExpr encodings

private def inkExpr {h k : Nat} (g : OddFrame h k) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .disj
    (bAny (Encoding.fins (g.base.ht c)).xs fun i =>
      .conj (bFlag (g.base.stoneB c i.val = true))
        (bEq t off (.anchor (oddOldA g c i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits c)))) 0))
    (bAny (Encoding.fins k).xs fun j =>
      open Classical in
      if (g.chain.shape j).level c ≤ g.base.ht c then
        .conj (bLe (.anchor (oddEdgeA g c j j.val (Nat.le_of_lt j.isLt))) 0 t off)
          (.conj (bLt t off (.anchor (oddEdgeA g c j (j.val + 1) j.isLt)) 0)
            (.disj
              (.conj (bMod2 t off true) (bFlag ((g.chain.shape j).oddBlack c = true)))
              (.conj (bMod2 t off false) (bFlag ((g.chain.shape j).evenBlack c = true)))))
      else .ff)

private def blackExpr {h k : Nat} (g : OddFrame h k) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .conj (bLe (.anchor (oddZeroA h k)) 0 t off)
    (.conj (bLt t off (.anchor (oddTopA g c)) 0) (inkExpr g c t off))

private def whiteExpr {h k : Nat} (g : OddFrame h k) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .conj (bLe (.anchor (oddZeroA h k)) 0 t off)
    (.conj (bLt t off (.anchor (oddTopA g c)) 0) (.neg (inkExpr g c t off)))

private def staticThreatExpr {h k : Nat} (g : OddFrame h k) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .conj (bLe (.anchor (oddTopA g c)) 0 t off)
    (.conj (bLt t off (.anchor (oddCeilA h k)) 0)
      (bAny Encoding.lines.xs fun a =>
        bAny (Encoding.fins 4).xs fun j0 =>
          .conj (bFlag (a.col j0 = c))
            (.conj (bLe (.anchor (oddZeroA h k)) (a.dy j0 : Int) t off)
              (bAll (Encoding.fins 4).xs fun j =>
                if j = j0 then .tt
                else blackExpr g (a.col j) t (off - (a.dy j0 : Int) + (a.dy j : Int))))))

private theorem eval_inkExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (c : Col) (t : Term h k) (off : Int) (hNonneg : 0 ≤ evalTerm n y z t + off) :
    evalBExpr n y z (inkExpr g c t off) ↔
      Encoding.ink g.chain n c (evalTerm n y z t + off).toNat := by
  classical
  simp only [inkExpr, evalBExpr, eval_bAny, eval_bFlag, eval_bEq, evalTerm_anchor, Encoding.ink]
  apply or_congr
  · constructor
    · rintro ⟨i, _, hst, heq⟩
      rw [evalAnchor_old] at heq
      exact ⟨i, hst, by omega⟩
    · rintro ⟨i, hst, heq⟩
      refine ⟨i, (Encoding.fins _).mem i, hst, ?_⟩
      rw [evalAnchor_old]; omega
  · constructor
    · rintro ⟨j, _, hj⟩
      by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
      · rw [ite_eq_left hAct] at hj
        simp only [evalBExpr, eval_bLe, eval_bLt, eval_bMod2, eval_bFlag, evalTerm_anchor,
          evalAnchor_edge, Bool.false_eq_true, ↓reduceIte] at hj
        rcases hj with ⟨hlo, hhi, hpar⟩
        refine ⟨j, hAct, by omega, by omega, ?_⟩
        rcases hpar with ⟨h1, hb⟩ | ⟨h0, hb⟩
        · exact Or.inl ⟨by omega, hb⟩
        · exact Or.inr ⟨by omega, hb⟩
      · rw [ite_eq_right hAct] at hj; cases hj
    · rintro ⟨j, hAct, hlo, hhi, hpar⟩
      refine ⟨j, (Encoding.fins k).mem j, ?_⟩
      rw [ite_eq_left hAct]
      simp only [evalBExpr, eval_bLe, eval_bLt, eval_bMod2, eval_bFlag, evalTerm_anchor,
        evalAnchor_edge, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rcases hpar with ⟨h1, hb⟩ | ⟨h0, hb⟩
      · exact Or.inl ⟨by omega, hb⟩
      · exact Or.inr ⟨by omega, hb⟩

private theorem eval_blackExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (c : Col) (t : Term h k) (off : Int) :
    evalBExpr n y z (blackExpr g c t off) ↔
      0 ≤ evalTerm n y z t + off ∧ cellIsBlack (g.cols n) c (evalTerm n y z t + off).toNat = true := by
  simp only [blackExpr, evalBExpr, eval_bLe, eval_bLt, evalTerm_anchor, evalAnchor_zero, evalAnchor_top,
    g.cellIsBlack_iff]
  constructor
  · rintro ⟨h0, hlt, hink⟩
    have hnn : 0 ≤ evalTerm n y z t + off := by omega
    refine ⟨hnn, by omega, (eval_inkExpr g n y z c t off hnn).mp hink⟩
  · rintro ⟨hnn, hlt, hink⟩
    exact ⟨by omega, by omega, (eval_inkExpr g n y z c t off hnn).mpr hink⟩

private theorem eval_whiteExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (c : Col) (t : Term h k) (off : Int) :
    evalBExpr n y z (whiteExpr g c t off) ↔
      0 ≤ evalTerm n y z t + off ∧ cellIsWhite (g.cols n) c (evalTerm n y z t + off).toNat = true := by
  simp only [whiteExpr, evalBExpr, eval_bLe, eval_bLt, evalTerm_anchor, evalAnchor_zero, evalAnchor_top,
    g.cellIsWhite_iff]
  constructor
  · rintro ⟨h0, hlt, hno⟩
    have hnn : 0 ≤ evalTerm n y z t + off := by omega
    refine ⟨hnn, by omega, fun hi => hno ((eval_inkExpr g n y z c t off hnn).mpr hi)⟩
  · rintro ⟨hnn, hlt, hno⟩
    exact ⟨by omega, by omega, fun hi => hno ((eval_inkExpr g n y z c t off hnn).mp hi)⟩

private theorem eval_staticThreatExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (c : Col) (t : Term h k) (off : Int) :
    evalBExpr n y z (staticThreatExpr g c t off) ↔
      0 ≤ evalTerm n y z t + off ∧
      StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c (evalTerm n y z t + off).toNat := by
  simp only [staticThreatExpr, evalBExpr, eval_bLe, eval_bLt, eval_bAny, eval_bAll, eval_bFlag,
    evalTerm_anchor, evalAnchor_top, evalAnchor_ceil, evalAnchor_zero]
  constructor
  · rintro ⟨htop, hceil, a, _, j0, _, hcol, hdy, hall⟩
    have hnn : 0 ≤ evalTerm n y z t + off := by omega
    refine ⟨hnn, ?_, ?_, a.win ((evalTerm n y z t + off).toNat - a.dy j0), j0, ?_, ?_, ?_⟩
    · rw [g.cols_len]; omega
    · omega
    · simpa only [Encoding.win_col] using hcol
    · simp only [Encoding.win_row]; omega
    · intro j hj
      have hjv := hall j ((Encoding.fins 4).mem j)
      rw [ite_eq_right hj] at hjv
      have hb := (eval_blackExpr g n y z (a.col j) t (off - (a.dy j0 : Int) + (a.dy j : Int))).mp hjv
      have hrowEq : (evalTerm n y z t + (off - (a.dy j0 : Int) + (a.dy j : Int))).toNat =
          (evalTerm n y z t + off).toNat - a.dy j0 + a.dy j := by omega
      simpa only [Encoding.win_col, Encoding.win_row, hrowEq] using hb.2
  · rintro ⟨hnn, htop, hceil, w, j0, hcol, hrow, hall⟩
    rw [g.cols_len] at htop
    obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
    simp only [Encoding.win_col, Encoding.win_row] at hcol hrow
    refine ⟨by omega, by omega, a, Encoding.lines.mem a, j0, (Encoding.fins 4).mem j0, hcol,
      by omega, fun j _ => ?_⟩
    by_cases hjj0 : j = j0
    · rw [ite_eq_left hjj0]; trivial
    · rw [ite_eq_right hjj0]
      apply (eval_blackExpr g n y z (a.col j) t (off - (a.dy j0 : Int) + (a.dy j : Int))).mpr
      have hrowEq : (evalTerm n y z t + (off - (a.dy j0 : Int) + (a.dy j : Int))).toNat =
          baseY + a.dy j := by omega
      refine ⟨by omega, ?_⟩
      rw [hrowEq]
      simpa only [Encoding.win_col, Encoding.win_row] using hall j hjj0

-- Anchor-range & atom-bound proofs for `inkExpr`, `blackExpr`, `whiteExpr`, `staticThreatExpr`

private theorem edp_inkExpr_anch {h k : Nat} (g : OddFrame h k) (c : Col)
    (t : Term h k) (off : Int) (pos : Bool)
    (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) pos (inkExpr g c t off) := by
  classical
  refine ⟨edp_bAny fun i _ => ⟨edp_bFlag _, edp_bEq_anch ht (oddAnchorRange_old g c i.val (Nat.le_of_lt i.isLt) _)⟩,
    edp_bAny fun j _ => ?_⟩
  by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
  · rw [ite_eq_left hAct]
    refine ⟨edp_bLe_anch (oddAnchorRange_edge g c j j.val _ hAct (Or.inl rfl)) ht,
      edp_bLt_anch ht (oddAnchorRange_edge g c j (j.val + 1) _ hAct (Or.inr rfl)),
      ⟨⟨edp_bMod2_anch ht, edp_bFlag _⟩, ⟨edp_bMod2_anch ht, edp_bFlag _⟩⟩⟩
  · rw [ite_eq_right hAct]; trivial

private theorem edp_blackExpr_anch {h k : Nat} (g : OddFrame h k) (c : Col)
    (t : Term h k) (off : Int) (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true (blackExpr g c t off) :=
  ⟨edp_bLe_anch (oddAnchorRange_zero g) ht, edp_bLt_anch ht (oddAnchorRange_top g c),
    edp_inkExpr_anch g c t off true ht⟩

private theorem edp_whiteExpr_anch {h k : Nat} (g : OddFrame h k) (c : Col)
    (t : Term h k) (off : Int) (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true (whiteExpr g c t off) :=
  ⟨edp_bLe_anch (oddAnchorRange_zero g) ht, edp_bLt_anch ht (oddAnchorRange_top g c),
    edp_inkExpr_anch g c t off false ht⟩

private theorem edp_staticThreatExpr_anch {h k : Nat} (g : OddFrame h k) (c : Col)
    (t : Term h k) (off : Int) (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true (staticThreatExpr g c t off) := by
  refine ⟨edp_bLe_anch (oddAnchorRange_top g c) ht, edp_bLt_anch ht (oddAnchorRange_ceil g),
    edp_bAny fun a _ => edp_bAny fun j0 _ =>
      ⟨edp_bFlag _, edp_bLe_anch (oddAnchorRange_zero g) ht, edp_bAll fun j _ => ?_⟩⟩
  by_cases hjj0 : j = j0
  · rw [ite_eq_left hjj0]; trivial
  · rw [ite_eq_right hjj0]; exact edp_blackExpr_anch g (a.col j) t _ ht

private theorem edp_blackExpr_ground {h k : Nat} (g : OddFrame h k) (c : Col)
    (α : Anchor h k) (off : Int) (hLo : -7 ≤ off) (hHi : off ≤ 8) :
    ExprDNFProp OddAtomGround true (blackExpr g c (.anchor α) off) := by
  classical
  refine ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
    by simp [bLt, ExprDNFProp, OddAtomGround]; omega,
    ⟨edp_bAny fun i _ => ⟨edp_bFlag _, ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
        by simp [bLe, ExprDNFProp, OddAtomGround]; omega⟩⟩,
      edp_bAny fun j _ => ?_⟩⟩
  by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
  · rw [ite_eq_left hAct]
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
      by simp [bLt, ExprDNFProp, OddAtomGround]; omega,
      ⟨⟨trivial, edp_bFlag _⟩, ⟨trivial, edp_bFlag _⟩⟩⟩
  · rw [ite_eq_right hAct]; trivial

private theorem edp_staticThreatExpr_ground {h k : Nat} (g : OddFrame h k) (c : Col)
    (α : Anchor h k) (off : Int) (hLo : -4 ≤ off) (hHi : off ≤ 5) :
    ExprDNFProp OddAtomGround true (staticThreatExpr g c (.anchor α) off) := by
  refine ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
    by simp [bLt, ExprDNFProp, OddAtomGround]; omega,
    edp_bAny fun a _ => edp_bAny fun j0 _ =>
      ⟨edp_bFlag _, by have := Encoding.dy_le a j0; simp [bLe, ExprDNFProp, OddAtomGround]; omega,
        edp_bAll fun j _ => ?_⟩⟩
  by_cases hjj0 : j = j0
  · rw [ite_eq_left hjj0]; trivial
  · rw [ite_eq_right hjj0]
    have h1 := Encoding.dy_le a j0
    have h2 := Encoding.dy_le a j
    exact edp_blackExpr_ground g (a.col j) α _ (by omega) (by omega)

private theorem edp_blackExpr_varY_a1 {h k : Nat} (g : OddFrame h k) (c : Col)
    {L_lo L_hi U_lo U_hi off : Int}
    (h1 : L_lo ≤ off) (h2 : off ≤ L_hi) (h3 : U_lo ≤ -off - 1) (h4 : -off ≤ U_hi) :
    ExprDNFProp (Atom1 L_lo L_hi U_lo U_hi) true (blackExpr g c .varY off) := by
  classical
  refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
    by simp [bLt, ExprDNFProp, Atom1]; omega,
    ⟨edp_bAny fun i _ => ⟨edp_bFlag _, ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
        by simp [bLe, ExprDNFProp, Atom1]; omega⟩⟩,
      edp_bAny fun j _ => ?_⟩⟩
  by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
  · rw [ite_eq_left hAct]
    refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
      by simp [bLt, ExprDNFProp, Atom1]; omega,
      ⟨⟨by simp [bMod2, ExprDNFProp, Atom1], edp_bFlag _⟩,
       ⟨by simp [bMod2, ExprDNFProp, Atom1], edp_bFlag _⟩⟩⟩
  · rw [ite_eq_right hAct]; trivial

private theorem edp_whiteExpr_varY_a1 {h k : Nat} (g : OddFrame h k) (c : Col)
    {L_lo L_hi U_lo U_hi off : Int}
    (h1 : L_lo ≤ off - 1) (h2 : off ≤ L_hi) (h3 : U_lo ≤ -off - 1) (h4 : -off - 1 ≤ U_hi) :
    ExprDNFProp (Atom1 L_lo L_hi U_lo U_hi) true (whiteExpr g c .varY off) := by
  classical
  refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
    by simp [bLt, ExprDNFProp, Atom1]; omega,
    ⟨edp_bAny fun i _ => ⟨edp_bFlag _, ⟨by simp [bLe, ExprDNFProp, negAtom, Atom1]; omega,
        by simp [bLe, ExprDNFProp, negAtom, Atom1]; omega⟩⟩,
      edp_bAny fun j _ => ?_⟩⟩
  by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
  · rw [ite_eq_left hAct]
    refine ⟨by simp [bLe, ExprDNFProp, negAtom, Atom1]; omega,
      by simp [bLt, ExprDNFProp, negAtom, Atom1]; omega,
      ⟨⟨by simp [bMod2, ExprDNFProp, negAtom, Atom1], edp_bFlag _⟩,
       ⟨by simp [bMod2, ExprDNFProp, negAtom, Atom1], edp_bFlag _⟩⟩⟩
  · rw [ite_eq_right hAct]; trivial

private theorem edp_staticThreatExpr_varY {h k : Nat} (g : OddFrame h k) (c : Col)
    (off : Int) (hLo : 0 ≤ off) (hHi : off ≤ 1) :
    ExprDNFProp (Atom1 (-3) 4 (-5) 3) true (staticThreatExpr g c .varY off) := by
  refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
    by simp [bLt, ExprDNFProp, Atom1]; omega,
    edp_bAny fun a _ => edp_bAny fun j0 _ =>
      ⟨edp_bFlag _, by have := Encoding.dy_le a j0; simp [bLe, ExprDNFProp, Atom1]; omega,
        edp_bAll fun j _ => ?_⟩⟩
  by_cases hjj0 : j = j0
  · rw [ite_eq_left hjj0]; trivial
  · rw [ite_eq_right hjj0]
    have h1 := Encoding.dy_le a j0
    have h2 := Encoding.dy_le a j
    exact edp_blackExpr_varY_a1 g (a.col j) (by omega) (by omega) (by omega) (by omega)

-- Static Threat Anchor Lemmas

private theorem ink_shift_down2 {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col)
    {j : Fin k} {y : Nat} (hAct : (g.chain.shape j).level c ≤ g.base.ht c)
    (hLo : Encoding.gapBase g.chain c j + 2 * sumPrefix n j.val + 2 ≤ y)
    (hHi : y < Encoding.gapBase g.chain c j + 2 * sumPrefix n (j.val + 1))
    (hPar : (y % 2 = 1 ∧ (g.chain.shape j).oddBlack c = true) ∨
            (y % 2 ≠ 1 ∧ (g.chain.shape j).evenBlack c = true)) :
    Encoding.ink g.chain n c (y - 2) := by
  refine Or.inr ⟨j, hAct, by omega, by omega, ?_⟩
  rcases hPar with ⟨h1, hb⟩ | ⟨h0, hb⟩
  · exact Or.inl ⟨by omega, hb⟩
  · exact Or.inr ⟨by omega, hb⟩

private theorem threat_anchor_or_shift {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (c : Col) (r : Nat)
    (hThr : StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c r) :
    (∃ (α : Anchor h k) (d : Int),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -3 ≤ d ∧ d ≤ 4 ∧
      (r : Int) = evalAnchor n α + d) ∨
    (2 ≤ r ∧
      ((g.cols n c).length ≤ r - 2 →
        StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c (r - 2))) := by
  classical
  obtain ⟨_, hltH, w, j0, hcol, hrow, hall⟩ := hThr
  obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
  simp only [Encoding.win_col, Encoding.win_row] at hcol hrow
  have hdy0 := Encoding.dy_le a j0
  by_cases hSmall : r < a.dy j0 + 2
  · left
    refine ⟨oddZeroA h k, (r : Int), oddAnchorRange_zero g, by omega, by omega, ?_⟩
    rw [evalAnchor_zero]; omega
  -- Check if any Black stone j ≠ j0 is anchored (old stone OR within 2 of a gap start)
  let Anchored (j : Fin 4) : Prop :=
    j ≠ j0 ∧
    ∃ (α : Anchor h k) (d : Int),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -3 ≤ d ∧ d ≤ 4 ∧
      (r : Int) = evalAnchor n α + d
  by_cases hEx : ∃ j : Fin 4, Anchored j
  · obtain ⟨_, _, α, d, hR, h1, h2, hEq⟩ := hEx
    exact Or.inl ⟨α, d, hR, h1, h2, hEq⟩
  · right
    refine ⟨by omega, fun hGeTop => ?_⟩
    refine ⟨hGeTop, by omega, a.win (baseY - 2), j0, ?_, ?_, ?_⟩
    · simpa only [Encoding.win_col] using hcol
    · simp only [Encoding.win_row]; omega
    · intro j hj
      have hdyj := Encoding.dy_le a j
      have hblk := (g.cellIsBlack_iff n (a.col j) (baseY + a.dy j)).mp
        (by simpa only [Encoding.win_col, Encoding.win_row] using hall j hj)
      rcases hblk.2 with ⟨i, _, hiEq⟩ | ⟨idx, hAct, hLo, hHi, hPar⟩
      · exfalso
        apply hEx
        refine ⟨j, hj, oddOldA g (a.col j) i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits _)),
          (a.dy j0 : Int) - (a.dy j : Int),
          oddAnchorRange_old g (a.col j) i.val (Nat.le_of_lt i.isLt) _,
          by omega, by omega, ?_⟩
        rw [evalAnchor_old]; omega
      · by_cases hNear : baseY + a.dy j < Encoding.gapBase g.chain (a.col j) idx + 2 * sumPrefix n idx.val + 2
        · exfalso
          apply hEx
          let α := oddEdgeA g (a.col j) idx idx.val (Nat.le_of_lt idx.isLt)
          refine ⟨j, hj, α,
            ((baseY + a.dy j : Int) - evalAnchor n α) + ((a.dy j0 : Int) - (a.dy j : Int)),
            oddAnchorRange_edge g (a.col j) idx idx.val _ hAct (Or.inl rfl),
            ?_, ?_, ?_⟩
          · rw [evalAnchor_edge]; omega
          · rw [evalAnchor_edge]; omega
          · omega
        · simp only [Encoding.win_col, Encoding.win_row]
          apply (g.cellIsBlack_iff n (a.col j) (baseY - 2 + a.dy j)).mpr
          have hSub : baseY - 2 + a.dy j = (baseY + a.dy j) - 2 := by omega
          rw [hSub]
          exact ⟨by omega, ink_shift_down2 g n (a.col j) hAct (by omega) hHi hPar⟩

private theorem staticThreat_anchor_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (c : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool) (r : Nat)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hLOff : L_off ≤ 2)
    (hLGeTop : evalAnchor n (oddTopA g c) ≤ evalAnchor n L_base + L_off)
    (hGeL : evalAnchor n L_base + L_off ≤ (r : Int))
    (hPar : r % 2 = if par then 1 else 0)
    (hThr : StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c r)
    (hMin : ∀ y < r, evalAnchor n L_base + L_off ≤ (y : Int) →
      y % 2 = (if par then 1 else 0) →
      ¬ StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c y) :
    ∃ (α : Anchor h k) (d : Int),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -3 ≤ d ∧ d ≤ 4 ∧
      (r : Int) = evalAnchor n α + d := by
  by_cases hLow : (r : Int) < evalAnchor n L_base + L_off + 2
  · exact ⟨L_base, (r : Int) - evalAnchor n L_base, hLRange, by omega, by omega, by omega⟩
  · rcases threat_anchor_or_shift g n c r hThr with hAnch | ⟨hGe2, hShift⟩
    · exact hAnch
    · exfalso
      have hTop : (g.cols n c).length ≤ r - 2 := by
        rw [g.cols_len]; rw [evalAnchor_top] at hLGeTop; omega
      exact hMin (r - 2) (by omega) (by omega) (by omega) (hShift hTop)

private theorem stackedThreat_anchor_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (dcol : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool) (r : Nat)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hLOff : L_off ≤ 2)
    (hLGeTop : evalAnchor n (oddTopA g dcol) ≤ evalAnchor n L_base + L_off)
    (hGeL : evalAnchor n L_base + L_off ≤ (r : Int))
    (hPar : r % 2 = if par then 1 else 0)
    (hThr0 : StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol r)
    (hThr1 : StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (r + 1))
    (hMin : ∀ y < r, evalAnchor n L_base + L_off ≤ (y : Int) →
      y % 2 = (if par then 1 else 0) →
      ¬ (StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol y ∧
         StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (y + 1))) :
    ∃ (α : Anchor h k) (d : Int),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -4 ≤ d ∧ d ≤ 4 ∧
      (r : Int) = evalAnchor n α + d := by
  by_cases hLow : (r : Int) < evalAnchor n L_base + L_off + 2
  · exact ⟨L_base, (r : Int) - evalAnchor n L_base, hLRange, by omega, by omega, by omega⟩
  · rcases threat_anchor_or_shift g n dcol r hThr0 with ⟨α, d, hR, h1, h2, hEq⟩ | ⟨hGe2, hS0⟩
    · exact ⟨α, d, hR, by omega, h2, hEq⟩
    · rcases threat_anchor_or_shift g n dcol (r + 1) hThr1 with ⟨α, d, hR, h1, h2, hEq⟩ | ⟨_, hS1⟩
      · exact ⟨α, d - 1, hR, by omega, by omega, by omega⟩
      · exfalso
        have hTop : (g.cols n dcol).length ≤ r - 2 := by
          rw [g.cols_len]; rw [evalAnchor_top] at hLGeTop; omega
        have hEq1 : r + 1 - 2 = r - 2 + 1 := by omega
        have h1' := hS1 (by omega)
        rw [hEq1] at h1'
        exact hMin (r - 2) (by omega) (by omega) (by omega) ⟨hS0 hTop, h1'⟩

-- Helper: transport `firstMatching` of single or stacked static threat under `clipVecPer (oddTightK g)`

private theorem threat_exists_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (c : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool)
    (U_base : Anchor h k) (U_off : Int)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hURange : AnchorRange (oddLowerAt g) (oddUpperAt g) U_base)
    (hLOff : L_off ≤ 2) (hULo : -4 ≤ U_off) (hUHi : U_off ≤ 4) :
    (∃ y : Nat, evalAnchor n L_base + L_off ≤ (y : Int) ∧ (y : Int) < evalAnchor n U_base + U_off ∧
      y % 2 = (if par then 1 else 0) ∧
      StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c y) ↔
    (∃ y : Nat, evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤ (y : Int) ∧
      (y : Int) < evalAnchor (clipVecPer (oddTightK g) n) U_base + U_off ∧
      y % 2 = (if par then 1 else 0) ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) c y) := by
  let e : BExpr h k :=
    .conj (bLe (.anchor L_base) (L_off : Int) .varY 0)
      (.conj (bLt .varY 0 (.anchor U_base) U_off)
        (.conj (bMod2 .varY 0 par) (staticThreatExpr g c .varY 0)))
  have hEval (m : Nat → Nat) :
      (∃ y : Int, evalBExpr m y 0 e) ↔
      (∃ y : Nat, evalAnchor m L_base + L_off ≤ (y : Int) ∧ (y : Int) < evalAnchor m U_base + U_off ∧
        y % 2 = (if par then 1 else 0) ∧
        StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) c y) := by
    constructor
    · rintro ⟨y, hlo, hhi, hpar, hthr⟩
      simp only [eval_bLe, eval_bLt, eval_bMod2, evalTerm, eval_staticThreatExpr, Int.add_zero] at hlo hhi hpar hthr
      have hnn : 0 ≤ y := hthr.1
      refine ⟨y.toNat, by omega, by omega, ?_, hthr.2⟩
      cases par <;> simp at hpar ⊢ <;> omega
    · rintro ⟨y, hlo, hhi, hpar, hthr⟩
      refine ⟨(y : Int), ?_, ?_, ?_, ?_⟩
      · simp only [eval_bLe, evalTerm]; omega
      · simp only [eval_bLt, evalTerm]; omega
      · simp only [eval_bMod2, evalTerm]; cases par <;> simp at hpar ⊢ <;> omega
      · apply (eval_staticThreatExpr g m (y : Int) 0 c .varY 0).mpr
        simpa [evalTerm] using hthr
  rw [← hEval n, ← hEval (clipVecPer (oddTightK g) n)]
  apply odd_clipping_exists1_iff (L_lo := -3) (L_hi := 4) (U_lo := -5) (U_hi := 3)
    (by omega) (by omega) n e
  · exact ⟨edp_bLe_anch hLRange trivial, edp_bLt_anch trivial hURange,
      edp_bMod2_anch trivial, edp_staticThreatExpr_anch g c .varY 0 trivial⟩
  · refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
      by simp [bLt, ExprDNFProp, Atom1]; omega,
      by simp [bMod2, ExprDNFProp, Atom1],
      edp_staticThreatExpr_varY g c 0 (by omega) (by omega)⟩
  · intro r _; exact oddTightK_bound g r

private theorem stacked_exists_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (dcol : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool)
    (U_base : Anchor h k) (U_off : Int)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hURange : AnchorRange (oddLowerAt g) (oddUpperAt g) U_base)
    (hLOff : L_off ≤ 2) (hULo : -4 ≤ U_off) (hUHi : U_off ≤ 4) :
    (∃ y : Nat, evalAnchor n L_base + L_off ≤ (y : Int) ∧ (y : Int) < evalAnchor n U_base + U_off ∧
      y % 2 = (if par then 1 else 0) ∧
      StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol y ∧
      StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (y + 1)) ↔
    (∃ y : Nat, evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤ (y : Int) ∧
      (y : Int) < evalAnchor (clipVecPer (oddTightK g) n) U_base + U_off ∧
      y % 2 = (if par then 1 else 0) ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol y ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol (y + 1)) := by
  let e : BExpr h k :=
    .conj (bLe (.anchor L_base) (L_off : Int) .varY 0)
      (.conj (bLt .varY 0 (.anchor U_base) U_off)
        (.conj (bMod2 .varY 0 par)
          (.conj (staticThreatExpr g dcol .varY 0) (staticThreatExpr g dcol .varY 1))))
  have hEval (m : Nat → Nat) :
      (∃ y : Int, evalBExpr m y 0 e) ↔
      (∃ y : Nat, evalAnchor m L_base + L_off ≤ (y : Int) ∧ (y : Int) < evalAnchor m U_base + U_off ∧
        y % 2 = (if par then 1 else 0) ∧
        StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) dcol y ∧
        StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) dcol (y + 1)) := by
    constructor
    · rintro ⟨y, hlo, hhi, hpar, hthr0, hthr1⟩
      simp only [eval_bLe, eval_bLt, eval_bMod2, evalTerm, eval_staticThreatExpr, Int.add_zero] at hlo hhi hpar hthr0 hthr1
      have hnn : 0 ≤ y := hthr0.1
      have hEq1 : (y + 1).toNat = y.toNat + 1 := by omega
      refine ⟨y.toNat, by omega, by omega, ?_, hthr0.2, hEq1 ▸ hthr1.2⟩
      cases par <;> simp at hpar ⊢ <;> omega
    · rintro ⟨y, hlo, hhi, hpar, hthr0, hthr1⟩
      refine ⟨(y : Int), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [eval_bLe, evalTerm]; omega
      · simp only [eval_bLt, evalTerm]; omega
      · simp only [eval_bMod2, evalTerm]; cases par <;> simp at hpar ⊢ <;> omega
      · apply (eval_staticThreatExpr g m (y : Int) 0 dcol .varY 0).mpr
        simpa [evalTerm] using hthr0
      · apply (eval_staticThreatExpr g m (y : Int) 0 dcol .varY 1).mpr
        have hEq1 : ((y : Int) + 1).toNat = y + 1 := by omega
        exact ⟨by simp [evalTerm]; omega, by simpa only [evalTerm, hEq1] using hthr1⟩
  rw [← hEval n, ← hEval (clipVecPer (oddTightK g) n)]
  apply odd_clipping_exists1_iff (L_lo := -3) (L_hi := 4) (U_lo := -5) (U_hi := 3)
    (by omega) (by omega) n e
  · exact ⟨edp_bLe_anch hLRange trivial, edp_bLt_anch trivial hURange,
      edp_bMod2_anch trivial, edp_staticThreatExpr_anch g dcol .varY 0 trivial,
      edp_staticThreatExpr_anch g dcol .varY 1 trivial⟩
  · refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
      by simp [bLt, ExprDNFProp, Atom1]; omega,
      by simp [bMod2, ExprDNFProp, Atom1],
      edp_staticThreatExpr_varY g dcol 0 (by omega) (by omega),
      edp_staticThreatExpr_varY g dcol 1 (by omega) (by omega)⟩
  · intro r _; exact oddTightK_bound g r

private theorem threat_point_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (c : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool)
    (α : Anchor h k) (d : Int)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hARange : AnchorRange (oddLowerAt g) (oddUpperAt g) α)
    (hLOff : L_off ≤ 2) (hLo : -4 ≤ d) (hHi : d ≤ 4) :
    (evalAnchor n L_base + L_off ≤ evalAnchor n α + d ∧
     evalAnchor n α + d < Encoding.ceiling h k n 0 ∧
     (evalAnchor n α + d) % 2 = (if par then 1 else 0) ∧
     StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c (evalAnchor n α + d).toNat) ↔
    (evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤
       evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
     evalAnchor (clipVecPer (oddTightK g) n) α + d <
       Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
     (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = (if par then 1 else 0) ∧
     StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
       (g.cols (clipVecPer (oddTightK g) n)) c
       (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat) := by
  let e : BExpr h k :=
    .conj (bLe (.anchor L_base) (L_off : Int) (.anchor α) d)
      (.conj (bLt (.anchor α) d (.anchor (oddCeilA h k)) 0)
        (.conj (bMod2 (.anchor α) d par) (staticThreatExpr g c (.anchor α) d)))
  have hEval (m : Nat → Nat) :
      evalBExpr m 0 0 e ↔
      (evalAnchor m L_base + L_off ≤ evalAnchor m α + d ∧
       evalAnchor m α + d < Encoding.ceiling h k m 0 ∧
       (evalAnchor m α + d) % 2 = (if par then 1 else 0) ∧
       StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) c (evalAnchor m α + d).toNat) := by
    simp only [e, evalBExpr, eval_bLe, eval_bLt, eval_bMod2, eval_staticThreatExpr,
      evalTerm, evalAnchor_ceil, Int.add_zero]
    constructor
    · rintro ⟨h1, h2, h3, _, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have h0 : 0 ≤ evalAnchor m L_base := by unfold evalAnchor; omega
      exact ⟨h1, h2, h3, by omega, h4⟩
  rw [← hEval n, ← hEval (clipVecPer (oddTightK g) n)]
  apply odd_clipping_ground_iff n e
  · exact ⟨edp_bLe_anch hLRange hARange, edp_bLt_anch hARange (oddAnchorRange_ceil g),
      edp_bMod2_anch hARange, edp_staticThreatExpr_anch g c (.anchor α) d hARange⟩
  · exact ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
      by simp [bLt, ExprDNFProp, OddAtomGround]; omega,
      trivial, edp_staticThreatExpr_ground g c α d hLo (by omega)⟩
  · intro r _; exact oddTightK_bound g r

private theorem stacked_point_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (dcol : Col) (L_base : Anchor h k) (L_off : Nat) (par : Bool)
    (α : Anchor h k) (d : Int)
    (hLRange : AnchorRange (oddLowerAt g) (oddUpperAt g) L_base)
    (hARange : AnchorRange (oddLowerAt g) (oddUpperAt g) α)
    (hLOff : L_off ≤ 2) (hLo : -4 ≤ d) (hHi : d ≤ 4) :
    (evalAnchor n L_base + L_off ≤ evalAnchor n α + d ∧
     evalAnchor n α + d < Encoding.ceiling h k n 0 ∧
     (evalAnchor n α + d) % 2 = (if par then 1 else 0) ∧
     StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (evalAnchor n α + d).toNat ∧
     StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol ((evalAnchor n α + d).toNat + 1)) ↔
    (evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤
       evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
     evalAnchor (clipVecPer (oddTightK g) n) α + d <
       Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
     (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = (if par then 1 else 0) ∧
     StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
       (g.cols (clipVecPer (oddTightK g) n)) dcol
       (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat ∧
     StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
       (g.cols (clipVecPer (oddTightK g) n)) dcol
       ((evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat + 1)) := by
  let e : BExpr h k :=
    .conj (bLe (.anchor L_base) (L_off : Int) (.anchor α) d)
      (.conj (bLt (.anchor α) d (.anchor (oddCeilA h k)) 0)
        (.conj (bMod2 (.anchor α) d par)
          (.conj (staticThreatExpr g dcol (.anchor α) d)
            (staticThreatExpr g dcol (.anchor α) (d + 1)))))
  have hEval (m : Nat → Nat) :
      evalBExpr m 0 0 e ↔
      (evalAnchor m L_base + L_off ≤ evalAnchor m α + d ∧
       evalAnchor m α + d < Encoding.ceiling h k m 0 ∧
       (evalAnchor m α + d) % 2 = (if par then 1 else 0) ∧
       StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) dcol (evalAnchor m α + d).toNat ∧
       StaticBlackThreat (Encoding.ceiling h k m 0) (g.cols m) dcol ((evalAnchor m α + d).toNat + 1)) := by
    simp only [e, evalBExpr, eval_bLe, eval_bLt, eval_bMod2, eval_staticThreatExpr,
      evalTerm, evalAnchor_ceil, Int.add_zero]
    constructor
    · rintro ⟨h1, h2, h3, ⟨hnn0, h4⟩, ⟨_, h5⟩⟩
      have hEq1 : (evalAnchor m α + (d + 1)).toNat = (evalAnchor m α + d).toNat + 1 := by omega
      exact ⟨h1, h2, h3, h4, hEq1 ▸ h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have h0 : 0 ≤ evalAnchor m L_base := by unfold evalAnchor; omega
      have hEq1 : (evalAnchor m α + (d + 1)).toNat = (evalAnchor m α + d).toNat + 1 := by omega
      exact ⟨h1, h2, h3, ⟨by omega, h4⟩, ⟨by omega, hEq1.symm ▸ h5⟩⟩
  rw [← hEval n, ← hEval (clipVecPer (oddTightK g) n)]
  apply odd_clipping_ground_iff n e
  · exact ⟨edp_bLe_anch hLRange hARange, edp_bLt_anch hARange (oddAnchorRange_ceil g),
      edp_bMod2_anch hARange, edp_staticThreatExpr_anch g dcol (.anchor α) d hARange,
      edp_staticThreatExpr_anch g dcol (.anchor α) (d + 1) hARange⟩
  · exact ⟨by simp [bLe, ExprDNFProp, OddAtomGround]; omega,
      by simp [bLt, ExprDNFProp, OddAtomGround]; omega,
      trivial, edp_staticThreatExpr_ground g dcol α d hLo (by omega),
      edp_staticThreatExpr_ground g dcol α (d + 1) (by omega) (by omega)⟩
  · intro r _; exact oddTightK_bound g r

-- Representation of `capOther`, `bstar`, `stacked2A`, `stacked2B` across `n` and `clipVecPer (oddTightK g) n`

private def startOff {h k : Nat} (g : OddFrame h k) (c : Col) : Nat :=
  if g.base.ht c % 2 = 1 then 0 else 1

private theorem startRow_cols_eq {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    startRow (g.cols n) c = Encoding.rowOf g.chain n c (g.base.ht c) + startOff g c := by
  unfold startRow startOff
  rw [g.cols_parity, g.cols_len]
  by_cases ho : g.base.ht c % 2 = 1 <;> simp [ho]

private def RepCap {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    Option (Anchor h k × Int) → Prop
  | none => capOtherOpt (Encoding.ceiling h k n 0) (g.cols n) c = none
  | some (α, d) =>
    AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -3 ≤ d ∧ d ≤ 4 ∧
    ∃ r, capOtherOpt (Encoding.ceiling h k n 0) (g.cols n) c = some r ∧
      (r : Int) = evalAnchor n α + d

private theorem repCap_val {h k : Nat} {g : OddFrame h k} {n : Nat → Nat} {c : Col}
    {v : Option (Anchor h k × Int)} (hv : RepCap g n c v) :
    match v with
    | none => capOther (Encoding.ceiling h k n 0) (g.cols n) c = Encoding.ceiling h k n 0
    | some (α, d) =>
      capOther (Encoding.ceiling h k n 0) (g.cols n) c < Encoding.ceiling h k n 0 ∧
      (capOther (Encoding.ceiling h k n 0) (g.cols n) c : Int) = evalAnchor n α + d := by
  cases v with
  | none =>
    have hnone : capOtherOpt (Encoding.ceiling h k n 0) (g.cols n) c = none := hv
    simp [capOther, hnone]
  | some ad =>
    rcases ad with ⟨α, d⟩
    obtain ⟨_, _, _, r, hr, hEq⟩ := hv
    have hlt := ((firstMatching_some _ _ _).mp hr).1
    simp only [capOther, hr, Option.getD_some]
    exact ⟨hlt, hEq⟩

private theorem capOther_clip_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col) :
    ∃ v : Option (Anchor h k × Int), RepCap g n c v ∧ RepCap g (clipVecPer (oddTightK g) n) c v := by
  let L_base := oddTopA g c
  let L_off := startOff g c + 1
  have hLOff : L_off ≤ 2 := by unfold L_off startOff; split <;> omega
  have hStart (m : Nat → Nat) : (startRow (g.cols m) c + 1 : Int) = evalAnchor m L_base + L_off := by
    rw [startRow_cols_eq, evalAnchor_top]; omega
  cases hCap' : capOtherOpt (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) c with
  | none =>
    refine ⟨none, ?_, hCap'⟩
    have hNone' := (firstMatching_none _ _).mp hCap'
    apply (firstMatching_none _ _).mpr
    intro y hy
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at ht
    have hEx : ∃ y : Nat, evalAnchor n L_base + L_off ≤ (y : Int) ∧
        (y : Int) < evalAnchor n (oddCeilA h k) + 0 ∧
        y % 2 = 0 ∧ StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c y := by
      refine ⟨y, ?_, ?_, ht.1.2, ht.2⟩
      · rw [← hStart n]; omega
      · rw [evalAnchor_ceil]; omega
    obtain ⟨y', hlo', hhi', hpar', hthr'⟩ :=
      (threat_exists_clip_iff g n c L_base L_off false (oddCeilA h k) 0
        (oddAnchorRange_top g c) (oddAnchorRange_ceil g) hLOff (by omega) (by omega)).mp hEx
    rw [evalAnchor_ceil] at hhi'
    have hf := hNone' y' (by omega)
    have htrue : (decide (startRow (g.cols (clipVecPer (oddTightK g) n)) c + 1 ≤ y' ∧ y' % 2 = 0) &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) c y') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      exact ⟨⟨by have := hStart (clipVecPer (oddTightK g) n); omega, hpar'⟩, hthr'⟩
    rw [htrue] at hf; cases hf
  | some r' =>
    obtain ⟨hr'Lt, hr'P, hr'Min⟩ := (firstMatching_some _ _ _).mp hCap'
    simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hr'P
    have hMin' : ∀ y < r', evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤ (y : Int) → y % 2 = 0 →
        ¬ StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) c y := by
      intro y hy hge hpar hthr
      have hf := hr'Min y hy
      have ht : (decide (startRow (g.cols (clipVecPer (oddTightK g) n)) c + 1 ≤ y ∧ y % 2 = 0) &&
          isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
            (g.cols (clipVecPer (oddTightK g) n)) c y) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
        exact ⟨⟨by have := hStart (clipVecPer (oddTightK g) n); omega, hpar⟩, hthr⟩
      rw [ht] at hf; cases hf
    obtain ⟨α, d, hAR, hdLo, hdHi, hEq'⟩ :=
      staticThreat_anchor_exists g (clipVecPer (oddTightK g) n) c L_base L_off false r'
        (oddAnchorRange_top g c) hLOff
        (by dsimp only [L_base]; omega)
        (by have := hStart (clipVecPer (oddTightK g) n); omega) hr'P.1.2 hr'P.2 hMin'
    have hPt' : evalAnchor (clipVecPer (oddTightK g) n) L_base + L_off ≤
          evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
        evalAnchor (clipVecPer (oddTightK g) n) α + d <
          Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
        (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = 0 ∧
        StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) c
          (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat := by
      have hToNat : (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat = r' := by omega
      rw [hToNat]
      exact ⟨by have := hStart (clipVecPer (oddTightK g) n); omega, by omega, by omega, hr'P.2⟩
    have hPt := (threat_point_clip_iff g n c L_base L_off false α d
      (oddAnchorRange_top g c) hAR hLOff (by omega) hdHi).mpr hPt'
    have hNoLess : ∀ y : Nat, y < (evalAnchor n α + d).toNat →
        evalAnchor n L_base + L_off ≤ (y : Int) → y % 2 = 0 →
        ¬ StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) c y := by
      intro y hy hlo hpar hthr
      have hEx' := (threat_exists_clip_iff g n c L_base L_off false α d
        (oddAnchorRange_top g c) hAR hLOff (by omega) hdHi).mp
        ⟨y, hlo, by omega, hpar, hthr⟩
      obtain ⟨y', hlo', hhi', hpar', hthr'⟩ := hEx'
      exact hMin' y' (by omega) hlo' hpar' hthr'
    have h0 : 0 ≤ evalAnchor n L_base := by unfold evalAnchor; omega
    have hnn : 0 ≤ evalAnchor n α + d := by have := hPt.1; omega
    have hCap : capOtherOpt (Encoding.ceiling h k n 0) (g.cols n) c = some (evalAnchor n α + d).toNat := by
      apply (firstMatching_some _ _ _).mpr
      refine ⟨by omega, ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
        have hParN : (evalAnchor n α + d) % 2 = 0 := hPt.2.2.1
        exact ⟨⟨by have := hStart n; omega, by omega⟩, hPt.2.2.2⟩
      · intro y hy
        apply Bool.eq_false_iff.mpr
        intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at ht
        exact hNoLess y hy (by have := hStart n; omega) ht.1.2 ht.2
    exact ⟨some (α, d), ⟨hAR, hdLo, hdHi, (evalAnchor n α + d).toNat, hCap, by omega⟩,
      ⟨hAR, hdLo, hdHi, r', hCap', hEq'⟩⟩

private theorem bstar_clip_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (cstar : Col)
    {b' : Nat} (hB' : bstarOpt (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) cstar = some b') :
    ∃ (α : Anchor h k) (d : Int) (b : Nat),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -3 ≤ d ∧ d ≤ 4 ∧
      (b' : Int) = evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      (b : Int) = evalAnchor n α + d ∧
      bstarOpt (Encoding.ceiling h k n 0) (g.cols n) cstar = some b := by
  let L_base := oddTopA g cstar
  have hStart (m : Nat → Nat) : ((g.cols m cstar).length + 1 : Int) = evalAnchor m L_base + (1 : Nat) := by
    rw [g.cols_len, evalAnchor_top]; rfl
  obtain ⟨hb'Lt, hb'P, hb'Min⟩ := (firstMatching_some _ _ _).mp hB'
  simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hb'P
  have hMin' : ∀ y < b', evalAnchor (clipVecPer (oddTightK g) n) L_base + (1 : Nat) ≤ (y : Int) → y % 2 = 1 →
      ¬ StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar y := by
    intro y hy hge hpar hthr
    have hf := hb'Min y hy
    have ht : (decide ((g.cols (clipVecPer (oddTightK g) n) cstar).length + 1 ≤ y ∧ y % 2 = 1) &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) cstar y) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      exact ⟨⟨by have := hStart (clipVecPer (oddTightK g) n); omega, hpar⟩, hthr⟩
    rw [ht] at hf; cases hf
  obtain ⟨α, d, hAR, hdLo, hdHi, hEq'⟩ :=
    staticThreat_anchor_exists g (clipVecPer (oddTightK g) n) cstar L_base 1 true b'
      (oddAnchorRange_top g cstar) (by omega)
      (by dsimp only [L_base]; omega)
      (by have := hStart (clipVecPer (oddTightK g) n); omega) hb'P.1.2 hb'P.2 hMin'
  have hPt' : evalAnchor (clipVecPer (oddTightK g) n) L_base + (1 : Nat) ≤
        evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      evalAnchor (clipVecPer (oddTightK g) n) α + d <
        Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
      (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = 1 ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar
        (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat := by
    have hToNat : (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat = b' := by omega
    rw [hToNat]
    exact ⟨by have := hStart (clipVecPer (oddTightK g) n); omega, by omega, by omega, hb'P.2⟩
  have hPt := (threat_point_clip_iff g n cstar L_base 1 true α d
    (oddAnchorRange_top g cstar) hAR (by omega) (by omega) hdHi).mpr hPt'
  have hNoLess : ∀ y : Nat, y < (evalAnchor n α + d).toNat →
      evalAnchor n L_base + (1 : Nat) ≤ (y : Int) → y % 2 = 1 →
      ¬ StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) cstar y := by
    intro y hy hlo hpar hthr
    have hEx' := (threat_exists_clip_iff g n cstar L_base 1 true α d
      (oddAnchorRange_top g cstar) hAR (by omega) (by omega) hdHi).mp
      ⟨y, hlo, by omega, hpar, hthr⟩
    obtain ⟨y', hlo', hhi', hpar', hthr'⟩ := hEx'
    exact hMin' y' (by omega) hlo' hpar' hthr'
  have h0 : 0 ≤ evalAnchor n L_base := by unfold evalAnchor; omega
  have hnn : 0 ≤ evalAnchor n α + d := by have := hPt.1; omega
  have hB : bstarOpt (Encoding.ceiling h k n 0) (g.cols n) cstar = some (evalAnchor n α + d).toNat := by
    apply (firstMatching_some _ _ _).mpr
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      have hParN : (evalAnchor n α + d) % 2 = 1 := hPt.2.2.1
      exact ⟨⟨by have := hStart n; omega, by omega⟩, hPt.2.2.2⟩
    · intro y hy
      apply Bool.eq_false_iff.mpr
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at ht
      exact hNoLess y hy (by have := hStart n; omega) ht.1.2 ht.2
  exact ⟨α, d, (evalAnchor n α + d).toNat, hAR, hdLo, hdHi, hEq', by omega, hB⟩

private theorem stacked2A_clip_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (dcol : Col)
    {b' : Nat} (hB' : stacked2AOpt (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) dcol = some b') :
    ∃ (α : Anchor h k) (d : Int) (b : Nat),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -4 ≤ d ∧ d ≤ 4 ∧
      (b' : Int) = evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      (b : Int) = evalAnchor n α + d ∧
      stacked2AOpt (Encoding.ceiling h k n 0) (g.cols n) dcol = some b := by
  let L_base := oddTopA g dcol
  have hStart (m : Nat → Nat) : ((g.cols m dcol).length : Int) = evalAnchor m L_base + (0 : Nat) := by
    rw [g.cols_len, evalAnchor_top]; omega
  obtain ⟨hb'Lt, hb'P, hb'Min⟩ := (firstMatching_some _ _ _).mp hB'
  simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hb'P
  have hMin' : ∀ y < b', evalAnchor (clipVecPer (oddTightK g) n) L_base + (0 : Nat) ≤ (y : Int) → y % 2 = 1 →
      ¬ (StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol y ∧
         StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol (y + 1)) := by
    intro y hy hge hpar ⟨ht0, ht1⟩
    have hf := hb'Min y hy
    have ht : (decide ((g.cols (clipVecPer (oddTightK g) n) dcol).length ≤ y ∧ y % 2 = 1) &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol y &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol (y + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      exact ⟨⟨⟨by have := hStart (clipVecPer (oddTightK g) n); omega, hpar⟩, ht0⟩, ht1⟩
    rw [ht] at hf; cases hf
  obtain ⟨α, d, hAR, hdLo, hdHi, hEq'⟩ :=
    stackedThreat_anchor_exists g (clipVecPer (oddTightK g) n) dcol L_base 0 true b'
      (oddAnchorRange_top g dcol) (by omega)
      (by dsimp only [L_base]; omega)
      (by have := hStart (clipVecPer (oddTightK g) n); omega) hb'P.1.1.2 hb'P.1.2 hb'P.2 hMin'
  have hPt' : evalAnchor (clipVecPer (oddTightK g) n) L_base + (0 : Nat) ≤
        evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      evalAnchor (clipVecPer (oddTightK g) n) α + d <
        Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
      (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = 1 ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol
        (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol
        ((evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat + 1) := by
    have hToNat : (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat = b' := by omega
    rw [hToNat]
    exact ⟨by have := hStart (clipVecPer (oddTightK g) n); omega, by omega, by omega, hb'P.1.2, hb'P.2⟩
  have hPt := (stacked_point_clip_iff g n dcol L_base 0 true α d
    (oddAnchorRange_top g dcol) hAR (by omega) hdLo hdHi).mpr hPt'
  have hNoLess : ∀ y : Nat, y < (evalAnchor n α + d).toNat →
      evalAnchor n L_base + (0 : Nat) ≤ (y : Int) → y % 2 = 1 →
      ¬ (StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol y ∧
         StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (y + 1)) := by
    intro y hy hlo hpar ⟨ht0, ht1⟩
    have hEx' := (stacked_exists_clip_iff g n dcol L_base 0 true α d
      (oddAnchorRange_top g dcol) hAR (by omega) hdLo hdHi).mp
      ⟨y, hlo, by omega, hpar, ht0, ht1⟩
    obtain ⟨y', hlo', hhi', hpar', ht0', ht1'⟩ := hEx'
    exact hMin' y' (by omega) hlo' hpar' ⟨ht0', ht1'⟩
  have h0 : 0 ≤ evalAnchor n L_base := by unfold evalAnchor; omega
  have hnn : 0 ≤ evalAnchor n α + d := by have := hPt.1; omega
  have hB : stacked2AOpt (Encoding.ceiling h k n 0) (g.cols n) dcol = some (evalAnchor n α + d).toNat := by
    apply (firstMatching_some _ _ _).mpr
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      have hParN : (evalAnchor n α + d) % 2 = 1 := hPt.2.2.1
      exact ⟨⟨⟨by have := hStart n; omega, by omega⟩, hPt.2.2.2.1⟩, hPt.2.2.2.2⟩
    · intro y hy
      apply Bool.eq_false_iff.mpr
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at ht
      exact hNoLess y hy (by have := hStart n; omega) ht.1.1.2 ⟨ht.1.2, ht.2⟩
  exact ⟨α, d, (evalAnchor n α + d).toNat, hAR, hdLo, hdHi, hEq', by omega, hB⟩

private theorem stacked2B_clip_exists {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (dcol : Col)
    {b' : Nat} (hB' : stacked2BOpt (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) dcol = some b') :
    ∃ (α : Anchor h k) (d : Int) (b : Nat),
      AnchorRange (oddLowerAt g) (oddUpperAt g) α ∧ -4 ≤ d ∧ d ≤ 4 ∧
      (b' : Int) = evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      (b : Int) = evalAnchor n α + d ∧
      stacked2BOpt (Encoding.ceiling h k n 0) (g.cols n) dcol = some b := by
  let L_base := oddTopA g dcol
  have hStart (m : Nat → Nat) : ((g.cols m dcol).length + 1 : Int) = evalAnchor m L_base + (1 : Nat) := by
    rw [g.cols_len, evalAnchor_top]; rfl
  obtain ⟨hb'Lt, hb'P, hb'Min⟩ := (firstMatching_some _ _ _).mp hB'
  simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hb'P
  have hMin' : ∀ y < b', evalAnchor (clipVecPer (oddTightK g) n) L_base + (1 : Nat) ≤ (y : Int) → y % 2 = 0 →
      ¬ (StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol y ∧
         StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol (y + 1)) := by
    intro y hy hge hpar ⟨ht0, ht1⟩
    have hf := hb'Min y hy
    have ht : (decide ((g.cols (clipVecPer (oddTightK g) n) dcol).length + 1 ≤ y ∧ y % 2 = 0) &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol y &&
        isStaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
          (g.cols (clipVecPer (oddTightK g) n)) dcol (y + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      exact ⟨⟨⟨by have := hStart (clipVecPer (oddTightK g) n); omega, hpar⟩, ht0⟩, ht1⟩
    rw [ht] at hf; cases hf
  obtain ⟨α, d, hAR, hdLo, hdHi, hEq'⟩ :=
    stackedThreat_anchor_exists g (clipVecPer (oddTightK g) n) dcol L_base 1 false b'
      (oddAnchorRange_top g dcol) (by omega)
      (by dsimp only [L_base]; omega)
      (by have := hStart (clipVecPer (oddTightK g) n); omega) hb'P.1.1.2 hb'P.1.2 hb'P.2 hMin'
  have hPt' : evalAnchor (clipVecPer (oddTightK g) n) L_base + (1 : Nat) ≤
        evalAnchor (clipVecPer (oddTightK g) n) α + d ∧
      evalAnchor (clipVecPer (oddTightK g) n) α + d <
        Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0 ∧
      (evalAnchor (clipVecPer (oddTightK g) n) α + d) % 2 = 0 ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol
        (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat ∧
      StaticBlackThreat (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) dcol
        ((evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat + 1) := by
    have hToNat : (evalAnchor (clipVecPer (oddTightK g) n) α + d).toNat = b' := by omega
    rw [hToNat]
    exact ⟨by have := hStart (clipVecPer (oddTightK g) n); omega, by omega, by omega, hb'P.1.2, hb'P.2⟩
  have hPt := (stacked_point_clip_iff g n dcol L_base 1 false α d
    (oddAnchorRange_top g dcol) hAR (by omega) hdLo hdHi).mpr hPt'
  have hNoLess : ∀ y : Nat, y < (evalAnchor n α + d).toNat →
      evalAnchor n L_base + (1 : Nat) ≤ (y : Int) → y % 2 = 0 →
      ¬ (StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol y ∧
         StaticBlackThreat (Encoding.ceiling h k n 0) (g.cols n) dcol (y + 1)) := by
    intro y hy hlo hpar ⟨ht0, ht1⟩
    have hEx' := (stacked_exists_clip_iff g n dcol L_base 1 false α d
      (oddAnchorRange_top g dcol) hAR (by omega) hdLo hdHi).mp
      ⟨y, hlo, by omega, hpar, ht0, ht1⟩
    obtain ⟨y', hlo', hhi', hpar', ht0', ht1'⟩ := hEx'
    exact hMin' y' (by omega) hlo' hpar' ⟨ht0', ht1'⟩
  have h0 : 0 ≤ evalAnchor n L_base := by unfold evalAnchor; omega
  have hnn : 0 ≤ evalAnchor n α + d := by have := hPt.1; omega
  have hB : stacked2BOpt (Encoding.ceiling h k n 0) (g.cols n) dcol = some (evalAnchor n α + d).toNat := by
    apply (firstMatching_some _ _ _).mpr
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff]
      have hParN : (evalAnchor n α + d) % 2 = 0 := hPt.2.2.1
      exact ⟨⟨⟨by have := hStart n; omega, by omega⟩, hPt.2.2.2.1⟩, hPt.2.2.2.2⟩
    · intro y hy
      apply Bool.eq_false_iff.mpr
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at ht
      exact hNoLess y hy (by have := hStart n; omega) ht.1.1.2 ⟨ht.1.2, ht.2⟩
  exact ⟨α, d, (evalAnchor n α + d).toNat, hAR, hdLo, hdHi, hEq', by omega, hB⟩

-- Kind 1 (`wMaxKind1`, `bMaxKind1`, Timing) BExpr encoding & clipping

private def ltCapExpr {h k : Nat} (t : Term h k) (off : Int) : Option (Anchor h k × Int) → BExpr h k
  | none => bLt t off (.anchor (oddCeilA h k)) 0
  | some (α, d) => bLt t off (.anchor α) d

private theorem eval_ltCapExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (c : Col) (t : Term h k) (off : Int) {v : Option (Anchor h k × Int)} (hv : RepCap g n c v) :
    evalBExpr n y z (ltCapExpr t off v) ↔
      evalTerm n y z t + off < (capOther (Encoding.ceiling h k n 0) (g.cols n) c : Int) := by
  have hval := repCap_val hv
  cases v with
  | none =>
    simp only [ltCapExpr, eval_bLt, evalTerm, evalAnchor_ceil, hval, Int.add_zero]
  | some ad =>
    rcases ad with ⟨α, d⟩
    simp only [ltCapExpr, eval_bLt, evalTerm, hval.2]

private def baseOtherExpr {h k : Nat} (g : OddFrame h k) (caps : Col → Option (Anchor h k × Int))
    (c : Col) (par : Bool) (t : Term h k) (off : Int) : BExpr h k :=
  .conj (bLe (.anchor (oddTopA g c)) (startOff g c : Int) t off)
    (.conj (ltCapExpr t off (caps c)) (bMod2 t off par))

private def wMaxKind1Expr {h k : Nat} (g : OddFrame h k) (cstar : Col)
    (bα : Anchor h k) (bd : Int) (caps : Col → Option (Anchor h k × Int))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .disj (whiteExpr g c t off)
    (if c == cstar then
      .conj (bLe (.anchor (oddTopA g cstar)) 0 t off)
        (.conj (bLt t off (.anchor bα) bd) (bMod2 t off false))
    else if g.base.ht c % 2 == 1 then
      baseOtherExpr g caps c true t off
    else
      .disj (.conj (bEq t off (.anchor (oddTopA g c)) 0) (bFlag (o c = true)))
        (baseOtherExpr g caps c true t off))

private def bMaxKind1Expr {h k : Nat} (g : OddFrame h k) (cstar : Col)
    (bα : Anchor h k) (bd : Int) (caps : Col → Option (Anchor h k × Int))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .disj (blackExpr g c t off)
    (if c == cstar then
      .conj (bLe (.anchor (oddTopA g cstar)) 0 t off)
        (.conj (bLt t off (.anchor bα) bd) (bMod2 t off true))
    else if g.base.ht c % 2 == 1 then
      baseOtherExpr g caps c false t off
    else
      .disj (.conj (bEq t off (.anchor (oddTopA g c)) 0) (bFlag (o c = false)))
        (baseOtherExpr g caps c false t off))

private theorem eval_baseOtherExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (caps : Col → Option (Anchor h k × Int)) (c : Col) (par : Bool)
    (t : Term h k) (off : Int) (hcap : RepCap g n c (caps c)) :
    evalBExpr n y z (baseOtherExpr g caps c par t off) ↔
      0 ≤ evalTerm n y z t + off ∧
      (if par then baseWOther (Encoding.ceiling h k n 0) (g.cols n) c (evalTerm n y z t + off).toNat = true
       else baseBOther (Encoding.ceiling h k n 0) (g.cols n) c (evalTerm n y z t + off).toNat = true) := by
  simp only [baseOtherExpr, evalBExpr, eval_bLe, eval_ltCapExpr g n y z c t off hcap,
    eval_bMod2, evalTerm, evalAnchor_top]
  have hst := startRow_cols_eq g n c
  cases par <;> simp only [Bool.false_eq_true, ↓reduceIte, baseWOther, baseBOther, decide_eq_true_eq]
  · constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩

private theorem eval_wMaxKind1Expr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (bstar : Nat)
    (hbEq : (bstar : Int) = evalAnchor n bα + bd)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int) :
    evalBExpr n y z (wMaxKind1Expr g cstar bα bd caps o c t off) ↔
      0 ≤ evalTerm n y z t + off ∧
      wMaxKind1 (Encoding.ceiling h k n 0) (g.cols n) cstar bstar o c (evalTerm n y z t + off).toNat = true := by
  unfold wMaxKind1Expr wMaxKind1
  rw [g.cols_parity]
  simp only [evalBExpr, eval_whiteExpr, Bool.or_eq_true]
  by_cases hcs : c = cstar
  · subst hcs
    simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalBExpr, eval_bLe, eval_bLt,
      eval_bMod2, evalTerm_anchor, evalAnchor_top, decide_eq_true_eq, g.cols_len]
    constructor
    · rintro (⟨hnn, hw⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨hnn, Or.inl hw⟩
      · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · rintro ⟨hnn, hw | ⟨h1, h2, h3⟩⟩
      · exact Or.inl ⟨hnn, hw⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩
  · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
    by_cases hodd : g.base.ht c % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      have hbo := eval_baseOtherExpr g n y z caps c true t off (hCaps c)
      simp only [↓reduceIte] at hbo
      rw [hbo]
      exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩),
        fun ⟨a, b⟩ => b.elim (fun x => Or.inl ⟨a, x⟩) (fun x => Or.inr ⟨a, x⟩)⟩
    · have hnot : (g.base.ht c % 2 == 1) = false := by simp; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, evalBExpr, eval_bEq, eval_bFlag,
        evalTerm, evalAnchor_top, Bool.or_eq_true, decide_eq_true_eq, g.cols_len]
      have hbo := eval_baseOtherExpr g n y z caps c true t off (hCaps c)
      simp only [↓reduceIte] at hbo
      rw [hbo]
      constructor
      · rintro (⟨hnn, hw⟩ | ⟨h1, h2⟩ | ⟨hnn, h3⟩)
        · exact ⟨hnn, Or.inl hw⟩
        · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, h2⟩)⟩
        · exact ⟨hnn, Or.inr (Or.inr h3)⟩
      · rintro ⟨hnn, hw | ⟨h1, h2⟩ | h3⟩
        · exact Or.inl ⟨hnn, hw⟩
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hnn, h3⟩)

private theorem eval_bMaxKind1Expr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (y z : Int)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (bstar : Nat)
    (hbEq : (bstar : Int) = evalAnchor n bα + bd)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int) :
    evalBExpr n y z (bMaxKind1Expr g cstar bα bd caps o c t off) ↔
      0 ≤ evalTerm n y z t + off ∧
      bMaxKind1 (Encoding.ceiling h k n 0) (g.cols n) cstar bstar o c (evalTerm n y z t + off).toNat = true := by
  unfold bMaxKind1Expr bMaxKind1
  rw [g.cols_parity]
  simp only [evalBExpr, eval_blackExpr, Bool.or_eq_true]
  by_cases hcs : c = cstar
  · subst hcs
    simp only [beq_self_eq_true, ↓reduceIte, evalBExpr, eval_bLe, eval_bLt,
      eval_bMod2, evalTerm_anchor, evalAnchor_top, decide_eq_true_eq, g.cols_len]
    constructor
    · rintro (⟨hnn, hw⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨hnn, Or.inl hw⟩
      · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · rintro ⟨hnn, hw | ⟨h1, h2, h3⟩⟩
      · exact Or.inl ⟨hnn, hw⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩
  · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
    by_cases hodd : g.base.ht c % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      have hbo := eval_baseOtherExpr g n y z caps c false t off (hCaps c)
      simp only [Bool.false_eq_true, ↓reduceIte] at hbo
      rw [hbo]
      exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩),
        fun ⟨a, b⟩ => b.elim (fun x => Or.inl ⟨a, x⟩) (fun x => Or.inr ⟨a, x⟩)⟩
    · have hnot : (g.base.ht c % 2 == 1) = false := by simp; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, evalBExpr, eval_bEq, eval_bFlag,
        evalTerm, evalAnchor_top, Bool.or_eq_true, decide_eq_true_eq, g.cols_len]
      have hbo := eval_baseOtherExpr g n y z caps c false t off (hCaps c)
      simp only [Bool.false_eq_true, ↓reduceIte] at hbo
      rw [hbo]
      constructor
      · rintro (⟨hnn, hw⟩ | ⟨h1, h2⟩ | ⟨hnn, h3⟩)
        · exact ⟨hnn, Or.inl hw⟩
        · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, h2⟩)⟩
        · exact ⟨hnn, Or.inr (Or.inr h3)⟩
      · rintro ⟨hnn, hw | ⟨h1, h2⟩ | h3⟩
        · exact Or.inl ⟨hnn, hw⟩
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hnn, h3⟩)

-- Bounds on `wMaxKind1Expr` / `bMaxKind1Expr`

private theorem edp_ltCapExpr_anch {h k : Nat} (g : OddFrame h k) (n : Nat → Nat) (c : Col)
    (t : Term h k) (off : Int) {v : Option (Anchor h k × Int)} (hv : RepCap g n c v)
    (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true (ltCapExpr t off v) := by
  cases v with
  | none => exact edp_bLt_anch ht (oddAnchorRange_ceil g)
  | some ad => exact edp_bLt_anch ht hv.1

private theorem edp_wMaxKind1Expr_anch {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int)
    (hbR : AnchorRange (oddLowerAt g) (oddUpperAt g) bα)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int)
    (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true
      (wMaxKind1Expr g cstar bα bd caps o c t off) := by
  unfold wMaxKind1Expr
  refine ⟨edp_whiteExpr_anch g c t off ht, ?_⟩
  split
  · exact ⟨edp_bLe_anch (oddAnchorRange_top g cstar) ht, edp_bLt_anch ht hbR, edp_bMod2_anch ht⟩
  · split
    · exact ⟨edp_bLe_anch (oddAnchorRange_top g c) ht, edp_ltCapExpr_anch g n c t off (hCaps c) ht,
        edp_bMod2_anch ht⟩
    · exact ⟨⟨edp_bEq_anch ht (oddAnchorRange_top g c), edp_bFlag _⟩,
        ⟨edp_bLe_anch (oddAnchorRange_top g c) ht, edp_ltCapExpr_anch g n c t off (hCaps c) ht,
         edp_bMod2_anch ht⟩⟩

private theorem edp_bMaxKind1Expr_anch {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int)
    (hbR : AnchorRange (oddLowerAt g) (oddUpperAt g) bα)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (t : Term h k) (off : Int)
    (ht : TermAnchors (oddLowerAt g) (oddUpperAt g) t) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true
      (bMaxKind1Expr g cstar bα bd caps o c t off) := by
  unfold bMaxKind1Expr
  refine ⟨edp_blackExpr_anch g c t off ht, ?_⟩
  split
  · exact ⟨edp_bLe_anch (oddAnchorRange_top g cstar) ht, edp_bLt_anch ht hbR, edp_bMod2_anch ht⟩
  · split
    · exact ⟨edp_bLe_anch (oddAnchorRange_top g c) ht, edp_ltCapExpr_anch g n c t off (hCaps c) ht,
        edp_bMod2_anch ht⟩
    · exact ⟨⟨edp_bEq_anch ht (oddAnchorRange_top g c), edp_bFlag _⟩,
        ⟨edp_bLe_anch (oddAnchorRange_top g c) ht, edp_ltCapExpr_anch g n c t off (hCaps c) ht,
         edp_bMod2_anch ht⟩⟩

private theorem edp_wMaxKind1Expr_varY {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (hbdLo : -3 ≤ bd) (hbdHi : bd ≤ 4)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (off : Int) (hoffLo : 0 ≤ off) (hoffHi : off ≤ 3) :
    ExprDNFProp OddAtomPhi true (wMaxKind1Expr g cstar bα bd caps o c .varY off) := by
  have hToPhi : ∀ a : DiffAtom h k, Atom1 (-1) 3 (-7) 3 a → OddAtomPhi a := by
    intro a ha
    cases a with
    | mod2 _ _ => exact ha
    | diff t1 t2 c => cases t1 <;> cases t2 <;> simp only [Atom1, OddAtomPhi] at ha ⊢ <;> first | exact ha | omega
  have hBase : ExprDNFProp OddAtomPhi true (baseOtherExpr g caps c true .varY off) := by
    have hso : startOff g c ≤ 1 := by unfold startOff; split <;> omega
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomPhi]; omega, ?_, by simp [bMod2, ExprDNFProp, OddAtomPhi]⟩
    have hc := hCaps c
    cases hv : caps c with
    | none => simp [ltCapExpr, bLt, ExprDNFProp, OddAtomPhi]; omega
    | some ad =>
      rw [hv] at hc
      rcases ad with ⟨α, d⟩
      obtain ⟨_, hd1, hd2, _⟩ := hc
      simp [ltCapExpr, bLt, ExprDNFProp, OddAtomPhi]; omega
  unfold wMaxKind1Expr
  refine ⟨exprDNFProp_mono hToPhi (edp_whiteExpr_varY_a1 g c (by omega) (by omega) (by omega) (by omega)), ?_⟩
  split
  · exact ⟨by simp [bLe, ExprDNFProp, OddAtomPhi]; omega,
      by simp [bLt, ExprDNFProp, OddAtomPhi]; omega,
      by simp [bMod2, ExprDNFProp, OddAtomPhi]⟩
  · split
    · exact hBase
    · exact ⟨⟨⟨by simp [bLe, ExprDNFProp, OddAtomPhi]; omega,
        by simp [bLe, ExprDNFProp, OddAtomPhi]; omega⟩, edp_bFlag _⟩, hBase⟩

private theorem edp_bMaxKind1Expr_varZ {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (hbdLo : -3 ≤ bd) (hbdHi : bd ≤ 4)
    (caps : Col → Option (Anchor h k × Int)) (hCaps : ∀ c, RepCap g n c (caps c))
    (o : Col → Bool) (c : Col) (off : Int) (hoffLo : 0 ≤ off) (hoffHi : off ≤ 3) :
    ExprDNFProp OddAtomPsi true (bMaxKind1Expr g cstar bα bd caps o c .varZ off) := by
  classical
  have hBlk : ExprDNFProp OddAtomPsi true (blackExpr g c .varZ off) := by
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
      by simp [bLt, ExprDNFProp, OddAtomPsi]; omega,
      ⟨edp_bAny fun i _ => ⟨edp_bFlag _, ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
          by simp [bLe, ExprDNFProp, OddAtomPsi]; omega⟩⟩,
        edp_bAny fun j _ => ?_⟩⟩
    by_cases hAct : (g.chain.shape j).level c ≤ g.base.ht c
    · rw [ite_eq_left hAct]
      exact ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
        by simp [bLt, ExprDNFProp, OddAtomPsi]; omega,
        ⟨⟨trivial, edp_bFlag _⟩, ⟨trivial, edp_bFlag _⟩⟩⟩
    · rw [ite_eq_right hAct]; trivial
  have hBase : ExprDNFProp OddAtomPsi true (baseOtherExpr g caps c false .varZ off) := by
    have hso : startOff g c ≤ 1 := by unfold startOff; split <;> omega
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega, ?_, trivial⟩
    have hc := hCaps c
    cases hv : caps c with
    | none => simp [ltCapExpr, bLt, ExprDNFProp, OddAtomPsi]; omega
    | some ad =>
      rw [hv] at hc
      rcases ad with ⟨α, d⟩
      obtain ⟨_, hd1, hd2, _⟩ := hc
      simp [ltCapExpr, bLt, ExprDNFProp, OddAtomPsi]; omega
  unfold bMaxKind1Expr
  refine ⟨hBlk, ?_⟩
  split
  · exact ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
      by simp [bLt, ExprDNFProp, OddAtomPsi]; omega, trivial⟩
  · split
    · exact hBase
    · exact ⟨⟨⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
        by simp [bLe, ExprDNFProp, OddAtomPsi]; omega⟩, edp_bFlag _⟩, hBase⟩

-- Helper: `wMaxKind1` / `bMaxKind1` strictly below `H`

private theorem wMaxKind1_lt_H {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool} (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (hbLt : bstar < H) {c : Col} {y : Nat}
    (hw : wMaxKind1 H cols cstar bstar o c y = true) : y < H := by
  unfold wMaxKind1 at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · rw [hcs] at hA; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA; omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnot : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseWOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

private theorem bMaxKind1_lt_H {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool} (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (hbLt : bstar < H) {c : Col} {y : Nat}
    (hb : bMaxKind1 H cols cstar bstar o c y = true) : y < H := by
  unfold bMaxKind1 at hb
  rcases Bool.or_eq_true_iff.mp hb with hB | hA
  · have := cellIsBlack_lt hB; have := hFit c; omega
  · by_cases hcs : c = cstar
    · rw [hcs] at hA; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA; omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseBOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnot : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseBOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

-- Kind 1 no-timing clipping

private theorem hasFour_wMaxKind1_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (b b' : Nat)
    (hbR : AnchorRange (oddLowerAt g) (oddUpperAt g) bα) (hbdLo : -3 ≤ bd) (hbdHi : bd ≤ 4)
    (hbEq : (b : Int) = evalAnchor n bα + bd)
    (hbEq' : (b' : Int) = evalAnchor (clipVecPer (oddTightK g) n) bα + bd)
    (hbLt : b < Encoding.ceiling h k n 0)
    (hbLt' : b' < Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
    (caps : Col → Option (Anchor h k × Int))
    (hCaps : ∀ c, RepCap g n c (caps c))
    (hCaps' : ∀ c, RepCap g (clipVecPer (oddTightK g) n) c (caps c))
    (o : Col → Bool) :
    hasFourBounded (Encoding.ceiling h k n 0)
      (wMaxKind1 (Encoding.ceiling h k n 0) (g.cols n) cstar b o) = true ↔
    hasFourBounded (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (wMaxKind1 (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar b' o) = true := by
  let e : BExpr h k :=
    .conj (bLe (.anchor (oddZeroA h k)) 0 .varY 0)
      (bAny Encoding.lines.xs fun a =>
        bAll (Encoding.fins 4).xs fun i =>
          wMaxKind1Expr g cstar bα bd caps o (a.col i) .varY (a.dy i : Int))
  have hEval (m : Nat → Nat) (bm : Nat)
      (hbmEq : (bm : Int) = evalAnchor m bα + bd)
      (hbmLt : bm < Encoding.ceiling h k m 0)
      (hCm : ∀ c, RepCap g m c (caps c)) :
      (∃ y : Int, evalBExpr m y 0 e) ↔
      hasFourBounded (Encoding.ceiling h k m 0)
        (wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o) = true := by
    have hOddM : Encoding.ceiling h k m 0 % 2 = 1 := by unfold Encoding.ceiling; have := g.odd; omega
    unfold hasFourBounded
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨y, h0, hEx⟩
      simp only [eval_bLe, evalTerm, evalAnchor_zero] at h0
      have hnn : 0 ≤ y := by omega
      obtain ⟨a, ha, hall⟩ := (eval_bAny m y 0 Encoding.lines.xs _).mp hEx
      have hCells (i : Fin 4) :
          wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y.toNat + a.dy i) = true := by
        have hi := ((eval_bAll m y 0 (Encoding.fins 4).xs _).mp hall) i ((Encoding.fins 4).mem i)
        have hw := ((eval_wMaxKind1Expr g m y 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mp hi).2
        have hEqY : (y + (a.dy i : Int)).toNat = y.toNat + a.dy i := by omega
        simpa [evalTerm, hEqY] using hw
      obtain ⟨i0, hi0⟩ := line_has_zero_dy a
      have hyLt : y.toNat < Encoding.ceiling h k m 0 := by
        have hc0 := hCells i0; rw [hi0, Nat.add_zero] at hc0
        exact wMaxKind1_lt_H hOddM (g.cols_fits m 0) hbmLt hc0
      exact ⟨y.toNat, hyLt, a, ha, fun i _ => hCells i⟩
    · rintro ⟨y, _, a, ha, hall⟩
      refine ⟨(y : Int), by simp [eval_bLe, evalTerm, evalAnchor_zero], ?_⟩
      apply (eval_bAny m (y : Int) 0 Encoding.lines.xs _).mpr
      refine ⟨a, ha, (eval_bAll m (y : Int) 0 (Encoding.fins 4).xs _).mpr fun i _ => ?_⟩
      apply (eval_wMaxKind1Expr g m (y : Int) 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mpr
      have hEqY : ((y : Int) + (a.dy i : Int)).toNat = y + a.dy i := by omega
      exact ⟨by simp [evalTerm]; omega, by simpa [evalTerm, hEqY] using hall i ((Encoding.fins 4).mem i)⟩
  rw [← hEval n b hbEq hbLt hCaps, ← hEval (clipVecPer (oddTightK g) n) b' hbEq' hbLt' hCaps']
  have hPhiToA1 : ∀ a : DiffAtom h k, OddAtomPhi a → Atom1 (-1) 3 (-8) 3 a := by
    intro a ha
    cases a with
    | mod2 _ _ => exact ha
    | diff t1 t2 c => cases t1 <;> cases t2 <;> simp only [OddAtomPhi, Atom1] at ha ⊢ <;> first | exact ha | omega
  apply odd_clipping_exists1_iff (L_lo := -1) (L_hi := 3) (U_lo := -8) (U_hi := 3)
    (by omega) (by omega) n e
  · exact ⟨edp_bLe_anch (oddAnchorRange_zero g) trivial,
      edp_bAny fun a _ => edp_bAll fun i _ =>
        edp_wMaxKind1Expr_anch g n cstar bα bd hbR caps hCaps o (a.col i) .varY (a.dy i : Int) trivial⟩
  · exact ⟨by simp [bLe, ExprDNFProp, Atom1],
      edp_bAny fun a _ => edp_bAll fun i _ =>
        exprDNFProp_mono hPhiToA1 (edp_wMaxKind1Expr_varY g n cstar bα bd hbdLo hbdHi caps hCaps o
          (a.col i) (a.dy i : Int) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Encoding.dy_le a i)))⟩
  · intro r _; exact oddTightK_bound g r

-- Kind 1 Timing-Aware clipping

private def ltSlotContribExpr {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last j : Fin 4) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  let cj := a.col j
  let dyj : Int := (a.dy j : Int)
  .conj (bLe (.anchor (oddTopA g cj)) 0 .varY dyj)
    (if j = last then
      .conj (bFlag (c = cj)) (bLt t off .varY dyj)
    else if (partnerOf pairs cj).isSome then
      .disj
        (.conj (bEq .varY dyj (.anchor (oddTopA g cj)) 0)
          (.conj (bFlag (c = cj ∨ partnerOf pairs cj = some c))
            (bLt t off (.anchor (oddTopA g c)) 1)))
        (.conj (bLt (.anchor (oddTopA g cj)) 0 .varY dyj)
          (.conj (bFlag (c = cj)) (bLt t off .varY (dyj + 2))))
    else
      .conj (bFlag (c = cj)) (bLt t off .varY (dyj + 2)))

private def rawMinHGtTopExpr {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) : BExpr h k :=
  bAny (Encoding.fins 4).xs fun j =>
    let cj := a.col j
    let dyj : Int := (a.dy j : Int)
    .conj (bLe (.anchor (oddTopA g cj)) 0 .varY dyj)
      (if j = last then
        .conj (bFlag (c = cj)) (bLt (.anchor (oddTopA g c)) 0 .varY dyj)
      else if (partnerOf pairs cj).isSome then
        .disj
          (.conj (bEq .varY dyj (.anchor (oddTopA g cj)) 0)
            (bFlag (c = cj ∨ partnerOf pairs cj = some c)))
          (.conj (bLt (.anchor (oddTopA g cj)) 0 .varY dyj)
            (bFlag (c = cj)))
      else
        bFlag (c = cj))

private def ltRawMinHExpr {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .disj (bLt t off (.anchor (oddTopA g c)) 0)
    (bAny (Encoding.fins 4).xs fun j => ltSlotContribExpr g pairs a last j c t off)

private def ltTimingMinHExpr {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  match partnerOf pairs c with
  | none => ltRawMinHExpr g pairs a last c t off
  | some pc =>
    .disj (ltRawMinHExpr g pairs a last c t off)
      (.conj (.disj (rawMinHGtTopExpr g pairs a last c) (rawMinHGtTopExpr g pairs a last pc))
        (bLt t off (.anchor (oddTopA g c)) 1))

private theorem lt_max_nat (x a b : Nat) : x < max a b ↔ x < a ∨ x < b := by omega

private theorem foldl_max_gt {α : Type} (f : α → Nat) (xs : List α) (init x : Nat) :
    x < xs.foldl (fun acc j => max acc (f j)) init ↔ x < init ∨ ∃ j ∈ xs, x < f j := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, lt_max_nat, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨j, hj, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, Or.inl rfl, h2⟩
      · exact Or.inr ⟨j, Or.inr hj, h3⟩
    · rintro (h1 | ⟨j, rfl | hj, h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨j, hj, h2⟩

private theorem eval_ltSlotContribExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (y z : Int) (hy : 0 ≤ y) (hz : 0 ≤ z) (pairs : List (Col × Col))
    (a : Line) (last j : Fin 4) (c : Col) (off : Int) (hoff : 0 ≤ off) :
    evalBExpr n y z (ltSlotContribExpr g pairs a last j c .varZ off) ↔
      (z + off).toNat < slotContrib (g.cols n) pairs a y.toNat last j c := by
  unfold ltSlotContribExpr slotContrib
  simp only [evalBExpr, eval_bLe, evalTerm, evalAnchor_top, g.cols_len]
  by_cases hEmpty : Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) ≤ y.toNat + a.dy j
  · have hNotLt : ¬ y.toNat + a.dy j < Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) := by omega
    rw [ite_eq_right hNotLt]
    have hGeInt : (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 ≤ y + (a.dy j : Int) := by omega
    simp only [hGeInt, true_and]
    by_cases hjl : j = last
    · simp only [hjl, ↓reduceIte, beq_self_eq_true, evalBExpr, eval_bFlag, eval_bLt, evalTerm]
      by_cases hcc : c = a.col last
      · simp [hcc]; omega
      · simp [hcc]
    · simp only [hjl, beq_eq_false_iff_ne.mpr hjl, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : (partnerOf pairs (a.col j)).isSome = true
      · simp only [hp, ↓reduceIte, Bool.true_and, evalBExpr, eval_bEq, eval_bFlag, eval_bLt,
          evalTerm, evalAnchor_top]
        by_cases hAtTop : y.toNat + a.dy j = Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j))
        · simp only [hAtTop, beq_self_eq_true, ↓reduceIte]
          have hEqInt : y + (a.dy j : Int) = (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 := by omega
          simp only [hEqInt, true_and]
          by_cases hcp : c = a.col j ∨ partnerOf pairs (a.col j) = some c
          · have hb : ((c == a.col j) || (partnerOf pairs (a.col j) == some c)) = true := by
              simp [Bool.or_eq_true, beq_iff_eq]; exact hcp
            rw [ite_eq_left hb]
            simp only [hcp, true_and]
            constructor
            · rintro (h | ⟨h1, _⟩) <;> omega
            · intro h; exact Or.inl (by omega)
          · have hb : ((c == a.col j) || (partnerOf pairs (a.col j) == some c)) = false := by
              apply Bool.eq_false_iff.mpr; intro h; exact hcp (by simpa [Bool.or_eq_true, beq_iff_eq] using h)
            rw [hb]
            simp only [hcp, false_and, false_or, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro ⟨h1, _⟩; omega
            · intro h; omega
        · have hNotEq : (y.toNat + a.dy j == Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j))) = false :=
            beq_eq_false_iff_ne.mpr hAtTop
          simp only [hNotEq, Bool.false_eq_true, ↓reduceIte]
          have hNotEqI : ¬ y + (a.dy j : Int) = (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 := by omega
          have hGtI : (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 < y + (a.dy j : Int) := by omega
          simp only [hNotEqI, hGtI, false_and, true_and, false_or]
          by_cases hcc : c = a.col j
          · simp [hcc]; omega
          · simp [hcc]
      · have hpf : (partnerOf pairs (a.col j)).isSome = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, Bool.false_and, ↓reduceIte, evalBExpr, eval_bFlag,
          eval_bLt, evalTerm]
        by_cases hcc : c = a.col j
        · simp [hcc]; omega
        · simp [hcc]
  · have hLt : y.toNat + a.dy j < Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) := by omega
    rw [ite_eq_left hLt]
    simp only [Nat.not_lt_zero, iff_false]
    rintro ⟨hGe, _⟩
    omega

private theorem eval_rawMinHGtTopExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (y z : Int) (hy : 0 ≤ y) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) :
    evalBExpr n y z (rawMinHGtTopExpr g pairs a last c) ↔
      (g.cols n c).length < rawMinH (g.cols n) pairs a y.toNat last c := by
  unfold rawMinH
  rw [foldl_max_gt]
  simp only [Nat.lt_irrefl, false_or, rawMinHGtTopExpr, eval_bAny]
  apply exists_congr
  intro j
  simp only [(Encoding.fins 4).mem j, true_and, evalBExpr, eval_bLe, evalTerm, evalAnchor_top]
  unfold slotContrib
  simp only [g.cols_len]
  by_cases hEmpty : Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) ≤ y.toNat + a.dy j
  · have hNotLt : ¬ y.toNat + a.dy j < Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) := by omega
    rw [ite_eq_right hNotLt]
    have hGeInt : (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 ≤ y + (a.dy j : Int) := by omega
    simp only [hGeInt, true_and]
    by_cases hjl : j = last
    · simp only [hjl, ↓reduceIte, beq_self_eq_true, evalBExpr, eval_bFlag, eval_bLt, evalTerm, evalAnchor_top]
      by_cases hcc : c = a.col last
      · simp [hcc]; omega
      · simp [hcc]
    · simp only [hjl, beq_eq_false_iff_ne.mpr hjl, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : (partnerOf pairs (a.col j)).isSome = true
      · simp only [hp, ↓reduceIte, Bool.true_and, evalBExpr, eval_bEq, eval_bFlag, eval_bLt,
          evalTerm, evalAnchor_top]
        by_cases hAtTop : y.toNat + a.dy j = Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j))
        · simp only [hAtTop, beq_self_eq_true, ↓reduceIte]
          have hEqInt : y + (a.dy j : Int) = (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 := by omega
          simp only [hEqInt, true_and]
          by_cases hcp : c = a.col j ∨ partnerOf pairs (a.col j) = some c
          · have hb : ((c == a.col j) || (partnerOf pairs (a.col j) == some c)) = true := by
              simp [Bool.or_eq_true, beq_iff_eq]; exact hcp
            rw [ite_eq_left hb]
            simp only [hcp, true_or, true_iff]
            omega
          · have hb : ((c == a.col j) || (partnerOf pairs (a.col j) == some c)) = false := by
              apply Bool.eq_false_iff.mpr; intro h; exact hcp (by simpa [Bool.or_eq_true, beq_iff_eq] using h)
            rw [hb]
            simp only [hcp, false_or, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro ⟨h1, _⟩; omega
            · intro h; omega
        · have hNotEq : (y.toNat + a.dy j == Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j))) = false :=
            beq_eq_false_iff_ne.mpr hAtTop
          simp only [hNotEq, Bool.false_eq_true, ↓reduceIte]
          have hNotEqI : ¬ y + (a.dy j : Int) = (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 := by omega
          have hGtI : (Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) : Int) + 0 < y + (a.dy j : Int) := by omega
          simp only [hNotEqI, hGtI, false_and, true_and, false_or]
          by_cases hcc : c = a.col j
          · subst hcc; simp; omega
          · simp [hcc]
      · have hpf : (partnerOf pairs (a.col j)).isSome = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, Bool.false_and, ↓reduceIte, eval_bFlag]
        by_cases hcc : c = a.col j
        · subst hcc; simp; omega
        · simp [hcc]
  · have hLt : y.toNat + a.dy j < Encoding.rowOf g.chain n (a.col j) (g.base.ht (a.col j)) := by omega
    rw [ite_eq_left hLt]
    simp only [Nat.not_lt_zero, iff_false]
    rintro ⟨hGe, _⟩
    omega

private theorem eval_ltRawMinHExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (y z : Int) (hy : 0 ≤ y) (hz : 0 ≤ z) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (off : Int) (hoff : 0 ≤ off) :
    evalBExpr n y z (ltRawMinHExpr g pairs a last c .varZ off) ↔
      (z + off).toNat < rawMinH (g.cols n) pairs a y.toNat last c := by
  unfold ltRawMinHExpr rawMinH
  rw [foldl_max_gt]
  simp only [evalBExpr, eval_bLt, eval_bAny, evalTerm, evalAnchor_top, g.cols_len]
  apply or_congr
  · omega
  · apply exists_congr
    intro j
    simp only [(Encoding.fins 4).mem j, true_and]
    exact eval_ltSlotContribExpr g n y z hy hz pairs a last j c off hoff

private theorem eval_ltTimingMinHExpr {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (y z : Int) (hy : 0 ≤ y) (hz : 0 ≤ z) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (off : Int) (hoff : 0 ≤ off) :
    evalBExpr n y z (ltTimingMinHExpr g pairs a last c .varZ off) ↔
      (z + off).toNat < timingMinH (g.cols n) pairs a y.toNat last c := by
  unfold ltTimingMinHExpr timingMinH
  cases hp : partnerOf pairs c with
  | none => exact eval_ltRawMinHExpr g n y z hy hz pairs a last c off hoff
  | some pc =>
    simp only [evalBExpr, eval_ltRawMinHExpr g n y z hy hz pairs a last c off hoff,
      eval_rawMinHGtTopExpr g n y z hy pairs a last, eval_bLt, evalTerm, evalAnchor_top, g.cols_len]
    by_cases hgt : (Encoding.rowOf g.chain n c (g.base.ht c) < rawMinH (g.cols n) pairs a y.toNat last c) ∨
        (Encoding.rowOf g.chain n pc (g.base.ht pc) < rawMinH (g.cols n) pairs a y.toNat last pc)
    · have hb : (decide (rawMinH (g.cols n) pairs a y.toNat last c > Encoding.rowOf g.chain n c (g.base.ht c)) ||
          decide (rawMinH (g.cols n) pairs a y.toNat last pc > Encoding.rowOf g.chain n pc (g.base.ht pc))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; exact hgt
      rw [ite_eq_left hb, lt_max_nat]
      simp only [hgt, true_and]; omega
    · have hb : (decide (rawMinH (g.cols n) pairs a y.toNat last c > Encoding.rowOf g.chain n c (g.base.ht c)) ||
          decide (rawMinH (g.cols n) pairs a y.toNat last pc > Encoding.rowOf g.chain n pc (g.base.ht pc))) = false := by
        apply Bool.eq_false_iff.mpr; intro h; exact hgt (by simpa only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] using h)
      rw [hb]; simp [hgt]

private theorem edp_ltTimingMinHExpr_anch {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (off : Int) :
    ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true
      (ltTimingMinHExpr g pairs a last c .varZ off) := by
  have hRaw : ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true
      (ltRawMinHExpr g pairs a last c .varZ off) := by
    refine ⟨edp_bLt_anch trivial (oddAnchorRange_top g c), edp_bAny fun j _ => ?_⟩
    unfold ltSlotContribExpr
    refine ⟨edp_bLe_anch (oddAnchorRange_top g (a.col j)) trivial, ?_⟩
    split
    · exact ⟨edp_bFlag _, edp_bLt_anch trivial trivial⟩
    · split
      · exact ⟨⟨edp_bEq_anch trivial (oddAnchorRange_top g (a.col j)), edp_bFlag _,
          edp_bLt_anch trivial (oddAnchorRange_top g c)⟩,
          ⟨edp_bLt_anch (oddAnchorRange_top g (a.col j)) trivial, edp_bFlag _, edp_bLt_anch trivial trivial⟩⟩
      · exact ⟨edp_bFlag _, edp_bLt_anch trivial trivial⟩
  have hGt (c' : Col) : ExprDNFProp (AtomAnchors (oddLowerAt g) (oddUpperAt g)) true
      (rawMinHGtTopExpr g pairs a last c') := by
    apply edp_bAny; intro j _
    refine ⟨edp_bLe_anch (oddAnchorRange_top g (a.col j)) trivial, ?_⟩
    split
    · exact ⟨edp_bFlag _, edp_bLt_anch (oddAnchorRange_top g c') trivial⟩
    · split
      · exact ⟨⟨edp_bEq_anch trivial (oddAnchorRange_top g (a.col j)), edp_bFlag _⟩,
          ⟨edp_bLt_anch (oddAnchorRange_top g (a.col j)) trivial, edp_bFlag _⟩⟩
      · exact edp_bFlag _
  unfold ltTimingMinHExpr
  cases partnerOf pairs c with
  | none => exact hRaw
  | some pc => exact ⟨hRaw, ⟨hGt c, hGt pc⟩, edp_bLt_anch trivial (oddAnchorRange_top g c)⟩

private theorem edp_ltTimingMinHExpr_psi {h k : Nat} (g : OddFrame h k) (pairs : List (Col × Col))
    (a : Line) (last : Fin 4) (c : Col) (off : Int) (hLo : 0 ≤ off) (hHi : off ≤ 3) :
    ExprDNFProp OddAtomPsi true (ltTimingMinHExpr g pairs a last c .varZ off) := by
  have hRaw : ExprDNFProp OddAtomPsi true (ltRawMinHExpr g pairs a last c .varZ off) := by
    refine ⟨by simp [bLt, ExprDNFProp, OddAtomPsi]; omega, edp_bAny fun j _ => ?_⟩
    have hdy := Encoding.dy_le a j
    unfold ltSlotContribExpr
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega, ?_⟩
    split
    · exact ⟨edp_bFlag _, by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩
    · split
      · exact ⟨⟨⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
          by simp [bLe, ExprDNFProp, OddAtomPsi]; omega⟩, edp_bFlag _,
          by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩,
          ⟨by simp [bLt, ExprDNFProp, OddAtomPsi]; omega, edp_bFlag _,
          by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩⟩
      · exact ⟨edp_bFlag _, by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩
  have hGt (c' : Col) : ExprDNFProp OddAtomPsi true (rawMinHGtTopExpr g pairs a last c') := by
    apply edp_bAny; intro j _
    have hdy := Encoding.dy_le a j
    refine ⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega, ?_⟩
    split
    · exact ⟨edp_bFlag _, by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩
    · split
      · exact ⟨⟨⟨by simp [bLe, ExprDNFProp, OddAtomPsi]; omega,
          by simp [bLe, ExprDNFProp, OddAtomPsi]; omega⟩, edp_bFlag _⟩,
          ⟨by simp [bLt, ExprDNFProp, OddAtomPsi]; omega, edp_bFlag _⟩⟩
      · exact edp_bFlag _
  unfold ltTimingMinHExpr
  cases partnerOf pairs c with
  | none => exact hRaw
  | some pc => exact ⟨hRaw, ⟨hGt c, hGt pc⟩, by simp [bLt, ExprDNFProp, OddAtomPsi]; omega⟩

private theorem wMaxKind1_empty_lt_cap {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool} {c : Col} {r : Nat}
    (hw : wMaxKind1 H cols cstar bstar o c r = true)
    (hEmpty : (cols c).length ≤ r) :
    (c = cstar → r < bstar) ∧
    (c ≠ cstar → capOther H cols c < H → r < capOther H cols c) := by
  unfold wMaxKind1 at hw
  have hNotW : cellIsWhite cols c r = false := by
    apply Bool.eq_false_iff.mpr; intro h; have := cellIsWhite_lt h; omega
  rw [hNotW, Bool.false_or] at hw
  constructor
  · rintro rfl
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hw
    exact hw.2.1
  · intro hne hcapLt
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hodd : (cols c).length % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hw
      exact hw.2.1
    · have hnot : ((cols c).length % 2 == 1) = false := by simp; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        baseWOther] at hw
      rcases hw with ⟨rfl, _⟩ | hB
      · have hspec := capOther_lt_spec hcapLt
        have hst := startRow_ge cols c
        omega
      · exact hB.2.1

private theorem checkTimingOrientation_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar : Col) (bα : Anchor h k) (bd : Int) (b b' : Nat) (pairs : List (Col × Col))
    (hbR : AnchorRange (oddLowerAt g) (oddUpperAt g) bα) (hbdLo : -3 ≤ bd) (hbdHi : bd ≤ 4)
    (hbEq : (b : Int) = evalAnchor n bα + bd)
    (hbEq' : (b' : Int) = evalAnchor (clipVecPer (oddTightK g) n) bα + bd)
    (hbLt : b < Encoding.ceiling h k n 0)
    (hbLt' : b' < Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
    (caps : Col → Option (Anchor h k × Int))
    (hCaps : ∀ c, RepCap g n c (caps c))
    (hCaps' : ∀ c, RepCap g (clipVecPer (oddTightK g) n) c (caps c))
    (o : Col → Bool) :
    checkTimingOrientation (Encoding.ceiling h k n 0) (g.cols n) cstar b pairs
      (wMaxKind1 (Encoding.ceiling h k n 0) (g.cols n) cstar b o)
      (bMaxKind1 (Encoding.ceiling h k n 0) (g.cols n) cstar b o) = true ↔
    checkTimingOrientation (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) cstar b' pairs
      (wMaxKind1 (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar b' o)
      (bMaxKind1 (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar b' o) = true := by
  let n' := clipVecPer (oddTightK g) n
  have hDecomp (m : Nat → Nat) (bm : Nat)
      (hbmLt : bm < Encoding.ceiling h k m 0) :
      checkTimingOrientation (Encoding.ceiling h k m 0) (g.cols m) cstar bm pairs
        (wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o)
        (bMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o) = true ↔
      (∀ a ∈ Encoding.lines.xs,
        (∀ y : Nat, (∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true) →
          ∃ i : Fin 4, (g.cols m (a.col i)).length ≤ y + a.dy i) ∧
        ∀ last : Fin 4,
          ∀ y : Nat,
            (∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true) →
            (g.cols m (a.col last)).length ≤ y + a.dy last →
            timingImpossible (Encoding.ceiling h k m 0) (g.cols m) cstar bm a y last = false →
            hasFourBounded (Encoding.ceiling h k m 0)
              (fun c r => decide (r < timingMinH (g.cols m) pairs a y last c) &&
                bMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o c r) = true) := by
    have hOddM : Encoding.ceiling h k m 0 % 2 = 1 := by unfold Encoding.ceiling; have := g.odd; omega
    unfold checkTimingOrientation checkOneLineTiming
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro hall a ha
      refine ⟨fun y hW => ?_, fun last y hW hEmptyLast hNotImp => ?_⟩
      · obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have hyLt : y < Encoding.ceiling h k m 0 := by
          have hc0 := hW i0; rw [hi0, Nat.add_zero] at hc0
          exact wMaxKind1_lt_H hOddM (g.cols_fits m 0) hbmLt hc0
        have h1 := hall y hyLt a ha
        have hCond : ∀ i ∈ (Encoding.fins 4).xs,
            wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true :=
          fun i _ => hW i
        rw [ite_eq_left hCond] at h1
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
        obtain ⟨i, _, hi⟩ := h1.1
        exact ⟨i, hi⟩
      · obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have hyLt : y < Encoding.ceiling h k m 0 := by
          have hc0 := hW i0; rw [hi0, Nat.add_zero] at hc0
          exact wMaxKind1_lt_H hOddM (g.cols_fits m 0) hbmLt hc0
        have h1 := hall y hyLt a ha
        have hCond : ∀ i ∈ (Encoding.fins 4).xs,
            wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true :=
          fun i _ => hW i
        rw [ite_eq_left hCond] at h1
        simp only [Bool.and_eq_true, List.all_eq_true] at h1
        have hLast := h1.2 last ((Encoding.fins 4).mem last)
        rw [ite_eq_right (by omega), hNotImp] at hLast
        simpa using hLast
    · intro hall y hy a ha
      by_cases hW : ∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true
      · have hCond : ∀ i ∈ (Encoding.fins 4).xs,
            wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true :=
          fun i _ => hW i
        rw [ite_eq_left hCond]
        obtain ⟨hE, hL⟩ := hall a ha
        obtain ⟨i, hi⟩ := hE y hW
        simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨i, (Encoding.fins 4).mem i, hi⟩, fun last _ => ?_⟩
        by_cases hlt : y + a.dy last < (g.cols m (a.col last)).length
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]
          cases hImp : timingImpossible (Encoding.ceiling h k m 0) (g.cols m) cstar bm a y last with
          | true => simp
          | false => simpa using hL last y hW (by omega) hImp
      · have hCond : ¬ ∀ i ∈ (Encoding.fins 4).xs,
            wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true :=
          fun hc => hW fun i => hc i ((Encoding.fins 4).mem i)
        rw [ite_eq_right hCond]
  rw [hDecomp n b hbLt, hDecomp n' b' hbLt']
  apply forall_congr'; intro a; apply imp_congr_right; intro _
  apply and_congr
  · -- Part 1: hasEmpty check (1-quantifier ¬ ∃ y)
    let eNoEmpty : BExpr h k :=
      .conj (bLe (.anchor (oddZeroA h k)) 0 .varY 0)
        (.conj
          (bAll (Encoding.fins 4).xs fun i => wMaxKind1Expr g cstar bα bd caps o (a.col i) .varY (a.dy i : Int))
          (bAll (Encoding.fins 4).xs fun i => bLt .varY (a.dy i : Int) (.anchor (oddTopA g (a.col i))) 0))
    have hEval (m : Nat → Nat) (bm : Nat) (hbmEq : (bm : Int) = evalAnchor m bα + bd)
        (hCm : ∀ c, RepCap g m c (caps c)) :
        (¬ ∃ y : Int, evalBExpr m y 0 eNoEmpty) ↔
        (∀ y : Nat, (∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true) →
          ∃ i : Fin 4, (g.cols m (a.col i)).length ≤ y + a.dy i) := by
      constructor
      · intro hNo y hW
        apply Classical.byContradiction
        intro hAllLt
        apply hNo
        refine ⟨(y : Int), by simp [eval_bLe, evalTerm, evalAnchor_zero], ?_, ?_⟩
        · apply (eval_bAll m (y : Int) 0 (Encoding.fins 4).xs _).mpr; intro i _
          apply (eval_wMaxKind1Expr g m (y : Int) 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mpr
          have hEqY : ((y : Int) + (a.dy i : Int)).toNat = y + a.dy i := by omega
          exact ⟨by simp [evalTerm]; omega, by simpa [evalTerm, hEqY] using hW i⟩
        · apply (eval_bAll m (y : Int) 0 (Encoding.fins 4).xs _).mpr; intro i _
          simp only [eval_bLt, evalTerm, evalAnchor_top]
          have hlt : y + a.dy i < (g.cols m (a.col i)).length :=
            Nat.lt_of_not_ge fun hge => hAllLt ⟨i, hge⟩
          rw [g.cols_len] at hlt; omega
      · intro hAll ⟨y, h0, hW, hLt⟩
        simp only [eval_bLe, evalTerm, evalAnchor_zero] at h0
        have hnn : 0 ≤ y := by omega
        obtain ⟨i, hi⟩ := hAll y.toNat fun i => by
          have hwi := ((eval_bAll m y 0 (Encoding.fins 4).xs _).mp hW) i ((Encoding.fins 4).mem i)
          have hw := ((eval_wMaxKind1Expr g m y 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mp hwi).2
          have hEqY : (y + (a.dy i : Int)).toNat = y.toNat + a.dy i := by omega
          simpa [evalTerm, hEqY] using hw
        have hlti := ((eval_bAll m y 0 (Encoding.fins 4).xs _).mp hLt) i ((Encoding.fins 4).mem i)
        simp only [eval_bLt, evalTerm, evalAnchor_top] at hlti
        rw [g.cols_len] at hi; omega
    rw [← hEval n b hbEq hCaps, ← hEval n' b' hbEq' hCaps']
    have hPhiToA1 : ∀ a : DiffAtom h k, OddAtomPhi a → Atom1 (-1) 3 (-8) 3 a := by
      intro a ha
      cases a with
      | mod2 _ _ => exact ha
      | diff t1 t2 c => cases t1 <;> cases t2 <;> simp only [OddAtomPhi, Atom1] at ha ⊢ <;> first | exact ha | omega
    apply not_congr
    apply odd_clipping_exists1_iff (L_lo := -1) (L_hi := 3) (U_lo := -8) (U_hi := 3)
      (by omega) (by omega) n eNoEmpty
    · exact ⟨edp_bLe_anch (oddAnchorRange_zero g) trivial,
        edp_bAll fun i _ => edp_wMaxKind1Expr_anch g n cstar bα bd hbR caps hCaps o (a.col i) .varY (a.dy i : Int) trivial,
        edp_bAll fun i _ => edp_bLt_anch trivial (oddAnchorRange_top g (a.col i))⟩
    · exact ⟨by simp [bLe, ExprDNFProp, Atom1],
        edp_bAll fun i _ => exprDNFProp_mono hPhiToA1
          (edp_wMaxKind1Expr_varY g n cstar bα bd hbdLo hbdHi caps hCaps o (a.col i) (a.dy i : Int)
            (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Encoding.dy_le a i))),
        edp_bAll fun i _ => by have := Encoding.dy_le a i; simp [bLt, ExprDNFProp, Atom1]; omega⟩
    · intro r _; exact oddTightK_bound g r
  · -- Part 2: ∀ last, ∀ y, Phi(y) → ∃ z, Psi(y, z)
    apply forall_congr'; intro last
    let notImpSlot (j : Fin 4) : BExpr h k :=
      if j = last then .tt
      else if a.col j = cstar then
        .disj (bLt .varY (a.dy j : Int) (.anchor (oddTopA g cstar)) 0)
          (bLt .varY ((a.dy j : Int) + 1) (.anchor bα) bd)
      else
        match caps (a.col j) with
        | none => .tt
        | some (cα, cd) =>
          .disj (bLt .varY (a.dy j : Int) (.anchor (oddTopA g (a.col j))) 0)
            (bLt .varY ((a.dy j : Int) + 1) (.anchor cα) cd)
    let Phi : BExpr h k :=
      .conj (bLe (.anchor (oddZeroA h k)) 0 .varY 0)
        (.conj (bAll (Encoding.fins 4).xs fun i =>
            wMaxKind1Expr g cstar bα bd caps o (a.col i) .varY (a.dy i : Int))
          (.conj (bLe (.anchor (oddTopA g (a.col last))) 0 .varY (a.dy last : Int))
            (bAll (Encoding.fins 4).xs notImpSlot)))
    let Psi : BExpr h k :=
      .conj (bLe (.anchor (oddZeroA h k)) 0 .varZ 0)
        (bAny Encoding.lines.xs fun bl =>
          bAll (Encoding.fins 4).xs fun i =>
            .conj (ltTimingMinHExpr g pairs a last (bl.col i) .varZ (bl.dy i : Int))
              (bMaxKind1Expr g cstar bα bd caps o (bl.col i) .varZ (bl.dy i : Int)))
    have hEvalBoth (m : Nat → Nat) (bm : Nat)
        (hbmEq : (bm : Int) = evalAnchor m bα + bd)
        (hbmLt : bm < Encoding.ceiling h k m 0)
        (hCm : ∀ c, RepCap g m c (caps c)) :
        (∀ y : Int, evalBExpr m y 0 Phi → ∃ z : Int, evalBExpr m y z Psi) ↔
        (∀ y : Nat,
          (∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y + a.dy i) = true) →
          (g.cols m (a.col last)).length ≤ y + a.dy last →
          timingImpossible (Encoding.ceiling h k m 0) (g.cols m) cstar bm a y last = false →
          hasFourBounded (Encoding.ceiling h k m 0)
            (fun c r => decide (r < timingMinH (g.cols m) pairs a y last c) &&
              bMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o c r) = true) := by
      have hOddM : Encoding.ceiling h k m 0 % 2 = 1 := by unfold Encoding.ceiling; have := g.odd; omega
      have hPhiIff (y : Int) :
          evalBExpr m y 0 Phi ↔
          (0 ≤ y ∧
           (∀ i : Fin 4, wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y.toNat + a.dy i) = true) ∧
           (g.cols m (a.col last)).length ≤ y.toNat + a.dy last ∧
           timingImpossible (Encoding.ceiling h k m 0) (g.cols m) cstar bm a y.toNat last = false) := by
        simp only [Phi, evalBExpr, eval_bLe, eval_bAll, evalTerm, evalAnchor_zero, evalAnchor_top, g.cols_len]
        constructor
        · rintro ⟨h0, hW, hLast, hNI⟩
          have hnn : 0 ≤ y := by omega
          have hW' (i : Fin 4) :
              wMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (a.col i) (y.toNat + a.dy i) = true := by
            have hwi := hW i ((Encoding.fins 4).mem i)
            have hw := ((eval_wMaxKind1Expr g m y 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mp hwi).2
            have hEqY : (y + (a.dy i : Int)).toNat = y.toNat + a.dy i := by omega
            simpa [evalTerm, hEqY] using hw
          refine ⟨hnn, hW', by omega, ?_⟩
          apply Bool.eq_false_iff.mpr
          intro hImpT
          unfold timingImpossible at hImpT
          obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hImpT
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hj
          obtain ⟨⟨hjne, hge⟩, hhit⟩ := hj
          have hnij := hNI j ((Encoding.fins 4).mem j)
          simp only [notImpSlot, ite_eq_right hjne] at hnij
          rcases hhit with ⟨hcs, hbeq⟩ | ⟨⟨hcsne, hcapLt⟩, hceq⟩
          · rw [ite_eq_left hcs] at hnij
            simp only [evalBExpr, eval_bLt, evalTerm, evalAnchor_top] at hnij
            rw [hcs, g.cols_len] at hge; omega
          · rw [ite_eq_right hcsne] at hnij
            cases hcv : caps (a.col j) with
            | none =>
              have hcapVal := repCap_val (hcv ▸ hCm (a.col j))
              dsimp only at hcapVal; omega
            | some ad =>
              have hcapVal := repCap_val (hcv ▸ hCm (a.col j))
              rw [hcv] at hnij
              rcases ad with ⟨cα, cd⟩
              dsimp only at hcapVal
              simp only [evalBExpr, eval_bLt, evalTerm, evalAnchor_top] at hnij
              rw [g.cols_len] at hge; omega
        · rintro ⟨hnn, hW', hLast, hImpF⟩
          refine ⟨by omega, fun i _ => ?_, by omega, fun j _ => ?_⟩
          · apply (eval_wMaxKind1Expr g m y 0 cstar bα bd bm hbmEq caps hCm o (a.col i) .varY (a.dy i : Int)).mpr
            have hEqY : (y + (a.dy i : Int)).toNat = y.toNat + a.dy i := by omega
            exact ⟨by simp [evalTerm]; omega, by simpa [evalTerm, hEqY] using hW' i⟩
          · unfold notImpSlot
            by_cases hjl : j = last
            · rw [ite_eq_left hjl]; trivial
            · rw [ite_eq_right hjl]
              have hNotJ : ¬ ((j != last) && decide ((g.cols m (a.col j)).length ≤ y.toNat + a.dy j) &&
                  ((a.col j == cstar && y.toNat + a.dy j + 1 == bm) ||
                   (a.col j != cstar && decide (capOther (Encoding.ceiling h k m 0) (g.cols m) (a.col j) < Encoding.ceiling h k m 0) &&
                    y.toNat + a.dy j + 1 == capOther (Encoding.ceiling h k m 0) (g.cols m) (a.col j)))) = true := by
                intro ht
                have hAny : timingImpossible (Encoding.ceiling h k m 0) (g.cols m) cstar bm a y.toNat last = true :=
                  List.any_eq_true.mpr ⟨j, (Encoding.fins 4).mem j, ht⟩
                rw [hAny] at hImpF; cases hImpF
              by_cases hcs : a.col j = cstar
              · rw [ite_eq_left hcs]
                simp only [evalBExpr, eval_bLt, evalTerm, evalAnchor_top]
                by_cases hge : (g.cols m cstar).length ≤ y.toNat + a.dy j
                · right
                  have hlt := (wMaxKind1_empty_lt_cap (hcs ▸ hW' j) hge).1 rfl
                  have hne : y.toNat + a.dy j + 1 ≠ bm := by
                    intro heq; apply hNotJ
                    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
                    exact ⟨⟨hjl, hcs.symm ▸ hge⟩, Or.inl ⟨hcs, heq⟩⟩
                  omega
                · left; rw [g.cols_len] at hge; omega
              · rw [ite_eq_right hcs]
                cases hcv : caps (a.col j) with
                | none => trivial
                | some ad =>
                  have hcapVal := repCap_val (hcv ▸ hCm (a.col j))
                  rcases ad with ⟨cα, cd⟩
                  dsimp only at hcapVal
                  simp only [evalBExpr, eval_bLt, evalTerm, evalAnchor_top]
                  by_cases hge : (g.cols m (a.col j)).length ≤ y.toNat + a.dy j
                  · right
                    have hlt := (wMaxKind1_empty_lt_cap (hW' j) hge).2 hcs hcapVal.1
                    have hne : y.toNat + a.dy j + 1 ≠ capOther (Encoding.ceiling h k m 0) (g.cols m) (a.col j) := by
                      intro heq; apply hNotJ
                      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
                      exact ⟨⟨hjl, hge⟩, Or.inr ⟨⟨hcs, hcapVal.1⟩, heq⟩⟩
                    omega
                  · left; rw [g.cols_len] at hge; omega
      have hPsiIff (y : Int) (hy : 0 ≤ y) :
          (∃ z : Int, evalBExpr m y z Psi) ↔
          hasFourBounded (Encoding.ceiling h k m 0)
            (fun c r => decide (r < timingMinH (g.cols m) pairs a y.toNat last c) &&
              bMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o c r) = true := by
        unfold hasFourBounded
        simp only [Psi, evalBExpr, eval_bLe, eval_bAny, eval_bAll, evalTerm, evalAnchor_zero,
          List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨z, h0, bl, hbl, hall⟩
          have hz : 0 ≤ z := by omega
          have hCells (i : Fin 4) :
              z.toNat + bl.dy i < timingMinH (g.cols m) pairs a y.toNat last (bl.col i) ∧
              bMaxKind1 (Encoding.ceiling h k m 0) (g.cols m) cstar bm o (bl.col i) (z.toNat + bl.dy i) = true := by
            obtain ⟨h1, h2⟩ := hall i ((Encoding.fins 4).mem i)
            have hEqZ : (z + (bl.dy i : Int)).toNat = z.toNat + bl.dy i := by omega
            have h1' := (eval_ltTimingMinHExpr g m y z hy hz pairs a last (bl.col i) (bl.dy i : Int) (Int.natCast_nonneg _)).mp h1
            have h2' := ((eval_bMaxKind1Expr g m y z cstar bα bd bm hbmEq caps hCm o (bl.col i) .varZ (bl.dy i : Int)).mp h2).2
            rw [hEqZ] at h1'
            simpa [evalTerm, hEqZ] using And.intro h1' h2'
          obtain ⟨i0, hi0⟩ := line_has_zero_dy bl
          have hzLt : z.toNat < Encoding.ceiling h k m 0 := by
            have hb0 := (hCells i0).2; rw [hi0, Nat.add_zero] at hb0
            exact bMaxKind1_lt_H hOddM (g.cols_fits m 0) hbmLt hb0
          exact ⟨z.toNat, hzLt, bl, hbl, fun i _ => hCells i⟩
        · rintro ⟨z, _, bl, hbl, hall⟩
          refine ⟨(z : Int), by omega, bl, hbl, fun i _ => ?_⟩
          have ⟨h1, h2⟩ := hall i ((Encoding.fins 4).mem i)
          have hEqZ : ((z : Int) + (bl.dy i : Int)).toNat = z + bl.dy i := by omega
          refine ⟨(eval_ltTimingMinHExpr g m y (z : Int) hy (Int.natCast_nonneg z) pairs a last
              (bl.col i) (bl.dy i : Int) (Int.natCast_nonneg _)).mpr (by rwa [hEqZ]),
            (eval_bMaxKind1Expr g m y (z : Int) cstar bα bd bm hbmEq caps hCm o (bl.col i) .varZ
              (bl.dy i : Int)).mpr ?_⟩
          exact ⟨by simp [evalTerm]; omega, by simpa [evalTerm, hEqZ] using h2⟩
      constructor
      · intro hAll y hW hL hI
        exact (hPsiIff (y : Int) (Int.natCast_nonneg y)).mp
          (hAll (y : Int) ((hPhiIff (y : Int)).mpr ⟨Int.natCast_nonneg y, hW, hL, hI⟩))
      · intro hAll y hPhi
        obtain ⟨hy, hW, hL, hI⟩ := (hPhiIff y).mp hPhi
        exact (hPsiIff y hy).mpr (hAll y.toNat hW hL hI)
    rw [← hEvalBoth n b hbEq hbLt hCaps, ← hEvalBoth n' b' hbEq' hbLt' hCaps']
    apply odd_clipping_forall_exists_iff n Phi Psi
    · refine ⟨edp_bLe_anch (oddAnchorRange_zero g) trivial,
        edp_bAll fun i _ => edp_wMaxKind1Expr_anch g n cstar bα bd hbR caps hCaps o (a.col i) .varY (a.dy i : Int) trivial,
        edp_bLe_anch (oddAnchorRange_top g (a.col last)) trivial,
        edp_bAll fun j _ => ?_⟩
      unfold notImpSlot
      split
      · trivial
      · split
        · exact ⟨edp_bLt_anch trivial (oddAnchorRange_top g cstar), edp_bLt_anch trivial hbR⟩
        · have hc := hCaps (a.col j)
          cases hv : caps (a.col j) with
          | none => trivial
          | some ad =>
            rw [hv] at hc
            exact ⟨edp_bLt_anch trivial (oddAnchorRange_top g (a.col j)), edp_bLt_anch trivial hc.1⟩
    · exact ⟨edp_bLe_anch (oddAnchorRange_zero g) trivial,
        edp_bAny fun bl _ => edp_bAll fun i _ =>
          ⟨edp_ltTimingMinHExpr_anch g pairs a last (bl.col i) (bl.dy i : Int),
           edp_bMaxKind1Expr_anch g n cstar bα bd hbR caps hCaps o (bl.col i) .varZ (bl.dy i : Int) trivial⟩⟩
    · refine ⟨by simp [bLe, ExprDNFProp, OddAtomPhi],
        edp_bAll fun i _ => edp_wMaxKind1Expr_varY g n cstar bα bd hbdLo hbdHi caps hCaps o
          (a.col i) (a.dy i : Int) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Encoding.dy_le a i)),
        by have := Encoding.dy_le a last; simp [bLe, ExprDNFProp, OddAtomPhi]; omega,
        edp_bAll fun j _ => ?_⟩
      have hdy := Encoding.dy_le a j
      unfold notImpSlot
      split
      · trivial
      · split
        · exact ⟨by simp [bLt, ExprDNFProp, OddAtomPhi]; omega,
            by simp [bLt, ExprDNFProp, OddAtomPhi]; omega⟩
        · have hc := hCaps (a.col j)
          cases hv : caps (a.col j) with
          | none => trivial
          | some ad =>
            rw [hv] at hc
            obtain ⟨_, hd1, hd2, _⟩ := hc
            exact ⟨by simp [bLt, ExprDNFProp, OddAtomPhi]; omega,
              by simp [bLt, ExprDNFProp, OddAtomPhi]; omega⟩
    · exact ⟨by simp [bLe, ExprDNFProp, OddAtomPsi],
        edp_bAny fun bl _ => edp_bAll fun i _ =>
          ⟨edp_ltTimingMinHExpr_psi g pairs a last (bl.col i) (bl.dy i : Int) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Encoding.dy_le bl i)),
           edp_bMaxKind1Expr_varZ g n cstar bα bd hbdLo hbdHi caps hCaps o
             (bl.col i) (bl.dy i : Int) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Encoding.dy_le bl i))⟩⟩
    · intro r _; exact oddTightK_bound g r

-- Kind 2A / 2B Phase-1 Split Lemma (reduces `∀ odd s ∈ [hd, dCap1)` to two 1-quantifier checks!)

private def dPatPhase1A (hd dCap1 : Nat) (y : Nat) : Bool :=
  decide (hd ≤ y ∧ y < dCap1 - 2 ∧ y % 2 = 1)

private def dPatPhase1B (hd dCap1 : Nat) (y : Nat) : Bool :=
  decide (hd + 1 ≤ y ∧ y < dCap1 ∧ y % 2 = 0)

private theorem wMaxStacked_lt_H {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool} (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (hdPatLt : ∀ y, dPat y = true → y < H) {c : Col} {y : Nat}
    (hw : wMaxStacked H cols cstar d o dPat c y = true) : y < H := by
  unfold wMaxStacked at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · rw [hcs] at hA; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA; omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hcd : c = d
      · rw [hcd] at hA; simp only [beq_self_eq_true, ↓reduceIte] at hA; exact hdPatLt y hA
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hodd : (cols c).length % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
          have := capOther_le H cols c; omega
        · have hnot : ((cols c).length % 2 == 1) = false := by simp; omega
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            baseWOther] at hA
          rcases hA with ⟨rfl, _⟩ | hB
          · have := hFit c; omega
          · have := capOther_le H cols c; omega

private theorem wMaxStacked_mono {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {p1 p2 : Nat → Bool} (hSub : ∀ y, p1 y = true → p2 y = true)
    (c : Col) (y : Nat) :
    wMaxStacked H cols cstar d o p1 c y = true →
    wMaxStacked H cols cstar d o p2 c y = true := by
  unfold wMaxStacked
  intro h
  rcases Bool.or_eq_true_iff.mp h with hW | hA
  · simp [hW]
  · simp only [Bool.or_eq_true]; right
    by_cases hcs : c = cstar
    · simpa [hcs] using hA
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      by_cases hcd : c = d
      · simp only [hcd, beq_self_eq_true, ↓reduceIte] at hA ⊢
        exact hSub y hA
      · simpa [beq_eq_false_iff_ne.mpr hcd] using hA

private theorem checkStackedPhase1_iff {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dCap1 : Nat}
    (_hOdd : H % 2 = 1) (_hFit : ∀ c, (cols c).length ≤ H)
    (hcsNeD : cstar ≠ d) (hdOdd : (cols d).length % 2 = 1) (hdCapOdd : dCap1 % 2 = 1)
    (_hdCapLe : dCap1 ≤ H) :
    ((List.range dCap1).all fun s =>
      if (cols d).length ≤ s && s % 2 == 1 then
        !hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 s))
      else true) = true ↔
    ((cols d).length < dCap1 →
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1A (cols d).length dCap1)) = false ∧
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1B (cols d).length dCap1)) = false) := by
  let hd := (cols d).length
  have hFourMono (p1 p2 : Nat → Bool) (hSub : ∀ y, p1 y = true → p2 y = true) :
      hasFourBounded H (wMaxStacked H cols cstar d o p1) = true →
      hasFourBounded H (wMaxStacked H cols cstar d o p2) = true := by
    unfold hasFourBounded
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
    rintro ⟨y, hy, a, ha, hall⟩
    exact ⟨y, hy, a, ha, fun i hi => wMaxStacked_mono hSub _ _ (hall i hi)⟩
  constructor
  · intro hAll hLt
    have hGe2 : hd + 2 ≤ dCap1 := by omega
    have h1A : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1A hd dCap1)) = false := by
      have hs := List.all_eq_true.mp hAll (dCap1 - 2) (List.mem_range.mpr (by omega))
      have hCond : (decide (hd ≤ dCap1 - 2) && ((dCap1 - 2) % 2 == 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [ite_eq_left hCond] at hs
      apply Bool.eq_false_iff.mpr; intro ht
      have ht' := hFourMono (dPatPhase1A hd dCap1) (dPatPhase1 hd dCap1 (dCap1 - 2)) (by
        intro y hy; simp only [dPatPhase1A, dPatPhase1, decide_eq_true_eq] at hy ⊢; exact Or.inl hy) ht
      rw [Bool.not_eq_true'] at hs
      rw [ht'] at hs; cases hs
    have h1B : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1B hd dCap1)) = false := by
      have hs := List.all_eq_true.mp hAll hd (List.mem_range.mpr (by omega))
      have hCond : (decide (hd ≤ hd) && (hd % 2 == 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨Nat.le_refl _, hdOdd⟩
      rw [ite_eq_left hCond] at hs
      apply Bool.eq_false_iff.mpr; intro ht
      have ht' := hFourMono (dPatPhase1B hd dCap1) (dPatPhase1 hd dCap1 hd) (by
        intro y hy; simp only [dPatPhase1B, dPatPhase1, decide_eq_true_eq] at hy ⊢; exact Or.inr hy) ht
      rw [Bool.not_eq_true'] at hs
      rw [ht'] at hs; cases hs
    exact ⟨h1A, h1B⟩
  · intro hImp
    apply List.all_eq_true.mpr
    intro s hsMem
    have hsLt : s < dCap1 := List.mem_range.mp hsMem
    by_cases hCond : hd ≤ s ∧ s % 2 = 1
    · have hCondB : (decide (hd ≤ s) && (s % 2 == 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hCond
      rw [ite_eq_left hCondB, Bool.not_eq_true']
      have ⟨h1A, h1B⟩ := hImp (by omega)
      have hsLe : s ≤ dCap1 - 2 := by omega
      apply Bool.eq_false_iff.mpr
      intro hFourT
      unfold hasFourBounded at hFourT
      simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hFourT
      rcases hFourT with ⟨y, hy, a, ha, hall⟩
      have hNoA : ¬ ∀ i : Fin 4, wMaxStacked H cols cstar d o (dPatPhase1A hd dCap1) (a.col i) (y + a.dy i) = true := by
        intro hA
        have ht : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1A hd dCap1)) = true :=
          List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, List.any_eq_true.mpr
            ⟨a, ha, List.all_eq_true.mpr fun i _ => hA i⟩⟩
        rw [ht] at h1A; cases h1A
      have hNoB : ¬ ∀ i : Fin 4, wMaxStacked H cols cstar d o (dPatPhase1B hd dCap1) (a.col i) (y + a.dy i) = true := by
        intro hB
        have ht : hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1B hd dCap1)) = true :=
          List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, List.any_eq_true.mpr
            ⟨a, ha, List.all_eq_true.mpr fun i _ => hB i⟩⟩
        rw [ht] at h1B; cases h1B
      have hCellSplit (i : Fin 4) :
          (wMaxStacked H cols cstar d o (dPatPhase1A hd dCap1) (a.col i) (y + a.dy i) = true ∧
           wMaxStacked H cols cstar d o (dPatPhase1B hd dCap1) (a.col i) (y + a.dy i) = true) ∨
          (a.col i = d ∧ hd ≤ y + a.dy i ∧ y + a.dy i < s ∧ (y + a.dy i) % 2 = 1) ∨
          (a.col i = d ∧ s + 1 ≤ y + a.dy i ∧ y + a.dy i < dCap1 ∧ (y + a.dy i) % 2 = 0) := by
        have hw := hall i ((Encoding.fins 4).mem i)
        by_cases hcd : a.col i = d
        · unfold wMaxStacked at hw
          rcases Bool.or_eq_true_iff.mp hw with hW | hRest
          · exact Or.inl ⟨by simp [wMaxStacked, hW], by simp [wMaxStacked, hW]⟩
          · rw [hcd] at hRest
            have hne : (d == cstar) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcsNeD)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, dPatPhase1,
              decide_eq_true_eq] at hRest
            rcases hRest with hB1 | hB2
            · exact Or.inr (Or.inl ⟨hcd, hB1⟩)
            · exact Or.inr (Or.inr ⟨hcd, hB2⟩)
        · left
          have hSame (p : Nat → Bool) :
              wMaxStacked H cols cstar d o p (a.col i) (y + a.dy i) =
              wMaxStacked H cols cstar d o (dPatPhase1 hd dCap1 s) (a.col i) (y + a.dy i) := by
            unfold wMaxStacked
            simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte]
          rw [hSame (dPatPhase1A hd dCap1), hSame (dPatPhase1B hd dCap1)]; exact ⟨hw, hw⟩
      have hExB2 : ∃ i2 : Fin 4, a.col i2 = d ∧ s + 1 ≤ y + a.dy i2 ∧ y + a.dy i2 < dCap1 ∧ (y + a.dy i2) % 2 = 0 := by
        apply Classical.byContradiction
        intro hNo2
        apply hNoA
        intro i
        rcases hCellSplit i with ⟨hA, _⟩ | ⟨hcd, h1, h2, h3⟩ | hB2
        · exact hA
        · unfold wMaxStacked
          rw [hcd]
          have hne : (d == cstar) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcsNeD)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
            dPatPhase1A, decide_eq_true_eq]
          exact Or.inr ⟨h1, by omega, h3⟩
        · exact False.elim (hNo2 ⟨i, hB2⟩)
      have hExB1 : ∃ i1 : Fin 4, a.col i1 = d ∧ hd ≤ y + a.dy i1 ∧ y + a.dy i1 < s ∧ (y + a.dy i1) % 2 = 1 := by
        apply Classical.byContradiction
        intro hNo1
        apply hNoB
        intro i
        rcases hCellSplit i with ⟨_, hB⟩ | hB1 | ⟨hcd, h1, h2, h3⟩
        · exact hB
        · exact False.elim (hNo1 ⟨i, hB1⟩)
        · unfold wMaxStacked
          rw [hcd]
          have hne : (d == cstar) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcsNeD)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
            dPatPhase1B, decide_eq_true_eq]
          exact Or.inr ⟨by omega, h2, h3⟩
      obtain ⟨i1, hcol1, hlo1, hlt1, _⟩ := hExB1
      obtain ⟨i2, hcol2, hlo2, _, _⟩ := hExB2
      cases a with
      | hz c0 | up c0 | dn c0 =>
        have h1 : c0.val + i1.val = d.val := congrArg Fin.val hcol1
        have h2 : c0.val + i2.val = d.val := congrArg Fin.val hcol2
        have heq : i1 = i2 := Fin.ext (by omega)
        subst heq; omega
      | v c0 =>
        have hcd0 : c0 = d := hcol1
        subst hcd0
        simp only [Line.dy] at hlt1 hlo2
        have hsGeY : y ≤ s := by omega
        have hsLeY3 : s ≤ y + 3 := by have := i2.isLt; omega
        let j : Fin 4 := ⟨s - y, by omega⟩
        have hwj := hall j ((Encoding.fins 4).mem j)
        have hColJ : (Line.v c0).col j = c0 := rfl
        have hRowJ : y + (Line.v c0).dy j = s := by simp [Line.dy, j]; omega
        rw [hColJ, hRowJ] at hwj
        unfold wMaxStacked at hwj
        have hNotW : cellIsWhite cols c0 s = false := by
          apply Bool.eq_false_iff.mpr; intro hw; have := cellIsWhite_lt hw; omega
        have hne : (c0 == cstar) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcsNeD)
        simp only [hNotW, Bool.false_or, hne, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, dPatPhase1, decide_eq_true_eq] at hwj
        omega
    · have hCondB : (decide (hd ≤ s) && (s % 2 == 1)) = false := by
        apply Bool.eq_false_iff.mpr; intro h; exact hCond (by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h)
      rw [hCondB]; rfl

-- Stacked 2A / 2B `hasFourBounded` clipping (all 3 patterns are 1-quantifier!)

private def wMaxStackedPatExpr {h k : Nat} (g : OddFrame h k) (cstar d : Col)
    (caps : Col → Option (Anchor h k × Int)) (o : Col → Bool)
    (dPatExpr : Term h k → Int → BExpr h k) (c : Col) (t : Term h k) (off : Int) : BExpr h k :=
  .disj (whiteExpr g c t off)
    (if c == cstar then
      .conj (bLe (.anchor (oddTopA g cstar)) 0 t off)
        (.conj (bLt t off (.anchor (oddCeilA h k)) 0) (bMod2 t off false))
    else if c == d then
      dPatExpr t off
    else if g.base.ht c % 2 == 1 then
      baseOtherExpr g caps c true t off
    else
      .disj (.conj (bEq t off (.anchor (oddTopA g c)) 0) (bFlag (o c = true)))
        (baseOtherExpr g caps c true t off))

private theorem hasFour_wMaxStacked_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (cstar d : Col) (caps : Col → Option (Anchor h k × Int))
    (hCaps : ∀ c, RepCap g n c (caps c))
    (hCaps' : ∀ c, RepCap g (clipVecPer (oddTightK g) n) c (caps c))
    (o : Col → Bool)
    (loOff : Nat) (hLoOff : loOff ≤ 1)
    (uα : Anchor h k) (ud : Int)
    (huR : AnchorRange (oddLowerAt g) (oddUpperAt g) uα) (hudLo : -6 ≤ ud) (hudHi : ud ≤ 5)
    (par : Bool)
    (uVal uVal' : Nat)
    (huEq : (uVal : Int) = max 0 (evalAnchor n uα + ud))
    (huEq' : (uVal' : Int) = max 0 (evalAnchor (clipVecPer (oddTightK g) n) uα + ud))
    (huLe : uVal ≤ Encoding.ceiling h k n 0)
    (huLe' : uVal' ≤ Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0) :
    hasFourBounded (Encoding.ceiling h k n 0)
      (wMaxStacked (Encoding.ceiling h k n 0) (g.cols n) cstar d o
        (fun y => decide ((g.cols n d).length + loOff ≤ y ∧ y < uVal ∧ y % 2 = if par then 1 else 0))) = true ↔
    hasFourBounded (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (wMaxStacked (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
        (g.cols (clipVecPer (oddTightK g) n)) cstar d o
        (fun y => decide ((g.cols (clipVecPer (oddTightK g) n) d).length + loOff ≤ y ∧ y < uVal' ∧ y % 2 = if par then 1 else 0))) = true := by
  let dPatE (t : Term h k) (off : Int) : BExpr h k :=
    .conj (bLe (.anchor (oddTopA g d)) (loOff : Int) t off)
      (.conj (bLt t off (.anchor uα) ud) (bMod2 t off par))
  let e : BExpr h k :=
    .conj (bLe (.anchor (oddZeroA h k)) 0 .varY 0)
      (bAny Encoding.lines.xs fun a =>
        bAll (Encoding.fins 4).xs fun i =>
          wMaxStackedPatExpr g cstar d caps o dPatE (a.col i) .varY (a.dy i : Int))
  have hCellEval (m : Nat → Nat) (uM : Nat)
      (huMEq : (uM : Int) = max 0 (evalAnchor m uα + ud))
      (hCm : ∀ c, RepCap g m c (caps c)) (c : Col) (y : Int) (off : Int) :
      evalBExpr m y 0 (wMaxStackedPatExpr g cstar d caps o dPatE c .varY off) ↔
      0 ≤ y + off ∧
      wMaxStacked (Encoding.ceiling h k m 0) (g.cols m) cstar d o
        (fun r => decide ((g.cols m d).length + loOff ≤ r ∧ r < uM ∧ r % 2 = if par then 1 else 0))
        c (y + off).toNat = true := by
    unfold wMaxStackedPatExpr wMaxStacked
    rw [g.cols_parity]
    simp only [evalBExpr, eval_whiteExpr, Bool.or_eq_true, evalTerm]
    by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, evalBExpr, eval_bLe, eval_bLt,
        eval_bMod2, evalTerm, evalAnchor_top, evalAnchor_ceil, decide_eq_true_eq, g.cols_len]
      constructor
      · rintro (⟨hnn, hw⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨hnn, Or.inl hw⟩
        · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
      · rintro ⟨hnn, hw | ⟨h1, h2, h3⟩⟩
        · exact Or.inl ⟨hnn, hw⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
      by_cases hcd : c = d
      · subst hcd
        simp only [beq_self_eq_true, ↓reduceIte, dPatE, evalBExpr, eval_bLe, eval_bLt, eval_bMod2,
          evalTerm, evalAnchor_top, decide_eq_true_eq, g.cols_len]
        constructor
        · rintro (⟨hnn, hw⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨hnn, Or.inl hw⟩
          · refine ⟨by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
            cases par <;> simp at h3 ⊢ <;> omega
        · rintro ⟨hnn, hw | ⟨h1, h2, h3⟩⟩
          · exact Or.inl ⟨hnn, hw⟩
          · refine Or.inr ⟨by omega, by omega, ?_⟩
            cases par <;> simp at h3 ⊢ <;> omega
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte]
        by_cases hodd : g.base.ht c % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          have hbo := eval_baseOtherExpr g m y 0 caps c true .varY off (hCm c)
          simp only [↓reduceIte, evalTerm] at hbo
          rw [hbo]
          exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩),
            fun ⟨a, b⟩ => b.elim (fun x => Or.inl ⟨a, x⟩) (fun x => Or.inr ⟨a, x⟩)⟩
        · have hnot : (g.base.ht c % 2 == 1) = false := by simp; omega
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, evalBExpr, eval_bEq, eval_bFlag,
            evalTerm, evalAnchor_top, Bool.or_eq_true, decide_eq_true_eq, g.cols_len]
          have hbo := eval_baseOtherExpr g m y 0 caps c true .varY off (hCm c)
          simp only [↓reduceIte, evalTerm] at hbo
          rw [hbo]
          constructor
          · rintro (⟨hnn, hw⟩ | ⟨h1, h2⟩ | ⟨hnn, h3⟩)
            · exact ⟨hnn, Or.inl hw⟩
            · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, h2⟩)⟩
            · exact ⟨hnn, Or.inr (Or.inr h3)⟩
          · rintro ⟨hnn, hw | ⟨h1, h2⟩ | h3⟩
            · exact Or.inl ⟨hnn, hw⟩
            · exact Or.inr (Or.inl ⟨by omega, h2⟩)
            · exact Or.inr (Or.inr ⟨hnn, h3⟩)
  have hEval (m : Nat → Nat) (uM : Nat)
      (huMEq : (uM : Int) = max 0 (evalAnchor m uα + ud))
      (huMLe : uM ≤ Encoding.ceiling h k m 0)
      (hCm : ∀ c, RepCap g m c (caps c)) :
      (∃ y : Int, evalBExpr m y 0 e) ↔
      hasFourBounded (Encoding.ceiling h k m 0)
        (wMaxStacked (Encoding.ceiling h k m 0) (g.cols m) cstar d o
          (fun r => decide ((g.cols m d).length + loOff ≤ r ∧ r < uM ∧ r % 2 = if par then 1 else 0))) = true := by
    have hOddM : Encoding.ceiling h k m 0 % 2 = 1 := by unfold Encoding.ceiling; have := g.odd; omega
    unfold hasFourBounded
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨y, h0, hEx⟩
      simp only [eval_bLe, evalTerm, evalAnchor_zero] at h0
      have hnn : 0 ≤ y := by omega
      obtain ⟨a, ha, hall⟩ := (eval_bAny m y 0 Encoding.lines.xs _).mp hEx
      have hCells (i : Fin 4) :
          wMaxStacked (Encoding.ceiling h k m 0) (g.cols m) cstar d o
            (fun r => decide ((g.cols m d).length + loOff ≤ r ∧ r < uM ∧ r % 2 = if par then 1 else 0))
            (a.col i) (y.toNat + a.dy i) = true := by
        have hi := ((eval_bAll m y 0 (Encoding.fins 4).xs _).mp hall) i ((Encoding.fins 4).mem i)
        have hw := ((hCellEval m uM huMEq hCm (a.col i) y (a.dy i : Int)).mp hi).2
        have hEqY : (y + (a.dy i : Int)).toNat = y.toNat + a.dy i := by omega
        rwa [hEqY] at hw
      obtain ⟨i0, hi0⟩ := line_has_zero_dy a
      have hyLt : y.toNat < Encoding.ceiling h k m 0 := by
        have hc0 := hCells i0; rw [hi0, Nat.add_zero] at hc0
        exact wMaxStacked_lt_H hOddM (g.cols_fits m 0) (fun r hr => by
          simp only [decide_eq_true_eq] at hr; omega) hc0
      exact ⟨y.toNat, hyLt, a, ha, fun i _ => hCells i⟩
    · rintro ⟨y, _, a, ha, hall⟩
      refine ⟨(y : Int), by simp [eval_bLe, evalTerm, evalAnchor_zero], ?_⟩
      apply (eval_bAny m (y : Int) 0 Encoding.lines.xs _).mpr
      refine ⟨a, ha, (eval_bAll m (y : Int) 0 (Encoding.fins 4).xs _).mpr fun i _ => ?_⟩
      apply (hCellEval m uM huMEq hCm (a.col i) (y : Int) (a.dy i : Int)).mpr
      have hEqY : ((y : Int) + (a.dy i : Int)).toNat = y + a.dy i := by omega
      rw [hEqY]
      exact ⟨by omega, hall i ((Encoding.fins 4).mem i)⟩
  rw [← hEval n uVal huEq huLe hCaps, ← hEval (clipVecPer (oddTightK g) n) uVal' huEq' huLe' hCaps']
  apply odd_clipping_exists1_iff (L_lo := -1) (L_hi := 3) (U_lo := -10) (U_hi := 4)
    (by omega) (by omega) n e
  · refine ⟨edp_bLe_anch (oddAnchorRange_zero g) trivial,
      edp_bAny fun a _ => edp_bAll fun i _ => ?_⟩
    unfold wMaxStackedPatExpr
    refine ⟨edp_whiteExpr_anch g (a.col i) .varY (a.dy i : Int) trivial, ?_⟩
    split
    · exact ⟨edp_bLe_anch (oddAnchorRange_top g cstar) trivial,
        edp_bLt_anch trivial (oddAnchorRange_ceil g), edp_bMod2_anch trivial⟩
    · split
      · exact ⟨edp_bLe_anch (oddAnchorRange_top g d) trivial,
          edp_bLt_anch trivial huR, edp_bMod2_anch trivial⟩
      · split
        · exact ⟨edp_bLe_anch (oddAnchorRange_top g (a.col i)) trivial,
            edp_ltCapExpr_anch g n (a.col i) .varY (a.dy i : Int) (hCaps (a.col i)) trivial,
            edp_bMod2_anch trivial⟩
        · exact ⟨⟨edp_bEq_anch trivial (oddAnchorRange_top g (a.col i)), edp_bFlag _⟩,
            ⟨edp_bLe_anch (oddAnchorRange_top g (a.col i)) trivial,
             edp_ltCapExpr_anch g n (a.col i) .varY (a.dy i : Int) (hCaps (a.col i)) trivial,
             edp_bMod2_anch trivial⟩⟩
  · refine ⟨by simp [bLe, ExprDNFProp, Atom1],
      edp_bAny fun a _ => edp_bAll fun i _ => ?_⟩
    have hdy := Encoding.dy_le a i
    have hBase : ExprDNFProp (Atom1 (-1) 3 (-10) 4) true
        (baseOtherExpr g caps (a.col i) true .varY (a.dy i : Int)) := by
      have hso : startOff g (a.col i) ≤ 1 := by unfold startOff; split <;> omega
      refine ⟨by simp [bLe, ExprDNFProp, Atom1]; omega, ?_, by simp [bMod2, ExprDNFProp, Atom1]⟩
      have hc := hCaps (a.col i)
      cases hv : caps (a.col i) with
      | none => simp [ltCapExpr, bLt, ExprDNFProp, Atom1]; omega
      | some ad =>
        rw [hv] at hc
        obtain ⟨_, hd1, hd2, _⟩ := hc
        simp [ltCapExpr, bLt, ExprDNFProp, Atom1]; omega
    unfold wMaxStackedPatExpr
    refine ⟨edp_whiteExpr_varY_a1 g (a.col i) (by omega) (by omega) (by omega) (by omega), ?_⟩
    split
    · exact ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
        by simp [bLt, ExprDNFProp, Atom1]; omega, by simp [bMod2, ExprDNFProp, Atom1]⟩
    · split
      · exact ⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
          by simp [bLt, ExprDNFProp, Atom1]; omega, by simp [bMod2, ExprDNFProp, Atom1]⟩
      · split
        · exact hBase
        · exact ⟨⟨⟨by simp [bLe, ExprDNFProp, Atom1]; omega,
            by simp [bLe, ExprDNFProp, Atom1]; omega⟩, edp_bFlag _⟩, hBase⟩
  · intro r _; exact oddTightK_bound g r

-- Main OddPairLeaf Clipping Theorem!

private theorem validEvenPairs_parity_eq {cols1 cols2 : Col → List Bool} {cstar : Col}
    {pairs : List (Col × Col)}
    (hPar : ∀ c, (cols1 c).length % 2 = (cols2 c).length % 2) :
    validEvenPairs cols1 cstar pairs = validEvenPairs cols2 cstar pairs := by
  unfold validEvenPairs
  simp only [hPar]

private theorem ground_lt_clip_iff {h k : Nat} (g : OddFrame h k) (n : Nat → Nat)
    (α β : Anchor h k) (c : Int)
    (hα : AnchorRange (oddLowerAt g) (oddUpperAt g) α)
    (hβ : AnchorRange (oddLowerAt g) (oddUpperAt g) β)
    (hcLo : -12 ≤ c) (hcHi : c ≤ 8) :
    (evalAnchor n α - evalAnchor n β ≤ c) ↔
    (evalAnchor (clipVecPer (oddTightK g) n) α - evalAnchor (clipVecPer (oddTightK g) n) β ≤ c) :=
  clipping_preserves_anchor_diff_per (C_lo := 12) (C_hi := 8) n α β hα hβ ⟨hcLo, hcHi⟩
    (fun r _ => ⟨oddTightK_bound g r, by have := oddTightK_bound g r; omega⟩)

/-- Exact Tight-Clipping Theorem for `oddPairLeafCheck`:
    For ANY `OddFrame h k`, ANY `OddCertSpec` (Kind 1 with/without Timing, Kind 2A, Kind 2B),
    and ANY multiplicity vector `n : Nat → Nat`, checking `oddPairLeafCheck` at the
    per-coordinate clipped vector `clipVecPer (oddTightK g) n` implies `oddPairLeafCheck`
    at `n` with the SAME `spec`! -/
theorem oddPairLeafCheck_clip {h k : Nat} (g : OddFrame h k) (spec : OddCertSpec)
    (n : Nat → Nat)
    (hOk : oddPairLeafCheck (Encoding.ceiling h k (clipVecPer (oddTightK g) n) 0)
      (g.cols (clipVecPer (oddTightK g) n)) spec = true) :
    oddPairLeafCheck (Encoding.ceiling h k n 0) (g.cols n) spec = true := by
  let n' := clipVecPer (oddTightK g) n
  let H := Encoding.ceiling h k n 0
  let H' := Encoding.ceiling h k n' 0
  change oddPairLeafCheck H' (g.cols n') spec = true at hOk
  change oddPairLeafCheck H (g.cols n) spec = true
  have hOdd : H % 2 = 1 := by unfold H Encoding.ceiling; have := g.odd; omega
  have hOdd' : H' % 2 = 1 := by unfold H' Encoding.ceiling; have := g.odd; omega
  have hCapChoice : ∀ c, ∃ v, RepCap g n c v ∧ RepCap g n' c v := capOther_clip_exists g n
  let caps : Col → Option (Anchor h k × Int) := fun c => Classical.choose (hCapChoice c)
  have hCaps : ∀ c, RepCap g n c (caps c) := fun c => (Classical.choose_spec (hCapChoice c)).1
  have hCaps' : ∀ c, RepCap g n' c (caps c) := fun c => (Classical.choose_spec (hCapChoice c)).2
  unfold oddPairLeafCheck at hOk ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hOk ⊢
  obtain ⟨⟨⟨_, _⟩, hPairs'⟩, hKind'⟩ := hOk
  have hPairs : validEvenPairs (g.cols n) spec.cstar spec.pairs = true := by
    rwa [validEvenPairs_parity_eq (cols2 := g.cols n') (fun c => by rw [g.cols_parity, g.cols_parity])]
  refine ⟨⟨⟨hOdd, fun c _ => g.cols_fits n 0 c⟩, hPairs⟩, ?_⟩
  cases hSpecKind : spec.kind with
  | multiCap =>
    simp only [hSpecKind] at hKind' ⊢
    cases hB' : bstarOpt H' (g.cols n') spec.cstar with
    | none => simp [hB'] at hKind'
    | some b' =>
      simp only [hB', List.all_eq_true] at hKind'
      obtain ⟨bα, bd, b, hbR, hbdLo, hbdHi, hbEq', hbEq, hB⟩ := bstar_clip_exists g n spec.cstar hB'
      have hbLt : b < H := ((firstMatching_some _ _ _).mp hB).1
      have hbLt' : b' < H' := ((firstMatching_some _ _ _).mp hB').1
      have hBH : bstarOpt H (g.cols n) spec.cstar = some b := hB
      simp only [hBH, List.all_eq_true]
      intro o ho
      have ho' := hKind' o ho
      by_cases hFour : hasFourBounded H (wMaxKind1 H (g.cols n) spec.cstar b o) = true
      · have hFour' : hasFourBounded H' (wMaxKind1 H' (g.cols n') spec.cstar b' o) = true :=
          (hasFour_wMaxKind1_clip_iff g n spec.cstar bα bd b b' hbR hbdLo hbdHi hbEq hbEq'
            hbLt hbLt' caps hCaps hCaps' o).mp hFour
        simp only [hFour', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ho'
        simp only [hFour, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        exact ⟨ho'.1, (checkTimingOrientation_clip_iff g n spec.cstar bα bd b b' spec.pairs
          hbR hbdLo hbdHi hbEq hbEq' hbLt hbLt' caps hCaps hCaps' o).mpr ho'.2⟩
      · have hFourF : hasFourBounded H (wMaxKind1 H (g.cols n) spec.cstar b o) = false :=
          Bool.eq_false_iff.mpr hFour
        simp [hFourF]
  | stacked2A =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind' ⊢
    obtain ⟨⟨hdOdd', hdLt'⟩, hSt'⟩ := hKind'
    have hdOdd : (g.cols n spec.dcol).length % 2 = 1 := by
      rw [g.cols_parity]; rwa [g.cols_parity] at hdOdd'
    have hdLt : (g.cols n spec.dcol).length < H := by
      have h1 : evalAnchor n' (oddTopA g spec.dcol) - evalAnchor n' (oddCeilA h k) ≤ -1 := by
        rw [evalAnchor_top, evalAnchor_ceil]; rw [g.cols_len] at hdLt'; dsimp only [H'] at hdLt'; omega
      have h2 := (ground_lt_clip_iff g n (oddTopA g spec.dcol) (oddCeilA h k) (-1)
        (oddAnchorRange_top g spec.dcol) (oddAnchorRange_ceil g) (by omega) (by omega)).mpr h1
      rw [evalAnchor_top, evalAnchor_ceil] at h2; rw [g.cols_len]; dsimp only [H]; omega
    refine ⟨⟨hdOdd, hdLt⟩, ?_⟩
    cases hB' : stacked2AOpt H' (g.cols n') spec.dcol with
    | none => simp [hB'] at hSt'
    | some b' =>
      simp only [hB'] at hSt'
      obtain ⟨bα, bd, b, hbR, hbdLo, hbdHi, hbEq', hbEq, hB⟩ := stacked2A_clip_exists g n spec.dcol hB'
      have hBH : stacked2AOpt H (g.cols n) spec.dcol = some b := hB
      simp only [hBH]
      have hcsNeD : spec.cstar ≠ spec.dcol := by
        intro heq
        have ep := validEvenPairs_spec hPairs
        have hce := ep.cstarEven; rw [heq] at hce; omega
      have hbSpec := ((firstMatching_some _ _ _).mp hB).2.1
      have hbSpec' := ((firstMatching_some _ _ _).mp hB').2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hbSpec hbSpec'
      have hbOdd : b % 2 = 1 := hbSpec.1.1.2
      have hbOdd' : b' % 2 = 1 := hbSpec'.1.1.2
      have hb1Le : b + 1 ≤ H := Nat.le_of_lt hbSpec.2.2.1
      have hb1Le' : b' + 1 ≤ H' := Nat.le_of_lt hbSpec'.2.2.1
      have hbLe : b ≤ H := by omega
      have hbLe' : b' ≤ H' := by omega
      unfold checkStackedPatterns at hSt' ⊢
      rw [List.all_eq_true] at hSt' ⊢
      intro o ho
      have ⟨hP0', hP1'⟩ := Bool.and_eq_true_iff.mp (hSt' o ho)
      rw [Bool.not_eq_true'] at hP0'
      rw [Bool.and_eq_true, Bool.not_eq_true']
      have hP0 : hasFourBounded H (wMaxStacked H (g.cols n) spec.cstar spec.dcol o
          (dPatPhase0 (g.cols n spec.dcol).length (b + 1))) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        have hEq0 : dPatPhase0 (g.cols n spec.dcol).length (b + 1) =
            (fun y => decide ((g.cols n spec.dcol).length + 0 ≤ y ∧ y < b + 1 ∧ y % 2 = 1)) := by
          funext y; simp [dPatPhase0]
        have hEq0' : (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' + 1 ∧ y % 2 = 1)) =
            dPatPhase0 (g.cols n' spec.dcol).length (b' + 1) := by
          funext y; simp [dPatPhase0]
        rw [hEq0] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          0 (by omega) bα (bd + 1) hbR (by omega) (by omega) true (b + 1) (b' + 1)
          (by omega) (by omega) hb1Le hb1Le').mp (by simpa only [ite_true] using ht)
        simp only [ite_true] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' + 1 ∧ y % 2 = 1))) = true at ht'
        rw [hEq0'] at ht'
        rw [ht'] at hP0'; cases hP0'
      refine ⟨hP0, ?_⟩
      rw [checkStackedPhase1_iff hOdd (g.cols_fits n 0) hcsNeD hdOdd hbOdd hbLe]
      rw [checkStackedPhase1_iff hOdd' (g.cols_fits n' 0) hcsNeD hdOdd' hbOdd' hbLe'] at hP1'
      intro hHdLtB
      have hHdLtB' : (g.cols n' spec.dcol).length < b' := by
        have h1 : evalAnchor n (oddTopA g spec.dcol) - evalAnchor n bα ≤ bd - 1 := by
          rw [evalAnchor_top]; rw [g.cols_len] at hHdLtB; omega
        have h2 := (ground_lt_clip_iff g n (oddTopA g spec.dcol) bα (bd - 1)
          (oddAnchorRange_top g spec.dcol) hbR (by omega) (by omega)).mp h1
        rw [evalAnchor_top] at h2; rw [g.cols_len]; dsimp only [n']; omega
      obtain ⟨h1A', h1B'⟩ := hP1' hHdLtB'
      refine ⟨?_, ?_⟩
      · apply Bool.eq_false_iff.mpr; intro ht
        have hEqA : dPatPhase1A (g.cols n spec.dcol).length b =
            (fun y => decide ((g.cols n spec.dcol).length + 0 ≤ y ∧ y < b - 2 ∧ y % 2 = 1)) := by
          funext y; simp [dPatPhase1A]
        have hEqA' : (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' - 2 ∧ y % 2 = 1)) =
            dPatPhase1A (g.cols n' spec.dcol).length b' := by
          funext y; simp [dPatPhase1A]
        rw [hEqA] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          0 (by omega) bα (bd - 2) hbR (by omega) (by omega) true (b - 2) (b' - 2)
          (by omega) (by omega) (by omega) (by dsimp only [H', n'] at hbLe'; omega)).mp (by simpa only [ite_true] using ht)
        simp only [ite_true] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' - 2 ∧ y % 2 = 1))) = true at ht'
        rw [hEqA'] at ht'
        rw [ht'] at h1A'; cases h1A'
      · apply Bool.eq_false_iff.mpr; intro ht
        have hEqB : dPatPhase1B (g.cols n spec.dcol).length b =
            (fun y => decide ((g.cols n spec.dcol).length + 1 ≤ y ∧ y < b ∧ y % 2 = 0)) := by
          funext y; simp [dPatPhase1B]
        have hEqB' : (fun y => decide ((g.cols n' spec.dcol).length + 1 ≤ y ∧ y < b' ∧ y % 2 = 0)) =
            dPatPhase1B (g.cols n' spec.dcol).length b' := by
          funext y; simp [dPatPhase1B]
        rw [hEqB] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          1 (by omega) bα bd hbR (by omega) (by omega) false b b'
          (by omega) (by omega) hbLe hbLe').mp (by simpa only [Bool.false_eq_true, ↓reduceIte] using ht)
        simp only [Bool.false_eq_true, ↓reduceIte] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 1 ≤ y ∧ y < b' ∧ y % 2 = 0))) = true at ht'
        rw [hEqB'] at ht'
        rw [ht'] at h1B'; cases h1B'
  | stacked2B =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind' ⊢
    obtain ⟨⟨hdOdd', hdLt'⟩, hSt'⟩ := hKind'
    have hdOdd : (g.cols n spec.dcol).length % 2 = 1 := by
      rw [g.cols_parity]; rwa [g.cols_parity] at hdOdd'
    have hdLt : (g.cols n spec.dcol).length + 2 < H := by
      have h1 : evalAnchor n' (oddTopA g spec.dcol) - evalAnchor n' (oddCeilA h k) ≤ -3 := by
        rw [evalAnchor_top, evalAnchor_ceil]; rw [g.cols_len] at hdLt'; dsimp only [H'] at hdLt'; omega
      have h2 := (ground_lt_clip_iff g n (oddTopA g spec.dcol) (oddCeilA h k) (-3)
        (oddAnchorRange_top g spec.dcol) (oddAnchorRange_ceil g) (by omega) (by omega)).mpr h1
      rw [evalAnchor_top, evalAnchor_ceil] at h2; rw [g.cols_len]; dsimp only [H]; omega
    refine ⟨⟨hdOdd, hdLt⟩, ?_⟩
    cases hB' : stacked2BOpt H' (g.cols n') spec.dcol with
    | none => simp [hB'] at hSt'
    | some b' =>
      simp only [hB'] at hSt'
      obtain ⟨bα, bd, b, hbR, hbdLo, hbdHi, hbEq', hbEq, hB⟩ := stacked2B_clip_exists g n spec.dcol hB'
      have hBH : stacked2BOpt H (g.cols n) spec.dcol = some b := hB
      simp only [hBH]
      have hcsNeD : spec.cstar ≠ spec.dcol := by
        intro heq
        have ep := validEvenPairs_spec hPairs
        have hce := ep.cstarEven; rw [heq] at hce; omega
      have hbSpec := ((firstMatching_some _ _ _).mp hB).2.1
      have hbSpec' := ((firstMatching_some _ _ _).mp hB').2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq, isStaticBlackThreat_iff] at hbSpec hbSpec'
      have hbEven : b % 2 = 0 := hbSpec.1.1.2
      have hbEven' : b' % 2 = 0 := hbSpec'.1.1.2
      have hb1Odd : (b + 1) % 2 = 1 := by omega
      have hb1Odd' : (b' + 1) % 2 = 1 := by omega
      have hb1Le : b + 1 ≤ H := Nat.le_of_lt hbSpec.2.2.1
      have hb1Le' : b' + 1 ≤ H' := Nat.le_of_lt hbSpec'.2.2.1
      have hbLe : b ≤ H := by omega
      have hbLe' : b' ≤ H' := by omega
      unfold checkStackedPatterns at hSt' ⊢
      rw [List.all_eq_true] at hSt' ⊢
      intro o ho
      have ⟨hP0', hP1'⟩ := Bool.and_eq_true_iff.mp (hSt' o ho)
      rw [Bool.not_eq_true'] at hP0'
      rw [Bool.and_eq_true, Bool.not_eq_true']
      have hP0 : hasFourBounded H (wMaxStacked H (g.cols n) spec.cstar spec.dcol o
          (dPatPhase0 (g.cols n spec.dcol).length b)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        have hEq0 : dPatPhase0 (g.cols n spec.dcol).length b =
            (fun y => decide ((g.cols n spec.dcol).length + 0 ≤ y ∧ y < b ∧ y % 2 = 1)) := by
          funext y; simp [dPatPhase0]
        have hEq0' : (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' ∧ y % 2 = 1)) =
            dPatPhase0 (g.cols n' spec.dcol).length b' := by
          funext y; simp [dPatPhase0]
        rw [hEq0] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          0 (by omega) bα bd hbR (by omega) (by omega) true b b'
          (by omega) (by omega) hbLe hbLe').mp (by simpa only [ite_true] using ht)
        simp only [ite_true] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' ∧ y % 2 = 1))) = true at ht'
        rw [hEq0'] at ht'
        rw [ht'] at hP0'; cases hP0'
      refine ⟨hP0, ?_⟩
      rw [checkStackedPhase1_iff hOdd (g.cols_fits n 0) hcsNeD hdOdd hb1Odd hb1Le]
      rw [checkStackedPhase1_iff hOdd' (g.cols_fits n' 0) hcsNeD hdOdd' hb1Odd' hb1Le'] at hP1'
      intro hHdLtB1
      have hHdLtB1' : (g.cols n' spec.dcol).length < b' + 1 := by
        have h1 : evalAnchor n (oddTopA g spec.dcol) - evalAnchor n bα ≤ bd := by
          rw [evalAnchor_top]; rw [g.cols_len] at hHdLtB1; omega
        have h2 := (ground_lt_clip_iff g n (oddTopA g spec.dcol) bα bd
          (oddAnchorRange_top g spec.dcol) hbR (by omega) (by omega)).mp h1
        rw [evalAnchor_top] at h2; rw [g.cols_len]; dsimp only [n']; omega
      obtain ⟨h1A', h1B'⟩ := hP1' hHdLtB1'
      refine ⟨?_, ?_⟩
      · apply Bool.eq_false_iff.mpr; intro ht
        have hEqA : dPatPhase1A (g.cols n spec.dcol).length (b + 1) =
            (fun y => decide ((g.cols n spec.dcol).length + 0 ≤ y ∧ y < b + 1 - 2 ∧ y % 2 = 1)) := by
          funext y; simp [dPatPhase1A]
        have hEqA' : (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' + 1 - 2 ∧ y % 2 = 1)) =
            dPatPhase1A (g.cols n' spec.dcol).length (b' + 1) := by
          funext y; simp [dPatPhase1A]
        rw [hEqA] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          0 (by omega) bα (bd - 1) hbR (by omega) (by omega) true (b + 1 - 2) (b' + 1 - 2)
          (by omega) (by omega) (by omega) (by dsimp only [H', n'] at hb1Le'; omega)).mp (by simpa only [ite_true] using ht)
        simp only [ite_true] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 0 ≤ y ∧ y < b' + 1 - 2 ∧ y % 2 = 1))) = true at ht'
        rw [hEqA'] at ht'
        rw [ht'] at h1A'; cases h1A'
      · apply Bool.eq_false_iff.mpr; intro ht
        have hEqB : dPatPhase1B (g.cols n spec.dcol).length (b + 1) =
            (fun y => decide ((g.cols n spec.dcol).length + 1 ≤ y ∧ y < b + 1 ∧ y % 2 = 0)) := by
          funext y; simp [dPatPhase1B]
        have hEqB' : (fun y => decide ((g.cols n' spec.dcol).length + 1 ≤ y ∧ y < b' + 1 ∧ y % 2 = 0)) =
            dPatPhase1B (g.cols n' spec.dcol).length (b' + 1) := by
          funext y; simp [dPatPhase1B]
        rw [hEqB] at ht
        have ht' := (hasFour_wMaxStacked_clip_iff g n spec.cstar spec.dcol caps hCaps hCaps' o
          1 (by omega) bα (bd + 1) hbR (by omega) (by omega) false (b + 1) (b' + 1)
          (by omega) (by omega) hb1Le hb1Le').mp (by simpa only [Bool.false_eq_true, ↓reduceIte] using ht)
        simp only [Bool.false_eq_true, ↓reduceIte] at ht'
        change hasFourBounded H' (wMaxStacked H' (g.cols n') spec.cstar spec.dcol o
            (fun y => decide ((g.cols n' spec.dcol).length + 1 ≤ y ∧ y < b' + 1 ∧ y % 2 = 0))) = true at ht'
        rw [hEqB'] at ht'
        rw [ht'] at h1B'; cases h1B'

end

-- ============================================================================
-- 5. Physical SW.series Bridge, Packed Box Checker, and `oddConeLeafCheck`
-- ============================================================================

section

private theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

private theorem bif_dec {α : Type} (P : Prop) [Decidable P] (t e : α) :
    (bif decide P then t else e) = if P then t else e := by
  by_cases h : P <;> simp [h]

/-- Physical warp law: `w.push m` embeds old row `m`, and between `w.push m` and `w.push (m+1)`
    it repeats old rows `m - 1`, `m` alternately. -/
structure WarpLaw (xs : List Nat) (w : Warp) : Prop where
  mono : ∀ {m n}, m < n → w.push m < w.push n
  location : ∀ m, w.push m = m + 2 * xs.countP (fun a => decide (a < m))
  original : ∀ m, w.pull (w.push m) = m
  previous : ∀ m, w.pull (w.push m - 1) = m - 1
  gap : ∀ m y, w.push m < y → y < w.push (m + 1) →
    w.pull y = if y % 2 = m % 2 then m else m - 1

private theorem warp_add {xs w} (hw : WarpLaw xs w) (a : Nat) :
    WarpLaw (xs ++ [a]) (addCut w a) := by
  have order (m n : Nat) : w.push m ≤ w.push n ↔ m ≤ n := by
    constructor
    · intro h
      exact Nat.le_of_not_gt (fun gt => (Nat.not_lt_of_ge h) (hw.mono gt))
    · intro h
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact Nat.le_of_lt (hw.mono h)
      · exact Nat.le_refl _
  constructor
  · intro m n h
    exact (up_lt ..).mpr (hw.mono h)
  · intro m
    change up (w.push a) (w.push m) = _
    simp only [up, order, List.countP_append]
    by_cases h : a < m
    · simp [Nat.not_le.mpr h, h, hw.location]; omega
    · simp [Nat.le_of_not_lt h, h, hw.location]
  · intro m
    change w.pull (down _ (up _ _)) = _
    rw [down_up, hw.original]
  · intro m
    change w.pull (down _ (up _ _ - 1)) = _
    rw [down_up_prev, hw.previous]
  · intro m y lo hi
    change up (w.push a) (w.push m) < y at lo
    change y < up (w.push a) (w.push (m + 1)) at hi
    change w.pull (down (w.push a) y) = _
    simp only [up, order] at lo hi
    by_cases left : m < a
    · rw [ite_eq_left (by omega)] at lo hi
      rw [down, ite_eq_left (by have := (order (m + 1) a).mpr (by omega); omega)]
      exact hw.gap m y lo hi
    · by_cases right : a < m
      · rw [ite_eq_right (by omega)] at lo hi
        have lt := hw.mono right
        rw [down, ite_eq_right (by omega), hw.gap m (y - 2) (by omega) (by omega)]
        rw [show (y - 2) % 2 = y % 2 by omega]
      · have e : a = m := by omega
        subst m
        rw [ite_eq_left (by omega)] at lo
        rw [ite_eq_right (by omega)] at hi
        have parity := hw.location a
        rw [down, ite_eq_right (by omega)]
        by_cases next : y = w.push a + 1
        · rw [show y - 2 = w.push a - 1 by omega, hw.previous, ite_eq_right (by omega)]
        by_cases next' : y = w.push a + 2
        · rw [show y - 2 = w.push a by omega, hw.original, ite_eq_left (by omega)]
        · rw [hw.gap a (y - 2) (by omega) (by omega)]
          rw [show (y - 2) % 2 = y % 2 by omega]

theorem warp_law (xs : List Nat) : WarpLaw xs (warp xs) := by
  suffices aux : ∀ ys : List Nat, WarpLaw ys.reverse (warp ys.reverse) by
    simpa using aux xs.reverse
  intro ys
  induction ys with
  | nil =>
    refine ⟨fun h => h, fun _ => by simp [warp, ident], fun _ => rfl, fun _ => rfl, ?_⟩
    intro m y lo hi
    change m < y at lo
    change y < m + 1 at hi
    omega
  | cons a as ih => simpa [warp, List.foldl_append] using warp_add ih a

private def expand (f : Nat → Rank) (n : Nat → Nat) : Nat → List Rank
  | 0 => []
  | t + 1 => expand f n t ++ List.replicate (n t) (f t)

private theorem expand_length (f : Nat → Rank) (n : Nat → Nat) (t : Nat) :
    (expand f n t).length = sumPrefix n t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [expand, sumPrefix, ih]

private theorem expand_congr {f : Nat → Rank} {n d : Nat → Nat} {t : Nat}
    (eq : ∀ i, i < t → n i = d i) : expand f n t = expand f d t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [expand, expand, ih (fun i hi => eq i (by omega)), eq t (by omega)]

private theorem expand_more (f : Nat → Rank) (n : Nat → Nat) {i t : Nat} (hi : i < t) :
    (expand f (fun j => if j = i then n j + 1 else n j) t).Perm (f i :: expand f n t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : i = t
    · subst i
      simp only [expand, ↓reduceIte, List.replicate_succ]
      rw [expand_congr (d := n) (fun j hj => ite_eq_right (by omega))]
      exact List.perm_middle
    · simp only [expand, ite_eq_right (Ne.symm e)]
      exact (ih (by omega)).append_right _

private theorem chart_multiplicities {xs : List Rank} {f : Nat → Rank} {k : Nat}
    (covered : ∀ a ∈ xs, ∃ i : Fin k, f i = a) :
    ∃ v : Fin k → Nat, xs.Perm (expand f (Encoding.pad v) k) := by
  suffices aux : ∃ n, xs.Perm (expand f n k) by
    obtain ⟨n, hn⟩ := aux
    refine ⟨fun i => n i, ?_⟩
    rwa [expand_congr (n := Encoding.pad _) (d := n) (fun j hj => by simp [Encoding.pad, hj])]
  induction xs with
  | nil =>
    refine ⟨fun _ => 0, ?_⟩
    suffices e : ∀ t, expand f (fun _ => 0) t = [] by rw [e]
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [expand, ih]
  | cons a as ih =>
    obtain ⟨n, hn⟩ := ih (fun z hz => covered z (by simp [hz]))
    obtain ⟨i, ei⟩ := covered a (by simp)
    exact ⟨_, (List.Perm.cons a hn).trans (ei ▸ (expand_more f n i.isLt).symm)⟩

private theorem expand_count (f : Nat → Rank) (n : Nat → Nat) (t : Nat) (c : Col) (r : Nat) :
    (profile c (expand f n t)).countP (fun a => decide (a < r + 1)) =
      Encoding.weight (fun i => f i c) r n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa [expand, profile, List.countP_append, List.countP_replicate, Encoding.weight,
      Nat.lt_succ_iff] using congrArg (· + (if f t c ≤ r then n t else 0)) ih

theorem interval_index (f : Nat → Nat) {a b z : Nat} (lo : f a ≤ z) (hi : z < f b) (le : a ≤ b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ z ∧ z < f (i + 1) := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    rw [e] at lo; omega
  | succ b ih =>
    have ne : a ≠ b + 1 := fun e => (Nat.not_lt_of_ge (e ▸ lo)) hi
    by_cases h : f b ≤ z
    · exact ⟨b, by omega, by omega, h, hi⟩
    · obtain ⟨i, ai, ib, il, iu⟩ := ih (by omega) (by omega)
      exact ⟨i, ai, by omega, il, iu⟩

private def oddPhase (b : Board6) (c : Col) (l parity : Nat) : Bool :=
  if parity % 2 = l % 2 then b.stoneB c (l - 2) else b.stoneB c (l - 1)

private abbrev oddLevels {h k : Nat} (g : OddFrame h k) (i : Nat) (c : Col) : Nat :=
  Encoding.levelAt g.chain c i

private theorem original_black_odd (p : OddRep) (c : Col) {i : Nat} (hi : i < (p.cols c).len) :
    (p.pos.col c).read (i + 1) = .stone false ↔ p.board.stoneB c i = true := by
  change (if i < (p.cols c).len then Cell.stone (!((p.cols c).black.testBit i)) else .air) = _ ↔ _
  cases h : (p.cols c).black.testBit i <;> simp [hi, OddRep.board, h]

/-- Identify the physical SW series columns with `g.cols n` for any `OddRep` and `OddFrame`. -/
private theorem frame_series_odd {k : Nat} (p : OddRep) (g : OddFrame p.h k) (n : Nat → Nat)
    (hbase : g.base = p.board)
    (two : ∀ (j : Fin k) c, 2 ≤ (g.chain.shape j).level c)
    (evenBit : ∀ (j : Fin k) c, (g.chain.shape j).evenBlack c = oddPhase g.base c ((g.chain.shape j).level c) 0)
    (oddBit : ∀ (j : Fin k) c, (g.chain.shape j).oddBlack c = oddPhase g.base c ((g.chain.shape j).level c) 1)
    (st : ∀ c, Stack ((series p.pos (expand (oddLevels g) n k)).col c)) :
    posToCols (series p.pos (expand (oddLevels g) n k)) = g.cols n := by
  let X := expand (oddLevels g) n k
  let w := fun c => warp (profile c X)
  have law (c) : WarpLaw (profile c X) (w c) := warp_law _
  have hLenBase (c : Col) : g.base.ht c = (p.cols c).len := by rw [hbase]; rfl
  have loc (c i) : (w c).push (i + 1) = Encoding.rowOf g.chain n c i + 1 := by
    rw [(law c).location, expand_count]
    change i + 1 + 2 * Encoding.weight (Encoding.levelAt g.chain c) i n k =
      i + 2 * Encoding.weight (Encoding.levelAt g.chain c) i n k + 1
    omega
  have ht (c) : (posToCols (series p.pos X) c).length = (g.cols n c).length := by
    rw [posToCols_length, g.cols_len]
    change (w c).push ((p.cols c).len + 1) - 1 = Encoding.rowOf g.chain n c (g.base.ht c)
    rw [← hLenBase c, loc]; omega
  have hOrig (c i : _) (hi : i < g.base.ht c) :
      (p.pos.col c).read (i + 1) = .stone false ↔ g.base.stoneB c i = true := by
    rw [hbase] at hi ⊢
    exact original_black_odd p c hi
  have gap_color (c l y : _) (hl : 2 ≤ l) (mat : l ≤ g.base.ht c)
      (lo : (w c).push l < y + 1) (hi : y + 1 < (w c).push (l + 1)) :
      (p.pos.col c).read ((w c).pull (y + 1)) = .stone false ↔ oddPhase g.base c l y = true := by
    rw [(law c).gap l (y + 1) lo hi]
    unfold oddPhase
    by_cases eq : y % 2 = l % 2
    · rw [ite_eq_left eq, ite_eq_right (by omega)]
      simpa only [show l - 2 + 1 = l - 1 by omega] using hOrig c (l - 2) (by omega)
    · rw [ite_eq_right eq, ite_eq_left (by omega)]
      simpa only [show l - 1 + 1 = l by omega] using hOrig c (l - 1) (by omega)
  have start (c l : _) (hl : 0 < l) :
      (w c).push l = l + 2 * sumPrefix n (Encoding.cutN (Encoding.levelAt g.chain c) (l - 1) k) := by
    have e := loc c (l - 1)
    rw [show l - 1 + 1 = l by omega, Encoding.rowOf_anchor] at e
    omega
  have old (c i : _) (hi : i < g.base.ht c) :
      (p.pos.col c).read ((w c).pull (Encoding.rowOf g.chain n c i + 1)) = .stone false ↔
        g.base.stoneB c i = true := by
    rw [← loc, (law c).original]
    exact hOrig c i hi
  have phase_iff (j : Fin k) (c y : _) :
      oddPhase g.base c ((g.chain.shape j).level c) y = true ↔
        (y % 2 = 1 ∧ (g.chain.shape j).oddBlack c = true) ∨
        (y % 2 ≠ 1 ∧ (g.chain.shape j).evenBlack c = true) := by
    by_cases eq : y % 2 = 1
    · simp [eq, oddBit, oddPhase]
    · simp [evenBit, oddPhase, show y % 2 = 0 by omega]
  have inkEq (c y) : (p.pos.col c).read ((w c).pull (y + 1)) = .stone false ↔
      Encoding.ink g.chain n c y := by
    constructor
    · intro black
      have bound : y + 1 < (w c).push (g.base.ht c + 1) := by
        apply Nat.lt_of_not_ge
        intro ge
        have ge' : ((series p.pos X).col c).top ≤ y + 1 := by
          change (w c).push ((p.cols c).len + 1) ≤ y + 1
          rwa [← hLenBase c]
        have ha := (st c).air (y + 1) ge'
        change (p.pos.col c).read ((w c).pull (y + 1)) = .air at ha
        rw [ha] at black
        contradiction
      have first : (w c).push 1 = 1 := by
        rw [loc c 0]
        suffices e : Encoding.cutN (Encoding.levelAt g.chain c) 0 k = 0 by
          simp [Encoding.rowOf_anchor, e, sumPrefix]
        by_cases zero : k = 0
        · subst k; rfl
        · let j : Fin k := ⟨0, by omega⟩
          have t := two j c
          have e := Encoding.stone_gap_prefix g.chain c 0 j
          change 0 < _ ↔ _ at e
          omega
      obtain ⟨l, hl, lh, low, high⟩ := interval_index ((w c).push) (a := 1)
        (b := g.base.ht c + 1) (z := y + 1) (by omega) bound (by omega)
      by_cases atOld : (w c).push l = y + 1
      · have yy : y = Encoding.rowOf g.chain n c (l - 1) := by
          have e := loc c (l - 1)
          rw [show l - 1 + 1 = l by omega, atOld] at e
          omega
        subst y
        exact .inl ⟨⟨l - 1, by omega⟩, (old c _ (by omega)).mp black, rfl⟩
      · let f := Encoding.levelAt g.chain c
        let lo := Encoding.cutN f (l - 1) k
        let hi := Encoding.cutN f l k
        have le : lo ≤ hi := by
          by_cases e : lo = 0
          · omega
          have lk : lo ≤ k := Encoding.cutN_le ..
          let j : Fin k := ⟨lo - 1, by omega⟩
          have t := (Encoding.stone_gap_prefix g.chain c (l - 1) j).mp
            (show j.val < lo by dsimp [j]; omega)
          have u : j.val < hi := (Encoding.stone_gap_prefix g.chain c l j).mpr (by omega)
          dsimp [j] at u
          omega
        have L := start c l (by omega)
        have U := loc c l
        rw [Encoding.rowOf_anchor] at U
        change (w c).push l = l + 2 * sumPrefix n lo at L
        change (w c).push (l + 1) = l + 2 * sumPrefix n hi + 1 at U
        obtain ⟨i, li, iu, il, ir⟩ := interval_index (fun z => l + 2 * sumPrefix n z)
          (a := lo) (b := hi) (z := y) (by omega) (by omega) le
        have ik : hi ≤ k := Encoding.cutN_le ..
        let j : Fin k := ⟨i, by omega⟩
        have upper := (Encoding.stone_gap_prefix g.chain c l j).mp iu
        have notLower : ¬ (g.chain.shape j).level c ≤ l - 1 := fun h =>
          (Nat.not_lt_of_ge li) ((Encoding.stone_gap_prefix g.chain c (l - 1) j).mpr h)
        have eq : (g.chain.shape j).level c = l := by omega
        have mat : l ≤ g.base.ht c := by omega
        refine .inr ⟨j, by omega, ?_, ?_, (phase_iff j c y).mp ?_⟩
        · simpa [Encoding.gapBase, eq, Nat.min_eq_left mat, j] using il
        · simpa [Encoding.gapBase, eq, Nat.min_eq_left mat, j] using ir
        · rw [eq]
          exact (gap_color c l y (eq ▸ two j c) mat (by omega) high).mp black
    · rintro (⟨i, black, rfl⟩ | ⟨j, mat, low, high, color⟩)
      · exact (old c i i.isLt).mpr black
      · let l := (g.chain.shape j).level c
        have t : 2 ≤ l := two j c
        have lo : Encoding.cutN (Encoding.levelAt g.chain c) (l - 1) k ≤ j.val :=
          Nat.le_of_not_gt fun e => (show ¬ l ≤ l - 1 by omega)
            ((Encoding.stone_gap_prefix g.chain c _ j).mp e)
        have hi := (Encoding.stone_gap_prefix g.chain c l j).mpr (Nat.le_refl l)
        have a := sumPrefix_mono n lo
        have b : sumPrefix n (j.val + 1) ≤ sumPrefix n (Encoding.cutN (Encoding.levelAt g.chain c) l k) :=
          sumPrefix_mono n (by omega)
        have L := start c l (by omega)
        have U := loc c l
        rw [Encoding.rowOf_anchor] at U
        simp only [Encoding.gapBase, Nat.min_eq_left mat] at low high
        change l + 2 * sumPrefix n j.val ≤ y at low
        change y < l + 2 * sumPrefix n (j.val + 1) at high
        exact (gap_color c l y t mat (by omega) (by omega)).mpr ((phase_iff j c y).mpr color)
  funext c
  apply List.ext_getElem (ht c)
  intro y h1 h2
  simp only [posToCols, OddFrame.cols, List.getElem_ofFn]
  change (((p.pos.col c).read ((w c).pull (y + 1)) == .stone false)) = (g.board n).stoneB c y
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, inkEq c y, g.board_ink]

def oddAirRank (p : Pos) : Rank := fun c => (p.col c).top + 1

private theorem air_front (p : Pos) (st : ∀ c, Stack (p.col c)) (xs : List Rank)
    (bounded : ∀ z ∈ xs, Below z (oddAirRank p)) (a : Nat) :
    series p (List.replicate a (oddAirRank p) ++ xs) = airExtendPos (series p xs) a := by
  have one (ys : List Rank) (ok : ∀ z ∈ ys, Below z (oddAirRank p)) :
      series p (oddAirRank p :: ys) = airExtendPos (series p ys) 1 := by
    have eq : ys.map (imageRank (oddAirRank p)) = ys := by
      calc
        _ = ys.map id := List.map_congr_left fun z hz => funext fun c => ite_eq_left (ok z hz c)
        _ = ys := by simp
    have cols : (stretch p (oddAirRank p)).col = p.col :=
      funext fun c => air_cut_eq (st c).air
    rw [series_cons, eq]
    apply Pos.ext
    · change p.h + 2 + 2 * ys.length = p.h + 2 * ys.length + 2 * 1
      omega
    · change (fun c => evalAxis ((stretch p (oddAirRank p)).col c) _) = _
      rw [cols]; rfl
  induction a with
  | zero => simp [airExtendPos]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, one, ih]
    · exact Pos.ext (by simp [airExtendPos]; omega) rfl
    · intro z hz
      rcases List.mem_append.mp hz with hr | hr
      · rw [(List.mem_replicate.mp hr).2]
        exact fun _ => Nat.le_refl _
      · exact bounded z hr

theorem coneStacks {p r : Pos} (h : Cone p r) (st : ∀ c, Stack (p.col c)) :
    ∀ c, Stack (r.col c) := by
  induction h with
  | base => exact st
  | step _ ok _ ih => exact ih (stack_stretch ok st)

theorem live_cone {p r : Pos} (h : Cone p r) (hl : Live p) : Live r :=
  ⟨fun hb => hl.1 ((four_cone h false).mp hb),
   fun hw => hl.2.1 ((four_cone h true).mp hw),
   let ⟨c, hc⟩ := hl.2.2; ⟨c, (free_cone h c).mpr hc⟩⟩

-- Fast packed chart expansion and tight-box checking

private def sliceBits (lo hi : Nat) : Nat := lowBits (hi - lo) <<< lo

private theorem sliceBits_bit (lo hi y : Nat) :
    (sliceBits lo hi).testBit y = true ↔ lo ≤ y ∧ y < hi := by
  simp only [sliceBits, lowBits, Nat.testBit_shiftLeft, Bool.and_eq_true,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

private theorem shifted_slice_bit (raw lo hi off y : Nat) :
    ((raw &&& sliceBits lo hi) <<< off).testBit y = true ↔
      ∃ x, lo ≤ x ∧ x < hi ∧ raw.testBit x = true ∧ y = x + off := by
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq,
    sliceBits_bit]
  constructor
  · rintro ⟨h, bit, lo', hi'⟩
    exact ⟨y - off, lo', hi', bit, by omega⟩
  · rintro ⟨x, lo', hi', bit, rfl⟩
    simpa using And.intro (Nat.le_add_left off x) (And.intro bit (And.intro lo' hi'))

private def oldBands (raw : Nat) (level n : Nat → Nat) : Nat → Nat → Nat
  | 0, top => raw &&& lowBits top
  | j + 1, top =>
    let lo := level j
    oldBands raw level n j (bif Nat.ble top lo then top else lo) |||
      ((raw &&& sliceBits lo top) <<< (2 * sumPrefix n (j + 1)))

private theorem oldBands_bit (raw : Nat) (level n : Nat → Nat) (j top y : Nat)
    (sorted : ∀ a b, a ≤ b → b < j → level a ≤ level b) :
    (oldBands raw level n j top).testBit y = true ↔
      ∃ x, x < top ∧ raw.testBit x = true ∧ y = x + 2 * Encoding.weight level x n j := by
  induction j generalizing top y with
  | zero =>
    simp only [oldBands, lowBits, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Encoding.weight, Nat.mul_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨y, h.2, h.1, rfl⟩, fun ⟨_, cap, bit, rfl⟩ => ⟨bit, cap⟩⟩
  | succ j ih =>
    have cut : (bif Nat.ble top (level j) then top else level j) = min top (level j) := by
      rw [ble_dec, bif_dec]; rfl
    have prev := ih (min top (level j)) y (fun a b ab bj => sorted a b ab (by omega))
    have allWeight (x) (hx : level j ≤ x) :
        Encoding.weight level x n (j + 1) = sumPrefix n (j + 1) :=
      Encoding.weight_all _ _ _ _ fun i hi => Nat.le_trans (sorted i j (by omega) (by omega)) hx
    simp only [oldBands, cut, Nat.testBit_or, Bool.or_eq_true, prev, shifted_slice_bit, Nat.lt_min]
    constructor
    · rintro (⟨x, ⟨cap, before⟩, bit, eq⟩ | ⟨x, after, cap, bit, eq⟩)
      · exact ⟨x, cap, bit, by simpa [Encoding.weight, Nat.not_le_of_lt before] using eq⟩
      · exact ⟨x, cap, bit, by rwa [allWeight x after]⟩
    · rintro ⟨x, cap, bit, eq⟩
      by_cases after : level j ≤ x
      · exact .inr ⟨x, after, cap, bit, by rwa [allWeight x after] at eq⟩
      · exact .inl ⟨x, ⟨cap, by omega⟩, bit, by simpa [Encoding.weight, after] using eq⟩

private def altBits : Nat → Nat
  | 0 => 0
  | n + 1 => altBits n ||| 2 ^ (2 * n)

private theorem altBits_bit (n y : Nat) :
    (altBits n).testBit y = true ↔ y % 2 = 0 ∧ y < 2 * n := by
  induction n with
  | zero => simp [altBits]
  | succ n ih =>
    simp only [altBits, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    omega

private def parityBits (hi : Nat) (even odd : Bool) : Nat :=
  let ev := altBits ((hi + 1) / 2)
  (bif even then ev else 0) ||| (bif odd then ev <<< 1 else 0)

private theorem parityBits_bit {hi y : Nat} (lt : y < hi) (even odd : Bool) :
    (parityBits hi even odd).testBit y = true ↔
      (y % 2 = 1 ∧ odd = true) ∨ (y % 2 ≠ 1 ∧ even = true) := by
  cases even <;> cases odd <;>
    simp [parityBits, Nat.testBit_shiftLeft, altBits_bit, Nat.testBit_or] <;> omega

private def phaseBit (raw cut parity : Nat) : Bool :=
  bit raw (bif Nat.beq (parity % 2) (cut % 2) then cut - 2 else cut - 1)

private theorem phaseBit_eq (p : OddRep) (c : Col) (l q : Nat) :
    phaseBit (p.cols c).black l q = oddPhase p.board c l q := by
  simp only [phaseBit, beq_dec, bif_dec, bit_eq, oddPhase, OddRep.board]
  split <;> rfl

private def insertedBands (ht raw : Nat) (level n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let l := level j
    insertedBands ht raw level n j ||| (bif Nat.ble l ht then
      let lo := l + 2 * sumPrefix n j
      let hi := lo + 2 * n j
      sliceBits lo hi &&& parityBits hi (phaseBit raw l 0) (phaseBit raw l 1)
    else 0)

private theorem insertedBands_bit (ht raw : Nat) (level n : Nat → Nat) (k y : Nat) :
    (insertedBands ht raw level n k).testBit y = true ↔ ∃ j < k,
      level j ≤ ht ∧ level j + 2 * sumPrefix n j ≤ y ∧ y < level j + 2 * sumPrefix n (j + 1) ∧
      ((y % 2 = 1 ∧ phaseBit raw (level j) 1 = true) ∨
       (y % 2 ≠ 1 ∧ phaseBit raw (level j) 0 = true)) := by
  induction k with
  | zero => simp [insertedBands]
  | succ k ih =>
    have step (P : Nat → Prop) : (∃ j < k + 1, P j) ↔ (∃ j < k, P j) ∨ P k := by
      constructor
      · rintro ⟨j, h, hj⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
        · exact .inl ⟨j, lt, hj⟩
        · exact .inr hj
      · rintro (⟨j, h, hj⟩ | hk)
        · exact ⟨j, by omega, hj⟩
        · exact ⟨k, by omega, hk⟩
    rw [step, insertedBands, Nat.testBit_or, Bool.or_eq_true, ih]
    apply or_congr_right
    rw [ble_dec, bif_dec]
    by_cases mat : level k ≤ ht
    · simp only [mat, ite_true, true_and, Nat.testBit_and, Bool.and_eq_true, sliceBits_bit,
        sumPrefix, Nat.mul_add, ← Nat.add_assoc]
      constructor
      · rintro ⟨⟨lo, hi⟩, pb⟩
        exact ⟨lo, hi, (parityBits_bit hi ..).mp pb⟩
      · rintro ⟨lo, hi, pb⟩
        exact ⟨⟨lo, hi⟩, (parityBits_bit hi ..).mpr pb⟩
    · simp [mat]

private def chartValid (p : OddRep) (xs : List Rank) : Prop :=
  (∀ (i : Fin xs.length) c, 2 ≤ xs[i] c ∧
    (xs[i] c ≤ (p.cols c).len ∨ xs[i] c = (p.cols c).len + 2)) ∧
  ∀ i j : Fin xs.length, i.val ≤ j.val → Below xs[i] xs[j]

private def ranksSortedP : List Rank → Bool
  | [] => true
  | a :: tail => (tail.all fun b => allCols fun c => Nat.ble (a c) (b c)) && ranksSortedP tail

private theorem ranksSortedP_iff (xs : List Rank) :
    ranksSortedP xs = true ↔ xs.Pairwise Below := by
  induction xs with
  | nil => simp [ranksSortedP]
  | cons a xs ih => simp [ranksSortedP, List.pairwise_cons, ih, allCols_iff, Nat.ble_eq, Below]

def chartValidP (p : OddRep) (xs : List Rank) : Bool :=
  (xs.all fun z => allCols fun c =>
    let ht := (p.cols c).len
    Nat.ble 2 (z c) && (Nat.ble (z c) ht || Nat.beq (z c) (ht + 2))) && ranksSortedP xs

private theorem chartValidP_iff (p : OddRep) (xs : List Rank) :
    chartValidP p xs = true ↔ chartValid p xs := by
  simp only [chartValidP, chartValid, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, allCols_iff,
    Nat.ble_eq, Nat.beq_eq, ranksSortedP_iff, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨valid, ord⟩
    refine ⟨fun i => valid _ (List.getElem_mem ..), fun i j ij => ?_⟩
    rcases Nat.lt_or_eq_of_le ij with lt | eq
    · exact ord _ _ i.isLt j.isLt lt
    · have eq' := Fin.ext eq
      subst j
      exact fun _ => Nat.le_refl _
  · rintro ⟨valid, ord⟩
    refine ⟨fun a ha => ?_, fun i j hi hj ij => ord ⟨i, hi⟩ ⟨j, hj⟩ (Nat.le_of_lt ij)⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact valid i

private def makeOddFrame (p : OddRep) (xs : List Rank) (hb : p.h % 2 = 1 ∧ ∀ c, (p.cols c).len ≤ p.h)
    (hc : chartValid p xs) : OddFrame p.h xs.length where
  base := p.board
  fits := hb.2
  odd := hb.1
  chain :=
    { shape := fun i =>
        { level := xs[i]
          valid := fun c => (hc.1 i c).2
          evenBlack := fun c => oddPhase p.board c (xs[i] c) 0
          oddBlack := fun c => oddPhase p.board c (xs[i] c) 1 }
      sorted := hc.2 }

private def chartInkP (p : OddRep) (marks : List Rank) (n : Nat → Nat) (c : Col) : Nat :=
  let col := p.cols c
  let level := fun j => (marks.getD j (fun _ => col.len + 2)) c
  oldBands col.black level n marks.length col.len |||
    insertedBands col.len col.black level n marks.length

private theorem chartInkP_bit (p : OddRep) (marks : List Rank) (hb hc) (n : Nat → Nat) (c : Col) (y : Nat) :
    (chartInkP p marks n c).testBit y = true ↔
      Encoding.ink (makeOddFrame p marks hb hc).chain n c y := by
  let g := makeOddFrame p marks hb hc
  have level : (fun j => (marks.getD j (fun _ => (p.cols c).len + 2)) c) =
      Encoding.levelAt g.chain c := by
    funext j
    by_cases hj : j < marks.length <;> simp [Encoding.levelAt, g, makeOddFrame, hj, List.getD, OddRep.board]
  simp only [chartInkP, level, Nat.testBit_or, Bool.or_eq_true,
    oldBands_bit _ _ _ _ _ _ (fun a b ab bk => Encoding.levelAt_mono g.chain c ab bk),
    insertedBands_bit, Encoding.ink]
  apply or_congr
  · constructor
    · rintro ⟨i, hi, bit, eq⟩
      exact ⟨⟨i, hi⟩, bit, eq⟩
    · rintro ⟨i, bit, eq⟩
      exact ⟨i.val, i.isLt, bit, eq⟩
  · constructor
    · rintro ⟨j, hj, mat, lo, hi, ph⟩
      simp only [Encoding.levelAt, dite_eq_left hj, g, makeOddFrame, phaseBit_eq] at mat lo hi ph
      refine ⟨⟨j, hj⟩, mat, ?_, ?_, ph⟩
      · simpa only [Encoding.gapBase, makeOddFrame, OddRep.board, Nat.min_eq_left mat] using lo
      · simpa only [Encoding.gapBase, makeOddFrame, OddRep.board, Nat.min_eq_left mat] using hi
    · rintro ⟨j, mat, lo, hi, ph⟩
      refine ⟨j.val, j.isLt, ?_⟩
      simp only [Encoding.levelAt, dite_eq_left j.isLt]
      refine ⟨mat, ?_, ?_, ?_⟩
      · simpa [Encoding.gapBase, Nat.min_eq_left mat] using lo
      · simpa [Encoding.gapBase, Nat.min_eq_left mat] using hi
      · simpa only [phaseBit_eq, g, makeOddFrame] using ph

def chartColsP (p : OddRep) (marks : List Rank) (n : Nat → Nat) : Col → List Bool :=
  let k := marks.length
  fun c =>
    let col := p.cols c
    let level := fun j => (marks.getD j (fun _ => col.len + 2)) c
    let len := col.len + 2 * Encoding.weight level col.len n k
    let mask := chartInkP p marks n c
    List.ofFn fun i : Fin len => mask.testBit i.val

private theorem chartColsP_eq (p : OddRep) (marks : List Rank) (hb hc) (n : Nat → Nat) :
    chartColsP p marks n = (makeOddFrame p marks hb hc).cols n := by
  let g := makeOddFrame p marks hb hc
  funext c
  have level : (fun j => (marks.getD j (fun _ => (p.cols c).len + 2)) c) =
      Encoding.levelAt g.chain c := by
    funext j
    by_cases hj : j < marks.length <;> simp [Encoding.levelAt, g, makeOddFrame, hj, List.getD, OddRep.board]
  have hLen : (p.cols c).len + 2 * Encoding.weight (fun j => (marks.getD j (fun _ => (p.cols c).len + 2)) c)
      (p.cols c).len n marks.length = (g.board n).ht c := by
    rw [level]; rfl
  apply List.ext_getElem
  · simp only [chartColsP, OddFrame.cols, List.length_ofFn]
    exact hLen
  · intro i h1 h2
    simp only [chartColsP, OddFrame.cols, List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    rw [chartInkP_bit p marks hb hc n c i, g.board_ink]

private def foldCols (f : Nat → Col → Nat) (z : Nat) : Nat :=
  f (f (f (f (f (f z 0) 1) 2) 3) 4) 5

private theorem foldCols_eq (f : Nat → Col → Nat) (z : Nat) :
    foldCols f z = (Encoding.fins 6).xs.foldl f z := rfl

private def mn (a b : Nat) : Nat := bif Nat.ble a b then a else b

/-- Packed per-coordinate tight clipping bound (equal to `oddTightK (makeOddFrame p marks hb hc) r`). -/
def oddTightKP (p : OddRep) (marks : List Rank) (r : Nat) : Nat :=
  if hr : r < marks.length then
    let level := marks[r]'hr
    let hi := foldCols (fun acc c => mx acc (mn (level c) (p.cols c).len)) 0
    let lo := foldCols (fun acc c => mn acc (bif Nat.ble (level c) (p.cols c).len then level c else p.h)) p.h
    (hi - lo + 13) / 2
  else 6

private theorem oddTightKP_eq (p : OddRep) (marks : List Rank) (hb hc) (r : Nat) :
    oddTightKP p marks r = oddTightK (makeOddFrame p marks hb hc) r := by
  unfold oddTightKP oddTightK oddUpperAt oddLowerAt
  by_cases hr : r < marks.length
  · simp only [hr, dite_true, foldCols_eq, oddUpperCol, oddLowerCol, mx, mn, ble_dec, bif_dec,
      ← Nat.max_def, ← Nat.min_def, makeOddFrame, OddRep.board]
    rfl
  · simp only [hr, dite_false, oddUpperCol, oddLowerCol]
    change 6 = (max (max (max (max (max (max 0 0) 0) 0) 0) 0) 0 -
      min (min (min (min (min (min p.h p.h) p.h) p.h) p.h) p.h) p.h + 13) / 2
    simp

/-- Stream the per-coordinate clipped box `[0..bnd off] × ... × [0..bnd (off+k-1)]`,
    with optional fixed prefix `pre` for parallel slicing. -/
def tightVectors (bnd : Nat → Nat) : (k : Nat) → (off : Nat) → List Nat →
    ((Fin k → Nat) → Bool) → Bool
  | 0, _, _, f => f Fin.elim0
  | k + 1, off, [], f => (List.range (bnd off + 1)).all fun d =>
      tightVectors bnd k (off + 1) [] fun v => f (Fin.cases d v)
  | k + 1, off, d :: pre, f =>
      if d ≤ bnd off then tightVectors bnd k (off + 1) pre (fun v => f (Fin.cases d v)) else true

theorem tightVectors_ok {bnd : Nat → Nat} {k off : Nat} {f : (Fin k → Nat) → Bool}
    (ok : tightVectors bnd k off [] f = true) :
    ∀ v : Fin k → Nat, (∀ i : Fin k, v i ≤ bnd (off + i.val)) → f v = true := by
  induction k generalizing off with
  | zero =>
    intro v _
    have eq : v = Fin.elim0 := funext (fun i => i.elim0)
    rw [eq]; exact ok
  | succ k ih =>
    intro v hv
    simp only [tightVectors] at ok
    have first := List.all_eq_true.mp ok (v 0)
      (List.mem_range.mpr (by have := hv 0; simp at this; omega))
    have rest := ih first (fun i => v i.succ) (fun i => by
      have := hv i.succ
      simp only [Fin.val_succ] at this
      rwa [show off + (i.val + 1) = off + 1 + i.val by omega] at this)
    have eq : (Fin.cases (v 0) (fun i => v i.succ) : Fin (k + 1) → Nat) = v :=
      funext (Fin.cases rfl (fun _ => rfl))
    rwa [eq] at rest

/-- One proof per digit in a right-nested conjunction (for splitting box checks across modules). -/
def SlicesOK (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | d :: ds => P d ∧ SlicesOK P ds

theorem SlicesOK.get {P : Nat → Prop} {ds : List Nat} (ok : SlicesOK P ds) {d : Nat}
    (mem : d ∈ ds) : P d := by
  induction ds with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok.1
    · exact ih ok.2 m

theorem SlicesOK.imp {P Q : Nat → Prop} (h : ∀ d, P d → Q d) :
    ∀ {ds : List Nat}, SlicesOK P ds → SlicesOK Q ds
  | [], _ => trivial
  | _ :: _, ⟨a, b⟩ => ⟨h _ a, SlicesOK.imp h b⟩

theorem tightVectors_split {bnd : Nat → Nat} {k off : Nat} {f : (Fin k → Nat) → Bool}
    {pre : List Nat} (short : pre.length < k)
    (parts : SlicesOK (fun d => tightVectors bnd k off (pre ++ [d]) f = true)
      (List.range (bnd (off + pre.length) + 1))) :
    tightVectors bnd k off pre f = true := by
  induction pre generalizing k off with
  | nil =>
    cases k with
    | zero => simp at short
    | succ k =>
      simp only [tightVectors]
      apply List.all_eq_true.mpr
      intro d hd
      have one := parts.get (by simpa using hd)
      have le : d ≤ bnd off := by have := List.mem_range.mp hd; omega
      simpa only [List.nil_append, tightVectors, le, ↓reduceIte] using one
  | cons p ps ih =>
    cases k with
    | zero => simp at short
    | succ k =>
      simp only [tightVectors]
      by_cases hp : p ≤ bnd off
      · simp only [hp, ↓reduceIte]
        apply ih (by simp only [List.length_cons] at short; omega)
        have e : off + (p :: ps).length = off + 1 + ps.length := by simp; omega
        rw [e] at parts
        apply SlicesOK.imp _ parts
        intro d hd
        simpa only [List.cons_append, tightVectors, hp, ↓reduceIte] using hd
      · simp only [hp, ↓reduceIte]

/-- Check a single stone chain `(marks, specs)` on the tight-clipped box (or slice `pre`). -/
def oddBoxSlice (p : OddRep) (marks : List Rank) (specs : List OddCertSpec) (pre : List Nat) : Bool :=
  tightVectors (oddTightKP p marks) marks.length 0 pre fun v =>
    let n := Encoding.pad v
    let H := Encoding.ceiling p.h marks.length n 0
    let cols := chartColsP p marks n
    specs.any (oddPairLeafCheck H cols ·)

def oddBoxCheck (p : OddRep) (marks : List Rank) (specs : List OddCertSpec) : Bool :=
  oddBoxSlice p marks specs []

-- Flat maximal-chain coverage checker

private def rankEqB (a b : Rank) : Bool := allCols fun c => Nat.beq (a c) (b c)

private theorem rankEqB_iff {a b : Rank} : rankEqB a b = true ↔ a = b := by
  simp only [rankEqB, allCols_iff, Nat.beq_eq, funext_iff]

private def belowB (a b : Rank) : Bool := allCols fun c => Nat.ble (a c) (b c)

private theorem belowB_iff {a b : Rank} : belowB a b = true ↔ Below a b := by
  simp only [belowB, allCols_iff, Nat.ble_eq, Below]

private def coversRanks (marks cands : List Rank) : Bool :=
  cands.all fun z => marks.any fun a => rankEqB a z

private theorem coversRanks_iff {marks cands : List Rank} :
    coversRanks marks cands = true ↔ ∀ z ∈ cands, z ∈ marks := by
  simp only [coversRanks, List.all_eq_true, List.any_eq_true, rankEqB_iff]
  constructor
  · intro h z hz; obtain ⟨a, ha, rfl⟩ := h z hz; exact ha
  · intro h z hz; exact ⟨z, h z hz, rfl⟩

private def findIncompPair : List Rank → Option (Rank × Rank)
  | [] => none
  | a :: rest =>
    match rest.find? (fun b => !belowB a b && !belowB b a) with
    | some b => some (a, b)
    | none => findIncompPair rest

private theorem findIncompPair_spec {xs : List Rank} {a b : Rank}
    (h : findIncompPair xs = some (a, b)) :
    ¬ (Below a b ∨ Below b a) := by
  induction xs with
  | nil => simp [findIncompPair] at h
  | cons x rest ih =>
    simp only [findIncompPair] at h
    cases hf : rest.find? (fun y => !belowB x y && !belowB y x) with
    | none =>
      rw [hf] at h
      exact ih h
    | some y =>
      rw [hf] at h
      have hEq : (x, y) = (a, b) := Option.some.inj h
      cases hEq
      have hPred := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPred
      rintro (h1 | h2)
      · have := belowB_iff.mpr h1; rw [this] at hPred; cases hPred.1
      · have := belowB_iff.mpr h2; rw [this] at hPred; cases hPred.2

private def Comparable (xs : List Rank) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, Below a b ∨ Below b a

private theorem chain_comparable {xs : List Rank} (hc : SW.Chain xs) : Comparable xs := by
  induction xs with
  | nil => simp [Comparable]
  | cons a as ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hxs
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl fun _ => Nat.le_refl _
      · exact .inl (hc.1 y hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inr (hc.1 x hxs)
      · exact ih hc.2 x hxs y hy

private def allChainsCoveredAux (chainLists : List (List Rank)) : Nat → List Rank → Bool
  | 0, _ => false
  | fuel + 1, cands =>
    if chainLists.any (fun marks => coversRanks marks cands) then true
    else
      match findIncompPair cands with
      | none => false
      | some (a, b) =>
        allChainsCoveredAux chainLists fuel (cands.filter (fun z => !rankEqB z a)) &&
        allChainsCoveredAux chainLists fuel (cands.filter (fun z => !rankEqB z b))

def allChainsCovered (chainLists : List (List Rank)) (cands : List Rank) : Bool :=
  allChainsCoveredAux chainLists (cands.length + 1) cands

private theorem allChainsCoveredAux_sound {chainLists : List (List Rank)} {fuel : Nat}
    {cands : List Rank} (hOk : allChainsCoveredAux chainLists fuel cands = true)
    {xs : List Rank} (hComp : Comparable xs) (hSub : ∀ z ∈ xs, z ∈ cands) :
    ∃ marks ∈ chainLists, ∀ z ∈ xs, z ∈ marks := by
  induction fuel generalizing cands with
  | zero => simp [allChainsCoveredAux] at hOk
  | succ fuel ih =>
    unfold allChainsCoveredAux at hOk
    by_cases hCov : chainLists.any (fun marks => coversRanks marks cands) = true
    · obtain ⟨marks, hMem, hCr⟩ := List.any_eq_true.mp hCov
      exact ⟨marks, hMem, fun z hz => coversRanks_iff.mp hCr z (hSub z hz)⟩
    · have hCovF : chainLists.any (fun marks => coversRanks marks cands) = false :=
        Bool.eq_false_iff.mpr hCov
      simp only [hCovF, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hPair : findIncompPair cands with
      | none => rw [hPair] at hOk; cases hOk
      | some ab =>
        obtain ⟨a, b⟩ := ab
        rw [hPair] at hOk
        obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hOk
        have hIncomp := findIncompPair_spec hPair
        by_cases ha : a ∈ xs
        · apply ih hB
          intro z hz
          refine List.mem_filter.mpr ⟨hSub z hz, ?_⟩
          rw [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro heq
          have hzb : z = b := rankEqB_iff.mp heq
          exact hIncomp (hComp a ha b (hzb ▸ hz))
        · apply ih hA
          intro z hz
          refine List.mem_filter.mpr ⟨hSub z hz, ?_⟩
          rw [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro heq
          exact ha (rankEqB_iff.mp heq ▸ hz)

/-- C-cone leaf certificate covering all 3 cone classes:
    1. `frozen spec`: no admissible cut shapes on `p`, so `Cone p q → q = p`.
    2. `pureAir spec`: only the pure-air cut shape is admissible and `∀ c, len c + 4 ≤ p.h`.
    3. `stoneChains hasAir chains`: maximal stone-shape chains (plus optional pure-air
       extension when `hasAir = true`), each certified across `[0..oddTightKP p marks i]`. -/
inductive OddConeCert where
  | frozen (spec : OddCertSpec)
  | pureAir (spec : OddCertSpec)
  | stoneChains (hasAir : Bool) (chains : List (List Rank × List OddCertSpec))

private def oddFitsP (p : OddRep) : Bool :=
  (p.h % 2 == 1) && allCols fun c => Nat.ble (p.cols c).len p.h

private theorem oddFitsP_iff (p : OddRep) :
    oddFitsP p = true ↔ p.h % 2 = 1 ∧ ∀ c, (p.cols c).len ≤ p.h := by
  simp only [oddFitsP, Bool.and_eq_true, beq_iff_eq, allCols_iff, Nat.ble_eq]

/-- Kernel-computable C-cone leaf verifier on packed `OddRep`. -/
def oddConeLeafCheckP (p : OddRep) : OddConeCert → Bool
  | .frozen spec =>
    oddFitsP p && (allowedRanksP p).isEmpty && oddPairLeafCheck p.h p.colsList spec
  | .pureAir spec =>
    oddFitsP p &&
    allCols (fun c => Nat.ble ((p.cols c).len + 4) p.h) &&
    ((allowedRanksP p).filter (fun z => !rankEqB z (oddAirRank p.pos))).isEmpty &&
    oddPairLeafCheck p.h p.colsList spec
  | .stoneChains hasAir chains =>
    let air := oddAirRank p.pos
    let stoneCands := (allowedRanksP p).filter (fun z => !rankEqB z air)
    oddFitsP p &&
    (hasAir || !allowedCheckP p air) &&
    allChainsCovered (chains.map Prod.fst) stoneCands &&
    chains.all fun (marks, specs) => chartValidP p marks && oddBoxCheck p marks specs

/-- Kernel-computable C-cone leaf verifier on physical `SW.Pos`. -/
def oddConeLeafCheck (p : Pos) (cert : OddConeCert) : Bool :=
  oddConeLeafCheckP (posToOddRep p) cert

private theorem pad_clip_eq {k : Nat} (K : Nat → Nat) (v : Fin k → Nat) :
    Encoding.pad (fun i : Fin k => min (v i) (K i.val)) = clipVecPer K (Encoding.pad v) := by
  funext i
  unfold Encoding.pad clipVecPer
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

/-- Exact Soundness Theorem for `oddConeLeafCheckP`:
    If `p.pos` is live and `oddConeLeafCheckP p cert = true`, then Black forces a win
    on EVERY position `r` in the entire infinite SW cone `Cone p.pos r`. -/
theorem oddConeLeafCheckP_sound {p : OddRep} {cert : OddConeCert}
    (hLive : Live p.pos)
    (hOk : oddConeLeafCheckP p cert = true) :
    ∀ r, Cone p.pos r → BWin true r := by
  intro r path
  obtain ⟨xs, hChain, hAllowed, rfl⟩ := sorted_cone path
  let air := oddAirRank p.pos
  let a := xs.filter (fun z => rankEqB z air)
  let stones := xs.filter (fun z => !rankEqB z air)
  have hPerm : (a ++ stones).Perm xs := List.filter_append_perm _ _
  have hDup : a = List.replicate a.length air := List.eq_replicate_iff.mpr
    ⟨rfl, fun z hz => rankEqB_iff.mp (List.mem_filter.mp hz).2⟩
  have hActual := series_profiles (xs := a ++ stones) (ys := xs) p.pos
    (fun c => hPerm.map (fun (z : Rank) => z c))
  have hCover (z) (hz : z ∈ stones) : z ∈ xs := (List.mem_filter.mp hz).1
  have hBound (z) (hz : z ∈ stones) : Below z air := by
    obtain ⟨u, b⟩ := hAllowed z (hCover z hz)
    intro c
    rcases supported_of_band (b.band c) with h | h <;> unfold air oddAirRank <;> omega
  have hDecomp : series p.pos xs = airExtendPos (series p.pos stones) a.length :=
    calc series p.pos xs
      _ = series p.pos (a ++ stones) := hActual.symm
      _ = series p.pos (List.replicate a.length air ++ stones) :=
            congrArg (fun ys => series p.pos (ys ++ stones)) hDup
      _ = airExtendPos (series p.pos stones) a.length := air_front p.pos p.pos_stacks stones hBound a.length
  have hRoomOfAir (ha : 0 < a.length) : ∀ c, (p.cols c).len + 4 ≤ p.h := by
    obtain ⟨z, hz⟩ := List.length_pos_iff_exists_mem.mp ha
    have hz' := List.mem_filter.mp hz
    have ez : z = air := rankEqB_iff.mp hz'.2
    obtain ⟨u, b⟩ := hAllowed air (ez ▸ hz'.1)
    intro c
    have wide := width b c
    have cap := (b.band c).2.2.1
    change (p.cols c).len + 1 + 1 + 4 ≤ u c at wide
    change u c ≤ p.h + 1 at cap
    omega
  cases cert with
  | frozen spec =>
    simp only [oddConeLeafCheckP, Bool.and_eq_true, List.isEmpty_iff] at hOk
    obtain ⟨⟨_, hEmpty⟩, hLeaf⟩ := hOk
    have hNil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
      have hm := mem_allowedRanksP.mpr (hAllowed z hz)
      rw [hEmpty] at hm; cases hm
    rw [hNil, series_nil]
    exact oddPairLeafCheck_sound p.pos_stacks hLive (by rwa [p.posToCols_eq])
  | pureAir spec =>
    simp only [oddConeLeafCheckP, Bool.and_eq_true, oddFitsP_iff, allCols_iff, Nat.ble_eq,
      List.isEmpty_iff] at hOk
    obtain ⟨⟨⟨⟨hOdd, _⟩, hRoom⟩, hNoStone⟩, hLeaf⟩ := hOk
    have hStonesNil : stones = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
      have hzm : z ∈ (allowedRanksP p).filter (fun z => !rankEqB z air) :=
        List.mem_filter.mpr ⟨mem_allowedRanksP.mpr (hAllowed z (hCover z hz)),
          (List.mem_filter.mp hz).2⟩
      rw [hNoStone] at hzm; cases hzm
    rw [hDecomp, hStonesNil, series_nil]
    have hRoomPos : ∀ c, (p.pos.col c).top - 1 + 4 ≤ p.pos.h := fun c => by
      change (p.cols c).len + 1 - 1 + 4 ≤ p.h
      have := hRoom c; omega
    exact oddAirMonotonicity_bwin p.pos_stacks hLive hOdd hRoomPos
      (by rwa [p.posToCols_eq]) a.length
  | stoneChains hasAir chains =>
    simp only [oddConeLeafCheckP, Bool.and_eq_true, oddFitsP_iff, List.all_eq_true] at hOk
    obtain ⟨⟨⟨hb, _⟩, hCovAll⟩, hChainsOk⟩ := hOk
    have hCompStones : Comparable stones := fun x hx y hy =>
      chain_comparable hChain x (hCover x hx) y (hCover y hy)
    have hSubStones : ∀ z ∈ stones, z ∈ (allowedRanksP p).filter (fun z => !rankEqB z air) :=
      fun z hz => List.mem_filter.mpr ⟨mem_allowedRanksP.mpr (hAllowed z (hCover z hz)),
        (List.mem_filter.mp hz).2⟩
    obtain ⟨marks, hMarksMem, hMarksCov⟩ := allChainsCoveredAux_sound hCovAll hCompStones hSubStones
    obtain ⟨⟨marks', specs⟩, hPairMem, hMarksEq⟩ := List.mem_map.mp hMarksMem
    dsimp only at hMarksEq
    subst hMarksEq
    have hOne := hChainsOk (marks', specs) hPairMem
    have hc : chartValid p marks' := (chartValidP_iff p marks').mp hOne.1
    let g := makeOddFrame p marks' hb hc
    obtain ⟨v, hPermSt⟩ := chart_multiplicities (f := oddLevels g) (k := marks'.length) (xs := stones) (by
      intro z hz
      obtain ⟨i, eq⟩ := List.mem_iff_get.mp (hMarksCov z hz)
      refine ⟨i, ?_⟩
      rw [← eq]
      funext c
      simp [oddLevels, Encoding.levelAt, i.isLt, g, makeOddFrame])
    let n := Encoding.pad v
    let q := series p.pos (expand (oddLevels g) n marks'.length)
    have hSeriesEq : series p.pos stones = q :=
      series_profiles (xs := stones) (ys := expand (oddLevels g) n marks'.length) p.pos
        (fun c => hPermSt.map (fun (z : Rank) => z c))
    have hConeQ : Cone p.pos q := by
      rw [← hSeriesEq]
      exact cone_series.mpr ⟨stones, fun z hz => hAllowed z (hCover z hz), rfl⟩
    have hStacksQ : ∀ c, Stack (q.col c) := coneStacks hConeQ p.pos_stacks
    have hBridge : posToCols q = g.cols n :=
      frame_series_odd p g n rfl (fun j c => (hc.1 j c).1) (fun _ _ => rfl) (fun _ _ => rfl) hStacksQ
    have hHeightQ : q.h = Encoding.ceiling p.h marks'.length n 0 := by
      change p.h + 2 * (expand (oddLevels g) n marks'.length).length = p.h + 2 * sumPrefix n marks'.length + 2 * 0
      rw [expand_length]; omega
    let v' : Fin marks'.length → Nat := fun i => min (v i) (oddTightK g i.val)
    have hv'Le : ∀ i : Fin marks'.length, v' i ≤ oddTightKP p marks' (0 + i.val) := by
      intro i
      rw [Nat.zero_add, oddTightKP_eq p marks' hb hc i.val]
      exact Nat.min_le_right _ _
    have hBoxHit := tightVectors_ok hOne.2 v' hv'Le
    obtain ⟨spec, _, hSpecClip⟩ := List.any_eq_true.mp hBoxHit
    rw [chartColsP_eq p marks' hb hc, pad_clip_eq (oddTightK g) v] at hSpecClip
    have hSpecFull : oddPairLeafCheck (Encoding.ceiling p.h marks'.length n 0) (g.cols n) spec = true :=
      oddPairLeafCheck_clip g spec n hSpecClip
    have hSpecQ : oddPairLeafCheck q.h (posToCols q) spec = true := by
      rw [hHeightQ, hBridge]; exact hSpecFull
    have hStacksR : ∀ c, Stack ((series p.pos xs).col c) := coneStacks path p.pos_stacks
    have hLiveR : Live (series p.pos xs) := live_cone path hLive
    by_cases ha0 : a.length = 0
    · have hEqR : series p.pos xs = q := by
        rw [hDecomp, hSeriesEq, ha0]; rfl
      rw [hEqR] at hStacksR hLiveR ⊢
      exact oddPairLeafCheck_sound hStacksR hLiveR hSpecQ
    · have hRoomBase : ∀ c, (p.cols c).len + 4 ≤ p.h := hRoomOfAir (by omega)
      have hRoomQ : ∀ c, (posToCols q c).length + 4 ≤ q.h := by
        intro c
        rw [hBridge, g.cols_len, Encoding.rowOf_anchor, hHeightQ]
        have hs := sumPrefix_mono n (Encoding.cutN_le (Encoding.levelAt g.chain c) (g.base.ht c) marks'.length)
        have hrb := hRoomBase c
        change p.board.ht c + 2 * sumPrefix n _ + 4 ≤ p.h + 2 * sumPrefix n marks'.length + 2 * 0
        change (p.cols c).len + 2 * sumPrefix n _ + 4 ≤ p.h + 2 * sumPrefix n marks'.length + 2 * 0
        omega
      have hOddQ : q.h % 2 = 1 := by
        rw [hHeightQ]; unfold Encoding.ceiling; have := hb.1; omega
      have hSpecR : oddPairLeafCheck (series p.pos xs).h (posToCols (series p.pos xs)) spec = true := by
        rw [hDecomp, hSeriesEq]
        exact oddPairLeafCheck_airExtend hOddQ hRoomQ hSpecQ a.length
      exact oddPairLeafCheck_sound hStacksR hLiveR hSpecR

/-- Exact Soundness Theorem for `oddConeLeafCheck` on any physical `SW.Pos`. -/
theorem oddConeLeafCheck_sound {p : Pos} {cert : OddConeCert}
    (hStacks : ∀ c, Stack (p.col c))
    (hLive : Live p)
    (hOk : oddConeLeafCheck p cert = true) :
    ∀ r, Cone p r → BWin true r := by
  have hEq := posToOddRep_pos p hStacks
  rw [← hEq] at hLive ⊢
  exact oddConeLeafCheckP_sound hLive hOk

private theorem cutAxis_stack_of_ne {s : Axis} {a : Nat} (hs : Stack s)
    (h2 : 2 ≤ a) (hne : a ≠ s.top) : Stack (cutAxis s a) := by
  have hpos := hs.positive
  refine ⟨by change 0 < up a s.top; unfold up; split <;> omega, ?_, ?_, ?_⟩
  · change s.read (down a 0) = .floor
    rw [down, ite_eq_left (Nat.zero_le a)]
    exact hs.floor
  · intro r hrPos hrTop
    change r < up a s.top at hrTop
    change ∃ x, s.read (down a r) = .stone x
    unfold up at hrTop
    by_cases ha : r ≤ a
    · rw [down, ite_eq_left ha]
      by_cases hat : s.top ≤ a
      · rw [ite_eq_left hat] at hrTop; exact hs.material r hrPos hrTop
      · exact hs.material r hrPos (by omega)
    · rw [down, ite_eq_right ha]
      by_cases hat : s.top ≤ a
      · rw [ite_eq_left hat] at hrTop; omega
      · rw [ite_eq_right hat] at hrTop
        exact hs.material (r - 2) (by omega) (by omega)
  · intro r hrTop
    change up a s.top ≤ r at hrTop
    change s.read (down a r) = .air
    unfold up at hrTop
    by_cases hat : s.top ≤ a
    · rw [ite_eq_left hat] at hrTop
      by_cases ha : r ≤ a
      · rw [down, ite_eq_left ha]; exact hs.air r hrTop
      · rw [down, ite_eq_right ha]; exact hs.air (r - 2) (by omega)
    · rw [ite_eq_right hat] at hrTop
      rw [down, ite_eq_right (by omega)]
      exact hs.air (r - 2) (by omega)

private theorem evalAxis_stack_of_valid {s : Axis} (hs : Stack s) {xs : List Nat}
    (hxs : ∀ a ∈ xs, 2 ≤ a ∧ (a ≤ s.top - 1 ∨ a = s.top + 1)) :
    Stack (evalAxis s xs) := by
  suffices aux : ∀ n (xs : List Nat) (s : Axis), xs.length = n → Stack s →
      (∀ a ∈ xs, 2 ≤ a ∧ (a ≤ s.top - 1 ∨ a = s.top + 1)) → Stack (evalAxis s xs) from
    aux xs.length xs s rfl hs hxs
  intro n
  induction n with
  | zero =>
    intro xs s hlen hs _
    cases xs with
    | nil =>
      have hEq : evalAxis s [] = s := by
        apply Axis.ext
        · rfl
        · funext r; rfl
      rw [hEq]; exact hs
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs s hlen hs hxs
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      have ha := hxs a (by simp)
      have hpos := hs.positive
      have hne : a ≠ s.top := by omega
      have hStep : Stack (cutAxis s a) := cutAxis_stack_of_ne hs ha.1 hne
      have hEq : evalAxis s (a :: rest) = evalAxis (cutAxis s a) (rest.map (up a)) := by
        have hPosEq := series_cons ⟨0, fun _ => s⟩ (fun _ => a) (rest.map fun x _ => x)
        have hCol := congrArg (fun q => q.col 0) hPosEq
        simpa [series, stretch, profile, imageRank, List.map_map, Function.comp_def] using hCol
      rw [hEq]
      apply ih (rest.map (up a)) (cutAxis s a) (by simp only [List.length_map]; simp at hlen; exact hlen) hStep
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have hbv := hxs b (by simp [hb])
      have hTop : (cutAxis s a).top = up a s.top := rfl
      rw [hTop]
      unfold up
      rcases ha.2 with haLe | haAir <;> rcases hbv.2 with hbLe | hbAir
      · have h1 : ¬ s.top ≤ a := by omega
        rw [ite_eq_right h1]
        split <;> omega
      · have h1 : ¬ s.top ≤ a := by omega
        have h2 : ¬ b ≤ a := by omega
        rw [ite_eq_right h1, ite_eq_right h2]; omega
      · have h1 : s.top ≤ a := by omega
        have h2 : b ≤ a := by omega
        rw [ite_eq_left h1, ite_eq_left h2]; omega
      · have h1 : s.top ≤ a := by omega
        have h2 : b ≤ a := by omega
        rw [ite_eq_left h1, ite_eq_left h2]; omega

/-- Reusable chart-box soundness theorem for arbitrary `series p.pos xs` (used by G-mode `.gChain`):
    certifies `BWin true (series p.pos xs)` from a single sorted valid stone chart `(marks, specs)`
    checked by `oddBoxCheck p marks specs = true`, lifting any `oddAirRank p.pos` entries via
    `OddAirMonotonicity`. -/
theorem oddBoxCheck_series_sound {p : OddRep} {marks : List Rank} {specs : List OddCertSpec}
    (hb : p.h % 2 = 1 ∧ ∀ c, (p.cols c).len ≤ p.h)
    (hValid : chartValidP p marks = true)
    (hBox : oddBoxCheck p marks specs = true)
    (xs : List Rank)
    (hIn : ∀ z ∈ xs, z = oddAirRank p.pos ∨ z ∈ marks)
    (hAirRoom : oddAirRank p.pos ∈ xs → ∀ c, (p.cols c).len + 4 ≤ p.h)
    (hLiveR : Live (series p.pos xs)) :
    BWin true (series p.pos xs) := by
  have hc : chartValid p marks := (chartValidP_iff p marks).mp hValid
  let air := oddAirRank p.pos
  let a := xs.filter (fun z => rankEqB z air)
  let stones := xs.filter (fun z => !rankEqB z air)
  have hPerm : (a ++ stones).Perm xs := List.filter_append_perm _ _
  have hDup : a = List.replicate a.length air := List.eq_replicate_iff.mpr
    ⟨rfl, fun z hz => rankEqB_iff.mp (List.mem_filter.mp hz).2⟩
  have hActual := series_profiles (xs := a ++ stones) (ys := xs) p.pos
    (fun c => hPerm.map (fun (z : Rank) => z c))
  have hStonesInMarks (z : Rank) (hz : z ∈ stones) : z ∈ marks := by
    have hmf := List.mem_filter.mp hz
    rcases hIn z hmf.1 with rfl | hm
    · have ht : rankEqB air air = true := rankEqB_iff.mpr rfl
      have hnt := hmf.2
      rw [ht] at hnt; cases hnt
    · exact hm
  have hBound (z : Rank) (hz : z ∈ stones) : Below z air := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hStonesInMarks z hz)
    intro c
    have hci : marks[i] c ≤ (p.cols c).len ∨ marks[i] c = (p.cols c).len + 2 := (hc.1 ⟨i, hi⟩ c).2
    unfold air oddAirRank
    simp only [OddRep.pos_col, packedAxis_top]
    omega
  have hDecomp : series p.pos xs = airExtendPos (series p.pos stones) a.length :=
    calc series p.pos xs
      _ = series p.pos (a ++ stones) := hActual.symm
      _ = series p.pos (List.replicate a.length air ++ stones) :=
            congrArg (fun ys => series p.pos (ys ++ stones)) hDup
      _ = airExtendPos (series p.pos stones) a.length := air_front p.pos p.pos_stacks stones hBound a.length
  let g := makeOddFrame p marks hb hc
  obtain ⟨v, hPermSt⟩ := chart_multiplicities (f := oddLevels g) (k := marks.length) (xs := stones) (by
    intro z hz
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp (hStonesInMarks z hz)
    refine ⟨i, ?_⟩
    rw [← eq]
    funext c
    simp [oddLevels, Encoding.levelAt, i.isLt, g, makeOddFrame])
  let n := Encoding.pad v
  let q := series p.pos (expand (oddLevels g) n marks.length)
  have hSeriesEq : series p.pos stones = q :=
    series_profiles (xs := stones) (ys := expand (oddLevels g) n marks.length) p.pos
      (fun c => hPermSt.map (fun (z : Rank) => z c))
  have hStacksQ : ∀ c, Stack (q.col c) := by
    rw [← hSeriesEq]
    intro c
    apply evalAxis_stack_of_valid (p.pos_stacks c)
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hStonesInMarks z hz)
    have hci := hc.1 i c
    change 2 ≤ marks[i] c ∧ (marks[i] c ≤ (p.cols c).len + 1 - 1 ∨ marks[i] c = (p.cols c).len + 1 + 1)
    omega
  have hBridge : posToCols q = g.cols n :=
    frame_series_odd p g n rfl (fun j c => (hc.1 j c).1) (fun _ _ => rfl) (fun _ _ => rfl) hStacksQ
  have hHeightQ : q.h = Encoding.ceiling p.h marks.length n 0 := by
    change p.h + 2 * (expand (oddLevels g) n marks.length).length = p.h + 2 * sumPrefix n marks.length + 2 * 0
    rw [expand_length]; omega
  let v' : Fin marks.length → Nat := fun i => min (v i) (oddTightK g i.val)
  have hv'Le : ∀ i : Fin marks.length, v' i ≤ oddTightKP p marks (0 + i.val) := by
    intro i
    rw [Nat.zero_add, oddTightKP_eq p marks hb hc i.val]
    exact Nat.min_le_right _ _
  have hBoxHit := tightVectors_ok hBox v' hv'Le
  obtain ⟨spec, _, hSpecClip⟩ := List.any_eq_true.mp hBoxHit
  rw [chartColsP_eq p marks hb hc, pad_clip_eq (oddTightK g) v] at hSpecClip
  have hSpecFull : oddPairLeafCheck (Encoding.ceiling p.h marks.length n 0) (g.cols n) spec = true :=
    oddPairLeafCheck_clip g spec n hSpecClip
  have hSpecQ : oddPairLeafCheck q.h (posToCols q) spec = true := by
    rw [hHeightQ, hBridge]; exact hSpecFull
  have hStacksR : ∀ c, Stack ((series p.pos xs).col c) := by
    rw [hDecomp, hSeriesEq]; exact airExtendPos_stacks q hStacksQ a.length
  by_cases ha0 : a.length = 0
  · have hEqR : series p.pos xs = q := by rw [hDecomp, hSeriesEq, ha0]; rfl
    rw [hEqR] at hStacksR hLiveR ⊢
    exact oddPairLeafCheck_sound hStacksR hLiveR hSpecQ
  · have hAirMem : air ∈ xs := by
      obtain ⟨z, hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < a.length)
      have hz' := List.mem_filter.mp hz
      exact (rankEqB_iff.mp hz'.2) ▸ hz'.1
    have hRoomBase : ∀ c, (p.cols c).len + 4 ≤ p.h := hAirRoom hAirMem
    have hRoomQ : ∀ c, (posToCols q c).length + 4 ≤ q.h := by
      intro c
      rw [hBridge, g.cols_len, Encoding.rowOf_anchor, hHeightQ]
      have hs := sumPrefix_mono n (Encoding.cutN_le (Encoding.levelAt g.chain c) (g.base.ht c) marks.length)
      have hrb := hRoomBase c
      change (p.cols c).len + 2 * sumPrefix n _ + 4 ≤ p.h + 2 * sumPrefix n marks.length + 2 * 0
      omega
    have hOddQ : q.h % 2 = 1 := by
      rw [hHeightQ]; unfold Encoding.ceiling; have := hb.1; omega
    have hSpecR : oddPairLeafCheck (series p.pos xs).h (posToCols (series p.pos xs)) spec = true := by
      rw [hDecomp, hSeriesEq]
      exact oddPairLeafCheck_airExtend hOddQ hRoomQ hSpecQ a.length
    exact oddPairLeafCheck_sound hStacksR hLiveR hSpecR

end

end C4W6OddWin

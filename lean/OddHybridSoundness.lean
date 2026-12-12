/-
  OddHybridSoundness.lean
  Hybrid G+C Soundness Verifier for All-Odd-Heights 6-Column Connect Four
  First-Player (Black) Forced Win (`BWin`).

  Combines frozen Layer 0 `GlobalStretch.lean` (`GBoard`, `IsClearG`, `stretchBoardG`, `GCone`)
  with `OddGame`, `OddPairLeaf`, `OddAirMonotonicity`, `OddClipping`, and `OddConeSoundness`:
  1. `OddHybridCone : Bool → Pos → Pos → Prop` (`true` = SW C-cone `Cone`, `false` = Global G-cone `GCone`),
     with `OddHybridCone.toCone` via `gCone_to_swCone`.
  2. Fast G-mode leaf verifier `oddGLeafCheck` with 4 cone classes:
       - `.gSingleton spec`: zero clear G-cuts on `b` (`GCone b d → d = b`)
       - `.gPureAir spec`: all clear G-cuts lie strictly above all stones + 4 headroom (`OddAirMonotonicity`)
       - `.gChain hasAir specPool`: collapses contiguous stone clear-cut runs into one sorted chart,
         certified across the tight-clipped box `[0..oddTightKP]` + `OddAirMonotonicity`
       - `.cCone cert`: full SW C-cone leaf (`oddConeLeafCheckP`) via `OddHybridCone.toCone`
  3. Hybrid witness graph `OddHybridFile` (balanced `RowTree OddHybridNode n`, `checkBlock`,
     `BlocksOK`, `checkOfBlocks`) supporting:
       - `blackFour`, `oddLeaf`, `castCToG`, `extCert` (both G and C external certs!),
         `blackStep`, `whiteStep`
  4. Main soundness theorems `OddHybridFile.soundNode`, `OddHybridFile.soundC`, `OddHybridFile.soundG`
     proved by strong induction on `hybridMeasure r isC = 2 * holes r + (if isC then 1 else 0)`.
  5. Kernel-verified `decide +kernel` pilot exercising G→G, G→C, C→G (`castCToG`),
     `.gSingleton`, `.gPureAir`, `.gChain`, and `extCert`.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddConeSoundness

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW

-- ============================================================================
-- 1. `GBoard` ↔ `SW.Pos` ↔ `OddRep` Bridge
-- ============================================================================

/-- Convert a `GBoard` (`true = Black`, `false = White`) to an `SW.Pos`. -/
def gBoardToPos (b : GBoard) : Pos :=
  colsToPos b.h b.cols

/-- Convert an `SW.Pos` with bounded columns to a `GBoard`. -/
def posToGBoard (p : Pos) (cap : ∀ c, (p.col c).top ≤ p.h + 1) : GBoard where
  h := p.h
  cols := posToCols p
  hLe c := by
    rw [posToCols_length]
    have := cap c
    omega

theorem gBoardToPos_stacks (b : GBoard) : ∀ c, Stack ((gBoardToPos b).col c) :=
  colsToPos_stacks b.h b.cols

theorem gBoardToPos_cap (b : GBoard) :
    ∀ c, ((gBoardToPos b).col c).top ≤ (gBoardToPos b).h + 1 := by
  intro c
  change (b.cols c).length + 1 ≤ b.h + 1
  exact Nat.succ_le_succ (b.hLe c)

theorem posToGBoard_gBoardToPos (b : GBoard) :
    posToGBoard (gBoardToPos b) (gBoardToPos_cap b) = b :=
  GBoard.ext_cols rfl fun c => congrFun (posToCols_colsToPos b.h b.cols) c

theorem gBoardToPos_posToGBoard (p : Pos) (cap : ∀ c, (p.col c).top ≤ p.h + 1)
    (stacks : ∀ c, Stack (p.col c)) : gBoardToPos (posToGBoard p cap) = p :=
  colsToPos_posToCols p stacks

theorem gBoardToPos_inj {a b : GBoard} (h : gBoardToPos a = gBoardToPos b) : a = b := by
  rw [← posToGBoard_gBoardToPos a, ← posToGBoard_gBoardToPos b]
  congr

/-- Column height bound for converting `OddRep` into `GBoard`. -/
abbrev OddRep.GFits (p : OddRep) : Prop := ∀ c, (p.cols c).len ≤ p.h

instance (p : OddRep) : Decidable p.GFits :=
  decidable_of_iff (allCols (fun c => Nat.ble (p.cols c).len p.h) = true) (by
    simp only [allCols_iff, Nat.ble_eq, OddRep.GFits])

theorem OddRep.gCap (p : OddRep) (h : p.GFits) (c : Col) : (p.pos.col c).top ≤ p.pos.h + 1 :=
  Nat.succ_le_succ (h c)

def OddRep.gBoard (p : OddRep) (h : p.GFits) : GBoard where
  h := p.h
  cols := p.colsList
  hLe c := by
    change (List.ofFn fun i : Fin (p.cols c).len => (p.cols c).black.testBit i.val).length ≤ p.h
    rw [List.length_ofFn]
    exact h c

theorem OddRep.gBoard_eq_posToGBoard (p : OddRep) (h : p.GFits) :
    p.gBoard h = posToGBoard p.pos (p.gCap h) :=
  GBoard.ext_cols rfl fun c => (congrFun p.posToCols_eq c).symm

theorem OddRep.gBoard_pos (p : OddRep) (h : p.GFits) : gBoardToPos (p.gBoard h) = p.pos := by
  rw [p.gBoard_eq_posToGBoard h]
  exact gBoardToPos_posToGBoard p.pos (p.gCap h) p.pos_stacks

def listToPacked (xs : List Bool) : PackedCol :=
  ⟨xs.length, maskRows (fun y => xs[y]?.getD false) xs.length⟩

def gBoardToOddRep (b : GBoard) : OddRep :=
  ⟨b.h, fun c => listToPacked (b.cols c)⟩

theorem gBoardToOddRep_colsList (b : GBoard) : (gBoardToOddRep b).colsList = b.cols := by
  funext c
  apply List.ext_getElem
  · simp [OddRep.colsList, gBoardToOddRep, listToPacked]
  · intro i h1 h2
    simp only [OddRep.colsList, gBoardToOddRep, listToPacked, List.getElem_ofFn, maskRows_bit]
    have hi : i < (b.cols c).length := h2
    simp [hi]

theorem gBoardToOddRep_pos (b : GBoard) : (gBoardToOddRep b).pos = gBoardToPos b := by
  rw [(gBoardToOddRep b).pos_eq_colsToPos, gBoardToOddRep_colsList]
  rfl

theorem gFree_iff (b : GBoard) (c : Col) : Free (gBoardToPos b) c ↔ (b.cols c).length < b.h := by
  simp [Free, gBoardToPos, colsToPos, colsToAxis, Nat.lt_iff_add_one_le]

private theorem put_colsToAxis (xs : List Bool) (who : Bool) :
    putAxis (colsToAxis xs) (!who) = colsToAxis (xs ++ [who]) := by
  refine Axis.ext (by simp [putAxis, colsToAxis]) (funext fun r => ?_)
  cases r with
  | zero => simp [putAxis, colsToAxis]
  | succ y =>
    by_cases before : y < xs.length
    · have ne : y ≠ xs.length := by omega
      simp [putAxis, colsToAxis, before, ne, Nat.lt_succ_of_lt before, List.getElem_append_left]
    · by_cases eq : y = xs.length
      · subst y
        simp [putAxis, colsToAxis, List.getElem_append_right]
      · have after : ¬ y < xs.length + 1 := by omega
        simp [putAxis, colsToAxis, before, eq, after]

theorem gBoardToPos_play (b : GBoard) (c : Col) (who : Bool) (h) :
    gBoardToPos (playColG b c who h) = play (gBoardToPos b) c (!who) := by
  refine Pos.ext rfl (funext fun i => ?_)
  by_cases e : i = c
  · subst e
    simp only [gBoardToPos, colsToPos, playColG, play, ↓reduceIte]
    exact (put_colsToAxis (b.cols i) who).symm
  · simp [gBoardToPos, colsToPos, playColG, play, e]

theorem gBoardToPos_pure_air_stretch (b : GBoard) (r : Nat) (clear : IsClearG b r)
    (above : ∀ c, (b.cols c).length ≤ r) :
    gBoardToPos (stretchBoardG b r clear) = airExtendPos (gBoardToPos b) 1 := by
  refine Pos.ext rfl (funext fun c => ?_)
  change colsToAxis (stretchColG r (b.cols c)) = colsToAxis (b.cols c)
  simp [stretchColG, Nat.not_lt.mpr (above c)]

-- ============================================================================
-- 2. Global Stretch Properties, `gCone_to_swCone`, and `global_move_transfer`
-- ============================================================================

private def toCell : Option Bool → Cell
  | some x => .stone (!x)
  | none => .air

private theorem toCell_inj {x y} (eq : toCell x = toCell y) : x = y := by
  cases x with
  | none => cases y <;> simp_all [toCell]
  | some x => cases y <;> simp_all [toCell]

private theorem gRead (b : GBoard) (c : Col) (y : Nat) :
    ((gBoardToPos b).col c).read (y + 1) = toCell (cellAt (b.cols c) y) := by
  by_cases h : y < (b.cols c).length
  · simp [gBoardToPos, colsToPos, colsToAxis, cellAt, h, toCell]
  · simp [gBoardToPos, colsToPos, colsToAxis, cellAt, h, toCell]

private theorem len_stretch {b : GBoard} {r : Nat} (clear : IsClearG b r) (c : Col) :
    ((stretchBoardG b r clear).cols c).length = up r (b.cols c).length := by
  change (stretchColG r _).length = _
  rcases clearG_col_dichotomy clear c with h | h
  · rw [stretchColG_length_short (by omega), up, ite_eq_left (by omega)]
  · have := clearG_bounds clear
    rw [stretchColG_length_tall (by omega) (by omega), up, ite_eq_right (by omega)]

theorem gBoardToPos_stretch {b : GBoard} {r : Nat} (clear : IsClearG b r) :
    gBoardToPos (stretchBoardG b r clear) = stretch (gBoardToPos b) (fun _ => r) := by
  have rb := clearG_bounds clear
  refine Pos.ext rfl (funext fun c => Axis.ext ?_ (funext fun y => ?_))
  · change ((stretchBoardG b r clear).cols c).length + 1 = up r ((b.cols c).length + 1)
    rw [len_stretch clear]
    rcases clearG_col_dichotomy clear c with h | h <;> unfold up <;> (repeat' split) <;> omega
  · change _ = ((gBoardToPos b).col c).read (down r y)
    cases y with
    | zero => rfl
    | succ y =>
      by_cases h : y + 1 ≤ r
      · rw [down, ite_eq_left h, gRead, gRead]
        exact congrArg toCell (stretchColG_low_eq clear c (by omega))
      · rw [down, ite_eq_right h, show y + 1 - 2 = (y - 2) + 1 by omega, gRead, gRead]
        exact congrArg toCell (stretchColG_high_eq clear c (by omega))

private theorem last_mark {P : Nat → Prop} {a b : Nat} (pa : P a) (le : a ≤ b) :
    ∃ l, a ≤ l ∧ l ≤ b ∧ P l ∧ ∀ y, l < y → y ≤ b → ¬ P y := by
  induction b with
  | zero => exact ⟨a, by omega, le, pa, by intros; omega⟩
  | succ b ih =>
    by_cases h : P (b + 1)
    · exact ⟨_, le, Nat.le_refl _, h, by intros; omega⟩
    · have ne : a ≠ b + 1 := fun e => h (e ▸ pa)
      obtain ⟨l, al, lb, pl, last⟩ := ih (by omega)
      exact ⟨l, al, by omega, pl, fun y ly yb => by
        by_cases e : y = b + 1
        · simpa only [e] using h
        · exact last y ly (by omega)⟩

private theorem first_mark {P : Nat → Prop} {a b : Nat} (pb : P b) (le : a ≤ b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ P u ∧ ∀ y, a ≤ y → y < u → ¬ P y := by
  obtain ⟨l, _, hl, pl, last⟩ := last_mark (P := fun j => P (b - j)) (a := 0)
    (by simpa using pb) (Nat.zero_le (b - a))
  refine ⟨b - l, by omega, by omega, pl, fun y ay yu => ?_⟩
  simpa only [show b - (b - y) = y by omega] using last (b - y) (by omega) (by omega)

private theorem gEnvelope {b : GBoard} {r : Nat} (clear : IsClearG b r) (c : Col) :
    ∃ l u, Band b.h ((gBoardToPos b).col c) l u ∧ l + 1 ≤ r ∧ r + 4 ≤ u := by
  let s := (gBoardToPos b).col c
  have rb := clearG_bounds clear
  change ∃ l u, Band b.h s l u ∧ l + 1 ≤ r ∧ r + 4 ≤ u
  have top : s.top = (b.cols c).length + 1 := rfl
  have st : Stack s := colsToAxis_stack _
  rcases clearG_col_dichotomy clear c with short | tall
  · exact ⟨s.top + 1, b.h + 1, air_band st (by omega), by omega, by omega⟩
  have period (y : Nat) (lo : r ≤ y) (hi : y ≤ r + 3) : s.read y = s.read (y - 2) := by
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
    have e := clearG_tall_period2 clear c tall (i := z + 2) (by omega) (by omega)
    change ((gBoardToPos b).col c).read ((z + 2) + 1) = ((gBoardToPos b).col c).read (z + 1)
    rw [gRead, gRead]
    exact congrArg toCell e.symm
  have noMark (y : Nat) (lo : r ≤ y) (hi : y ≤ r + 3) : ¬ Mark b.h s.read y := by
    rintro (h | h | ⟨_, _, ne⟩)
    · omega
    · omega
    · exact ne (period y lo hi)
  have two : Mark b.h s.read 2 := by
    obtain ⟨x, e⟩ := st.material 2 (by omega) (by omega)
    exact .inr (.inr ⟨by omega, by omega, by simp [e, st.floor]⟩)
  obtain ⟨l, l2, lr, ml, last⟩ := last_mark two (show 2 ≤ r - 1 by omega)
  obtain ⟨u, ru, uh, mu, first⟩ := first_mark (P := Mark b.h s.read)
    (Or.inl rfl : Mark b.h s.read (b.h + 1)) (show r + 4 ≤ b.h + 1 by omega)
  have interior (y : Nat) (ly : l < y) (yu : y < u) : ¬ Mark b.h s.read y := by
    if h : y < r then exact last y ly (by omega)
    else if h' : y ≤ r + 3 then exact noMark y (by omega) h'
    else exact first y (by omega) yu
  refine ⟨l, u, ⟨⟨ml, mu, by omega, interior⟩, l2, uh, .inl ⟨by omega, ?_⟩⟩, by omega, ru⟩
  intro same
  have flat (y : Nat) (ly : l ≤ y) (yr : y ≤ r) : s.read y = s.read (y - 1) := by
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases e : l = y + 1
      · exact e ▸ same
      have e' : s.read (y + 1) = s.read (y + 1 - 2) := by
        apply Classical.byContradiction
        exact fun ne => interior (y + 1) (by omega) (by omega) (.inr (.inr ⟨by omega, by omega, ne⟩))
      exact e'.trans (ih (by omega) (by omega)).symm
  obtain ⟨z, rz⟩ : ∃ z, r = z + 2 := ⟨r - 2, by omega⟩
  have same' := flat r (by omega) (by omega)
  change ((gBoardToPos b).col c).read r = ((gBoardToPos b).col c).read (r - 1) at same'
  rw [rz, show z + 2 - 1 = z + 1 by omega, gRead, gRead] at same'
  exact clearG_tall_alt clear c tall (i := z + 1) (by omega) (by omega) (toCell_inj same').symm

private theorem gTopMark (b : GBoard) (c : Col) :
    Mark b.h ((gBoardToPos b).col c).read ((gBoardToPos b).col c).top := by
  have cap := gBoardToPos_cap b c
  change _ ≤ b.h + 1 at cap
  by_cases free : ((gBoardToPos b).col c).top ≤ b.h
  · exact landing_mark (colsToAxis_stack _) free
  · exact .inl (by omega)

theorem gStretch_oneStep {b : GBoard} {r : Nat} (clear : IsClearG b r) :
    OneStep (gBoardToPos b) (gBoardToPos (stretchBoardG b r clear)) := by
  classical
  let l := fun c => (gEnvelope clear c).choose
  let u := fun c => (gEnvelope clear c).choose_spec.choose
  have env := fun c => (gEnvelope clear c).choose_spec.choose_spec
  have bands : ∀ c, Band (gBoardToPos b).h ((gBoardToPos b).col c) (l c) (u c) := fun c => (env c).1
  refine ⟨l, ⟨u, clear_bounds bands (fun c => (env c).2.1) (fun c => (env c).2.2)⟩, ?_⟩
  rw [gBoardToPos_stretch]
  exact (common_cut_eq bands (gTopMark b) (fun c => by have := (env c).2; dsimp [l]; omega)
    (fun c => by have := (env c).2; dsimp [u]; omega)).symm

theorem gCone_to_swCone {b b' : GBoard} (path : GCone b b') :
    Cone (gBoardToPos b) (gBoardToPos b') := by
  induction path with
  | refl => exact .base _
  | step _ clear ih => exact cone_trans ih (one_in_cone (gStretch_oneStep clear))

theorem gCone_trans {a b d : GBoard} (ab : GCone a b) (bd : GCone b d) : GCone a d := by
  induction bd with
  | refl => exact ab
  | step _ clear ih => exact .step ih clear

def mirrorGBoard (b : GBoard) : GBoard :=
  ⟨b.h, fun c => b.cols (mirrorCol c), fun c => b.hLe (mirrorCol c)⟩

@[simp] theorem mirrorGBoard_pos (b : GBoard) :
    gBoardToPos (mirrorGBoard b) = mirrorPos (gBoardToPos b) := rfl

@[simp] theorem mirrorGBoard_invol (b : GBoard) : mirrorGBoard (mirrorGBoard b) = b := by
  apply gBoardToPos_inj
  simp [mirror_invol]

private theorem mirror_clear {b : GBoard} {r : Nat} (clear : IsClearG b r) :
    IsClearG (mirrorGBoard b) r := by
  refine ⟨clear.1, fun y mark => clear.2 y ?_⟩
  rcases mark with h | h | ⟨c, h⟩ | ⟨c, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨_, h⟩))
  · exact .inr (.inr (.inr ⟨_, h⟩))

theorem mirror_gCone {a b : GBoard} (path : GCone a b) :
    GCone (mirrorGBoard a) (mirrorGBoard b) := by
  induction path with
  | refl => exact .refl _
  | step _ clear ih => exact .step ih (mirror_clear clear)

private instance (b : GBoard) (y : Nat) : Decidable (IsLandmarkG b y) := by
  unfold IsLandmarkG IsDefect
  infer_instance

instance instDecidableClearG (b : GBoard) (r : Nat) : Decidable (IsClearG b r) :=
  decidable_of_iff (r ≤ b.h ∧ 3 ≤ r ∧ ∀ d : Fin 5, ¬ IsLandmarkG b (r + d.val - 2)) (by
    constructor
    · rintro ⟨le, lo, test⟩
      refine ⟨le, fun y m => ?_⟩
      by_cases sep : r + 2 < y ∨ y + 2 < r
      · exact sep
      · let d : Fin 5 := ⟨y + 2 - r, by omega⟩
        have e : r + d.val - 2 = y := by dsimp [d]; omega
        exact False.elim (test d (e ▸ m))
    · intro clear
      refine ⟨clear.1, (clearG_bounds clear).1, fun d m => ?_⟩
      have h := clear.2 _ m
      have := clearG_bounds clear
      have := d.isLt
      omega)

def isClearGBool (b : GBoard) (r : Nat) : Bool := decide (IsClearG b r)

private theorem gDefect_up {b : GBoard} {r : Nat} (clear : IsClearG b r) (c : Col) (l : Nat) :
    IsDefect ((stretchBoardG b r clear).cols c) (up r l) ↔ IsDefect (b.cols c) l := by
  unfold IsDefect
  rw [len_stretch clear, up_lt]
  change (_ ∧ _ ∧ cellAt (stretchColG r (b.cols c)) _ = cellAt (stretchColG r (b.cols c)) _) ↔ _
  by_cases h : l ≤ r
  · rw [up, ite_eq_left h, stretchColG_low_eq clear c (by omega), stretchColG_low_eq clear c (by omega)]
  · rw [up, ite_eq_right h, stretchColG_high_eq clear c (by omega), stretchColG_high_eq clear c (by omega)]
    have := clearG_bounds clear
    simp only [show l + 2 - 1 - 2 = l - 1 by omega, show l + 2 - 2 = l by omega,
      show 1 ≤ l + 2 by omega, show 1 ≤ l by omega]

theorem landmark_image {b : GBoard} {r : Nat} (clear : IsClearG b r) (y : Nat) :
    IsLandmarkG (stretchBoardG b r clear) y ↔ ∃ l, IsLandmarkG b l ∧ up r l = y := by
  have rb := clearG_bounds clear
  have eh : up r b.h = b.h + 2 := ite_eq_right (by omega)
  constructor
  · rintro (rfl | rfl | ⟨c, rfl⟩ | ⟨c, d⟩)
    · exact ⟨0, .inl rfl, rfl⟩
    · exact ⟨b.h, .inr (.inl rfl), eh⟩
    · exact ⟨_, .inr (.inr (.inl ⟨c, rfl⟩)), (len_stretch clear c).symm⟩
    · have back (l) (e : up r l = y) := (gDefect_up clear c l).mp (e ▸ d)
      by_cases low : y ≤ r
      · have e : up r y = y := ite_eq_left low
        exact ⟨y, .inr (.inr (.inr ⟨c, back _ e⟩)), e⟩
      by_cases high : r + 2 < y
      · have e : up r (y - 2) = y := by rw [up, ite_eq_right (by omega)]; omega
        exact ⟨_, .inr (.inr (.inr ⟨c, back _ e⟩)), e⟩
      rcases d with ⟨_, hy, eq⟩
      rw [len_stretch clear, up] at hy
      rcases clearG_col_dichotomy clear c with short | tall
      · rw [ite_eq_left (by omega)] at hy; omega
      · change cellAt (stretchColG r _) _ = cellAt (stretchColG r _) _ at eq
        rw [stretchColG_low_eq clear c (by omega), stretchColG_low_eq clear c (by omega)] at eq
        exact False.elim (clearG_tall_alt clear c tall (by omega) (by omega) eq)
  · rintro ⟨l, (rfl | rfl | ⟨c, rfl⟩ | ⟨c, d⟩), rfl⟩
    · exact .inl rfl
    · exact .inr (.inl eh)
    · exact .inr (.inr (.inl ⟨c, (len_stretch clear c).symm⟩))
    · exact .inr (.inr (.inr ⟨c, (gDefect_up clear c l).mpr d⟩))

private theorem clear_up {b : GBoard} {r : Nat} (clear : IsClearG b r) (s : Nat) :
    IsClearG (stretchBoardG b r clear) (up r s) ↔ IsClearG b s := by
  have rb := clearG_bounds clear
  have sep (l) (mark : IsLandmarkG b l) :
      (up r s + 2 < up r l ∨ up r l + 2 < up r s) ↔ (s + 2 < l ∨ l + 2 < s) := by
    have := clear.2 l mark
    unfold up
    (repeat' split) <;> omega
  have height : (stretchBoardG b r clear).h = up r b.h := (ite_eq_right (by omega)).symm
  constructor
  · intro h
    refine ⟨(up_le ..).mp (height ▸ h.1), fun l m => (sep l m).mp ?_⟩
    exact h.2 _ ((landmark_image clear _).mpr ⟨l, m, rfl⟩)
  · intro h
    refine ⟨height ▸ (up_le ..).mpr h.1, fun y m => ?_⟩
    obtain ⟨l, mark, rfl⟩ := (landmark_image clear y).mp m
    exact (sep l mark).mpr (h.2 l mark)

private theorem clear_center {b : GBoard} {s : Nat} (hs : IsClearG b s) :
    IsClearG (stretchBoardG b s hs) (s + 1) := by
  have := clearG_bounds hs
  refine ⟨show s + 1 ≤ b.h + 2 by omega, fun y m => ?_⟩
  obtain ⟨l, mark, rfl⟩ := (landmark_image hs y).mp m
  have := hs.2 l mark
  unfold up
  split <;> omega

private theorem stretch_adjacent {b : GBoard} {r : Nat} (a : IsClearG b r) (a' : IsClearG b (r + 1)) :
    stretchBoardG b r a = stretchBoardG b (r + 1) a' := by
  apply gBoardToPos_inj
  rw [gBoardToPos_stretch, gBoardToPos_stretch]
  classical
  let l := fun c => (gEnvelope a c).choose
  let u := fun c => (gEnvelope a c).choose_spec.choose
  have env := fun c => (gEnvelope a c).choose_spec.choose_spec
  have bands : ∀ c, Band (gBoardToPos b).h ((gBoardToPos b).col c) (l c) (u c) := fun c => (env c).1
  have same (q : Nat) (lo : r ≤ q) (hi : q ≤ r + 1) := common_cut_eq (q := q) bands (gTopMark b)
    (fun c => by have := (env c).2; dsimp [l]; omega)
    (fun c => by have := (env c).2; dsimp [u]; omega)
  exact (same r (by omega) (by omega)).trans (same (r + 1) (by omega) (by omega)).symm

private theorem stretch_diamond {b : GBoard} {r s : Nat} (hr : IsClearG b r) (hs : IsClearG b s) :
    stretchBoardG (stretchBoardG b r hr) (up r s) ((clear_up hr s).mpr hs) =
    stretchBoardG (stretchBoardG b s hs) (up s r) ((clear_up hs r).mpr hr) := by
  apply gBoardToPos_inj
  simp only [gBoardToPos_stretch]
  exact Pos.ext rfl (funext fun c => Axis.ext (push_diamond ..) (funext fun y =>
    congrArg ((gBoardToPos b).col c).read (pull_diamond r s y)))

private theorem free_gCone {b b' : GBoard} (path : GCone b b') (c : Col) :
    (b'.cols c).length < b'.h ↔ (b.cols c).length < b.h := by
  simpa only [← gFree_iff] using free_cone (gCone_to_swCone path) c

private theorem free_cut {b : GBoard} {r : Nat} (clear : IsClearG b r) {c : Col}
    (h : (b.cols c).length < b.h) :
    ((stretchBoardG b r clear).cols c).length < (stretchBoardG b r clear).h :=
  (free_gCone (.step (.refl _) clear) c).mpr h

/-- Variant zero is the direct move; variant one repairs the unique obstructed clear cut. -/
def variantsG (b : GBoard) (c : Col) (who : Bool) : List GBoard :=
  if h : (b.cols c).length < b.h then
    let s := (b.cols c).length + 3
    playColG b c who h :: (if hs : IsClearG b s then
      if IsClearG b (s + 1) then [] else [playColG (stretchBoardG b s hs) c who (free_cut hs h)]
      else [])
  else []

private theorem variantG_cases {b : GBoard} {c : Col} {who : Bool} {q : GBoard}
    (h : (b.cols c).length < b.h) :
    q ∈ variantsG b c who ↔ q = playColG b c who h ∨
      ∃ hs : IsClearG b ((b.cols c).length + 3), ¬ IsClearG b ((b.cols c).length + 3 + 1) ∧
        q = playColG (stretchBoardG b _ hs) c who (free_cut hs h) := by
  unfold variantsG
  rw [dite_eq_left h]
  dsimp only
  split <;> (try split) <;> simp_all

private theorem play_congr_board {a b : GBoard} {c who h} (e : a = b) :
    playColG a c who h = playColG b c who (e ▸ h) := by cases e; rfl

private theorem stretch_congr_cut {a : GBoard} {r s : Nat} (hr : IsClearG a r) (e : r = s) :
    stretchBoardG a r hr = stretchBoardG a s (e ▸ hr) := by cases e; rfl

private theorem direct_transfer {b : GBoard} {r : Nat} (hr : IsClearG b r) {c : Col} (who : Bool)
    (h : (b.cols c).length < b.h) :
    ∃ q ∈ variantsG b c who, GCone q (playColG (stretchBoardG b r hr) c who (free_cut hr h)) := by
  have direct := (variantG_cases (who := who) h).mpr (.inl rfl)
  by_cases tight : r = (b.cols c).length + 3
  · subst r
    by_cases next : IsClearG b ((b.cols c).length + 3 + 1)
    · refine ⟨_, direct, ?_⟩
      have e := stretch_adjacent hr next
      rw [play_congr_board e, play_stretch_commute next h who (by omega)]
      exact .step (.refl _) _
    · exact ⟨_, (variantG_cases h).mpr (.inr ⟨hr, next, rfl⟩), .refl _⟩
  · refine ⟨_, direct, ?_⟩
    rw [play_stretch_commute hr h who tight]
    exact .step (.refl _) _

private theorem variants_cut {b : GBoard} {r : Nat} (hr : IsClearG b r) {c : Col} (who : Bool)
    (h : (b.cols c).length < b.h) {v} (hv : v ∈ variantsG (stretchBoardG b r hr) c who) :
    ∃ q ∈ variantsG b c who, GCone q v := by
  let s := (b.cols c).length + 3
  have h' := free_cut hr h
  rcases (variantG_cases h').mp hv with rfl | ⟨ht, noNext, rfl⟩
  · exact direct_transfer hr who h
  by_cases e : r = s
  · have len : ((stretchBoardG b r hr).cols c).length = (b.cols c).length := by
      rw [len_stretch, up, ite_eq_left (by dsimp [s] at e; omega)]
    have tight : ((stretchBoardG b r hr).cols c).length + 3 = r := by rw [len]; exact e.symm
    have hc := clear_center hr
    have adj := stretch_adjacent ht (by rw [tight]; exact hc)
    obtain ⟨q, mem, path⟩ := direct_transfer hr who h
    refine ⟨q, mem, ?_⟩
    rw [play_congr_board adj, play_stretch_commute _ h' who (by omega)]
    have repaired : IsClearG (playColG (stretchBoardG b r hr) c who h')
        (((stretchBoardG b r hr).cols c).length + 3 + 1) := by
      rw [tight]
      subst r
      exact clearG_after_prestretch_play h who hr
    exact .step path repaired
  · have tt : ((stretchBoardG b r hr).cols c).length + 3 = up r s := by
      rw [len_stretch]; dsimp [s]; unfold up
      rcases clearG_col_dichotomy hr c with h | h <;> (repeat' split) <;> omega
    have tn : ((stretchBoardG b r hr).cols c).length + 3 + 1 = up r (s + 1) := by
      rw [tt]; unfold up; (repeat' split) <;> omega
    have hs := (clear_up hr s).mp (by rw [← tt]; exact ht)
    have hn : ¬ IsClearG b (s + 1) := fun h => noNext (by rw [tn]; exact (clear_up hr (s + 1)).mpr h)
    have source := (variantG_cases (who := who) h).mpr (.inr ⟨hs, hn, rfl⟩)
    refine ⟨_, source, ?_⟩
    have ne : up s r ≠ ((stretchBoardG b s hs).cols c).length + 3 := by
      rw [len_stretch]; dsimp [s] at *; unfold up; (repeat' split) <;> omega
    have swap := (stretch_congr_cut ht tt).trans (stretch_diamond hr hs)
    rw [play_congr_board swap, play_stretch_commute _ (free_cut hs h) who ne]
    exact .step (.refl _) _

theorem global_move_transfer {b b' : GBoard} (path : GCone b b') (c : Col) (who : Bool)
    (legal : (b'.cols c).length < b'.h) :
    (b.cols c).length < b.h ∧ ∃ q ∈ variantsG b c who, GCone q (playColG b' c who legal) := by
  refine ⟨(free_gCone path c).mp legal, ?_⟩
  have cover {a z : GBoard} (steps : GCone a z) (hz : (z.cols c).length < z.h) :
      ∀ v ∈ variantsG z c who, ∃ q ∈ variantsG a c who, GCone q v := by
    induction steps with
    | refl => exact fun v hv => ⟨v, hv, .refl _⟩
    | step _ clear ih =>
      intro v hv
      have f := (free_gCone (.step (.refl _) clear) c).mp hz
      obtain ⟨w, hw, wv⟩ := variants_cut clear who f hv
      obtain ⟨q, hq, qw⟩ := ih f w hw
      exact ⟨q, hq, gCone_trans qw wv⟩
  exact cover path legal _ ((variantG_cases legal).mpr (.inl rfl))

instance instDecidableEqGBoard : DecidableEq GBoard := fun a b =>
  decidable_of_iff (a.h = b.h ∧ ∀ c, a.cols c = b.cols c)
    ⟨fun h => GBoard.ext_cols h.1 h.2, by rintro rfl; exact ⟨rfl, fun _ => rfl⟩⟩

def applyGCuts (b : GBoard) : List Nat → Option GBoard
  | [] => some b
  | r :: rs => if h : IsClearG b r then applyGCuts (stretchBoardG b r h) rs else none

theorem applyGCuts_sound {b d : GBoard} {rs : List Nat} (ok : applyGCuts b rs = some d) :
    GCone b d := by
  induction rs generalizing b with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact .refl _
  | cons r rs ih =>
    unfold applyGCuts at ok
    split at ok
    next clear => exact gCone_trans (.step (.refl _) clear) (ih ok)
    next => contradiction

-- ============================================================================
-- 3. Strict C→G Gate (`strictGateAtP`, `strictCToGGateCheck`)
-- ============================================================================

theorem gCone_pure_air {b : GBoard} {r : Nat} (clear : IsClearG b r)
    (above : ∀ c, (b.cols c).length ≤ r) (n : Nat) :
    ∃ d, GCone b d ∧ gBoardToPos d = airExtendPos (gBoardToPos b) n := by
  induction n generalizing b with
  | zero => exact ⟨_, .refl _, rfl⟩
  | succ n ih =>
    have next : IsClearG (stretchBoardG b r clear) r := by
      simpa only [up, Nat.le_refl, ↓reduceIte] using (clear_up clear r).mpr clear
    have low (c : Col) : ((stretchBoardG b r clear).cols c).length ≤ r := by
      rw [len_stretch, up, ite_eq_left (above c)]
      exact above c
    obtain ⟨d, path, e⟩ := ih next low
    refine ⟨d, gCone_trans (.step (.refl _) clear) path, e.trans ?_⟩
    rw [gBoardToPos_pure_air_stretch b r clear above]
    exact Pos.ext (by change b.h + 2 * 1 + 2 * n = b.h + 2 * (n + 1); omega) rfl

private theorem cone_of_no_ranksP {p : OddRep} {v : Pos}
    (empty : (allowedRanksP p).isEmpty = true) (path : Cone p.pos v) : v = p.pos := by
  cases path with
  | base => rfl
  | step k hk _ =>
    have mem := mem_allowedRanksP.mpr hk
    rw [List.isEmpty_iff.mp empty] at mem
    contradiction

private theorem cone_only_air {p v : Pos} (path : Cone p v) (st : ∀ c, Stack (p.col c))
    (onlyAir : ∀ k, Allowed p k → k = oddAirRank p) : ∃ n, v = airExtendPos p n := by
  induction path with
  | base => exact ⟨0, rfl⟩
  | @step a v k hk _ ih =>
    have ek := onlyAir k hk
    subst k
    have cut : stretch a (oddAirRank a) = airExtendPos a 1 :=
      Pos.ext rfl (funext fun c => air_cut_eq (st c).air)
    obtain ⟨n, eq⟩ := ih (stack_stretch hk st) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := unlift_allowed hk hz
      rw [onlyAir x hx, cut]
      funext c
      exact ite_eq_left (Nat.le_refl _))
    refine ⟨n + 1, eq.trans ?_⟩
    rw [cut]
    exact Pos.ext (by change a.h + 2 * 1 + 2 * n = a.h + 2 * (n + 1); omega) rfl

/-- Fast packed strict C→G gate: checks that `p` either has no SW ranks at all (frozen),
    or only the pure-air SW rank AND has a pure-air clear G-cut. -/
def strictGateAtP (p : OddRep) (fit : p.GFits) : Bool :=
  let ranks := allowedRanksP p
  ranks.isEmpty || (ranks.all (fun k => allCols fun c => Nat.beq (k c) ((p.cols c).len + 2)) &&
    (List.range (p.h + 1)).any fun r =>
      let b := p.gBoard fit
      allCols (fun c => Nat.ble (p.cols c).len r) && isClearGBool b r)

def strictCToGGateCheck (p : OddRep) : Bool :=
  if h : p.GFits then strictGateAtP p h else false

theorem strictGateAtP_sound {p : OddRep} {v : Pos} (fit : p.GFits)
    (ok : strictGateAtP p fit = true) (path : Cone p.pos v) :
    ∃ d, GCone (p.gBoard fit) d ∧ gBoardToPos d = v := by
  rcases Bool.or_eq_true_iff.mp ok with empty | air
  · exact ⟨p.gBoard fit, .refl _, (p.gBoard_pos fit).trans (cone_of_no_ranksP empty path).symm⟩
  · obtain ⟨ranks, test⟩ := Bool.and_eq_true_iff.mp air
    obtain ⟨r, _, both⟩ := List.any_eq_true.mp test
    obtain ⟨low, clear⟩ := Bool.and_eq_true_iff.mp both
    have hOnlyAir : ∀ k, Allowed p.pos k → k = oddAirRank p.pos := by
      intro k hk
      have hall := allCols_iff.mp (List.all_eq_true.mp ranks k (mem_allowedRanksP.mpr hk))
      funext c
      exact Nat.eq_of_beq_eq_true (hall c)
    obtain ⟨n, eq⟩ := cone_only_air path p.pos_stacks hOnlyAir
    have hLow : ∀ c, ((p.gBoard fit).cols c).length ≤ r := by
      intro c
      have hle := Nat.le_of_ble_eq_true (allCols_iff.mp low c)
      simpa [OddRep.gBoard, OddRep.colsList] using hle
    obtain ⟨d, g, e⟩ := gCone_pure_air (of_decide_eq_true clear) hLow n
    exact ⟨d, g, by simpa only [p.gBoard_pos fit, eq] using e⟩

theorem strictCToGGate_sound {p : OddRep} (fit : p.GFits) {v : Pos}
    (ok : strictCToGGateCheck p = true) (path : Cone p.pos v) :
    ∃ d, GCone (p.gBoard fit) d ∧ gBoardToPos d = v :=
  strictGateAtP_sound fit (by simpa only [strictCToGGateCheck, dite_eq_left fit] using ok) path

-- ============================================================================
-- 4. `OddHybridCone` and Fast G-Mode Leaf Verifier (`OddGLeafCert`, `oddGLeafCheck`)
-- ============================================================================

/-- Hybrid cone: `isC = true` is the full SW column-cut cone `Cone`;
    `isC = false` is the global horizontal-cut cone `GCone`. -/
inductive OddHybridCone : Bool → Pos → Pos → Prop where
  | col {p r : Pos} (path : Cone p r) : OddHybridCone true p r
  | global {p : Pos} {d : GBoard} (cap : ∀ c, (p.col c).top ≤ p.h + 1)
      (path : GCone (posToGBoard p cap) d) : OddHybridCone false p (gBoardToPos d)

theorem OddHybridCone.colPath {p r : Pos} (h : OddHybridCone true p r) : Cone p r := by
  cases h; assumption

theorem OddHybridCone.globalPath {p r : Pos} (h : OddHybridCone false p r)
    (cap : ∀ c, (p.col c).top ≤ p.h + 1) :
    ∃ d, GCone (posToGBoard p cap) d ∧ gBoardToPos d = r := by
  cases h with | global _ g => exact ⟨_, g, rfl⟩

theorem OddHybridCone.toCone {m : Bool} {p r : Pos} (h : OddHybridCone m p r)
    (st : ∀ c, Stack (p.col c)) : Cone p r := by
  cases h with
  | col path => exact path
  | global cap path => simpa only [gBoardToPos_posToGBoard _ cap st] using gCone_to_swCone path

-- Canonical run-start decomposition of `GCone` into `SW.series`

/-- Map a global cut `r` to a valid SW rank (equal to `r` in tall columns, `len c + 2` in short columns). -/
def gCutRank (b : GBoard) (r : Nat) : Rank :=
  fun c => if (b.cols c).length ≤ r then (b.cols c).length + 2 else r

/-- Minimal cut in the contiguous clear-cut interval containing `r`. -/
def gRunStart (b : GBoard) : Nat → Nat
  | 0 => 0
  | r + 1 => if isClearGBool b r then gRunStart b r else r + 1

private theorem gRunStart_spec {b : GBoard} {r : Nat} (hr : IsClearG b r) :
    gRunStart b r ≤ r ∧
    (∀ t, gRunStart b r ≤ t → t ≤ r → IsClearG b t) ∧
    ¬ IsClearG b (gRunStart b r - 1) := by
  induction r with
  | zero => have := (clearG_bounds hr).1; omega
  | succ r ih =>
    unfold gRunStart
    by_cases hprev : IsClearG b r
    · have hpb : isClearGBool b r = true := decide_eq_true hprev
      rw [ite_eq_left (by simp [hpb])]
      obtain ⟨h1, h2, h3⟩ := ih hprev
      refine ⟨by omega, fun t ht1 ht2 => ?_, h3⟩
      by_cases heq : t = r + 1
      · exact heq ▸ hr
      · exact h2 t ht1 (by omega)
    · have hpb : isClearGBool b r = false := decide_eq_false hprev
      rw [ite_eq_right (by simp [hpb])]
      refine ⟨Nat.le_refl _, fun t ht1 ht2 => ?_, by simpa using hprev⟩
      have : t = r + 1 := by omega
      exact this ▸ hr

private theorem stretch_run_eq {R : GBoard} {a c : Nat} (hac : a ≤ c)
    (hAll : ∀ t, a ≤ t → t ≤ c → IsClearG R t) :
    stretchBoardG R c (hAll c hac (Nat.le_refl _)) =
      stretchBoardG R a (hAll a (Nat.le_refl _) hac) := by
  induction c with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ c ih =>
    by_cases heq : a = c + 1
    · subst heq; rfl
    · have h1 := stretch_adjacent (hAll c (by omega) (by omega)) (hAll (c + 1) hac (Nat.le_refl _))
      exact h1.symm.trans (ih (by omega) (fun t ht1 ht2 => hAll t ht1 (by omega)))

private theorem evalAxis_append_singleton (s : Axis) (xs : List Nat) (a : Nat) :
    evalAxis s (xs ++ [a]) = cutAxis (evalAxis s xs) ((warp xs).push a) := by
  apply Axis.ext
  · change (warp (xs ++ [a])).push s.top = up ((warp xs).push a) ((warp xs).push s.top)
    simp [warp, List.foldl_append, addCut, compose, single]
  · funext y
    change s.read ((warp (xs ++ [a])).pull y) = s.read ((warp xs).pull (down ((warp xs).push a) y))
    simp [warp, List.foldl_append, addCut, compose, single]

private theorem warp_push_mono_add {xs : List Nat} {w : Warp} (hw : WarpLaw xs w) {a b : Nat}
    (hab : a ≤ b) : w.push a + (b - a) ≤ w.push b := by
  rw [hw.location a, hw.location b]
  have hcp : ∀ ys : List Nat,
      ys.countP (fun x => decide (x < a)) ≤ ys.countP (fun x => decide (x < b)) := by
    intro ys
    induction ys with
    | nil => simp
    | cons x rest ih =>
      simp only [List.countP_cons]
      by_cases h1 : x < a
      · have h2 : x < b := by omega
        simp [h1, h2]; omega
      · by_cases h2 : x < b <;> simp [h1, h2] <;> omega
  have := hcp xs
  omega

private theorem countP_lt_succ_mem {xs : List Nat} {m : Nat}
    (h : xs.countP (fun x => decide (x < m)) < xs.countP (fun x => decide (x < m + 1))) :
    m ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    simp only [List.countP_cons] at h
    by_cases hxm : x = m
    · subst hxm; simp
    · have hEq : decide (x < m) = decide (x < m + 1) := by
        by_cases hlt : x < m
        · simp [hlt, show x < m + 1 by omega]
        · simp [hlt, show ¬ x < m + 1 by omega]
      rw [hEq] at h
      exact List.mem_cons_of_mem x (ih (by omega))

private def GCanonical (b R : GBoard) (rs : List Nat) : Prop :=
  (∀ r ∈ rs, IsClearG b r ∧ ¬ IsClearG b (r - 1)) ∧
  gBoardToPos R = series (gBoardToPos b) (rs.map (gCutRank b)) ∧
  (∀ y, IsLandmarkG R y ↔ ∃ ℓ, IsLandmarkG b ℓ ∧ (warp rs).push ℓ = y)

private theorem cutAxis_above_eq {s : Axis} {a : Nat} (ha : AirAbove s) (hle : s.top + 1 ≤ a) :
    cutAxis s a = s := by
  apply Axis.ext
  · change up a s.top = s.top
    rw [up, ite_eq_left (by omega)]
  · funext y
    change s.read (down a y) = s.read y
    unfold down
    by_cases hy : y ≤ a
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, ha (y - 2) (by omega), ha y (by omega)]

private theorem gCone_canonical {b d : GBoard} (path : GCone b d) :
    ∃ rs : List Nat, GCanonical b d rs := by
  induction path with
  | refl =>
    exact ⟨[], (fun _ h => by cases h), rfl, fun y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩⟩
  | @step R _ s clear ih =>
    obtain ⟨rs, hRsClear, hSer, hLand⟩ := ih
    let w := warp rs
    have hw : WarpLaw rs w := warp_law rs
    have hRsLtH : ∀ r ∈ rs, r < b.h := fun r hr => by have := clearG_bounds (hRsClear r hr).1; omega
    have hCountH : rs.countP (fun a => decide (a < b.h)) = rs.length := by
      rw [List.countP_eq_length]
      intro r hr; exact decide_eq_true (hRsLtH r hr)
    have hRh : R.h = w.push b.h := by
      have hh := congrArg Pos.h hSer
      change R.h = b.h + 2 * (rs.map (gCutRank b)).length at hh
      rw [List.length_map] at hh
      rw [hw.location b.h, hCountH]; exact hh
    have hPush0 : w.push 0 = 0 := by rw [hw.location 0]; simp
    have hsBounds := clearG_bounds clear
    obtain ⟨m, _, hmLt, hLo, hHi⟩ := interval_index w.push (a := 0) (b := b.h) (z := s)
      (by omega) (by omega) (Nat.zero_le _)
    have hmClear : IsClearG b m := by
      by_cases hEq : w.push m = s
      · refine ⟨Nat.le_of_lt hmLt, fun ℓ hℓ => ?_⟩
        apply Classical.byContradiction
        intro hNear
        have hCntEq : rs.countP (fun r => decide (r < m)) = rs.countP (fun r => decide (r < ℓ)) := by
          apply List.countP_congr
          intro r hr
          have hSep := (hRsClear r hr).1.2 ℓ hℓ
          by_cases h1 : r + 2 < ℓ
          · simp [show r < m by omega, show r < ℓ by omega]
          · have h2 : ℓ + 2 < r := by omega
            simp [show ¬ r < m by omega, show ¬ r < ℓ by omega]
        have hRL := (hLand (w.push ℓ)).mpr ⟨ℓ, hℓ, rfl⟩
        have hRSep := clear.2 (w.push ℓ) hRL
        have hLocM := hw.location m
        have hLocL := hw.location ℓ
        omega
      · have hLtS : w.push m < s := by omega
        have hLocM := hw.location m
        have hLocM1 := hw.location (m + 1)
        have hmMem : m ∈ rs := countP_lt_succ_mem (by omega)
        exact (hRsClear m hmMem).1
    let m₀ := gRunStart b m
    obtain ⟨hm₀Le, hm₀All, hm₀NotPrev⟩ := gRunStart_spec hmClear
    have hAllClearR : ∀ u, w.push m₀ ≤ u → u ≤ s → IsClearG R u := by
      intro u hu1 hu2
      refine ⟨by omega, fun y hy => ?_⟩
      obtain ⟨ℓ, hℓ, rfl⟩ := (hLand y).mp hy
      have hNotNear : ¬ (m₀ ≤ ℓ + 2 ∧ ℓ ≤ m + 2) := by
        intro ⟨h1, h2⟩
        let t := max m₀ (min m ℓ)
        have htClear : IsClearG b t := hm₀All t (Nat.le_max_left _ _) (Nat.max_le.mpr ⟨hm₀Le, Nat.min_le_left _ _⟩)
        have hSep := htClear.2 ℓ hℓ
        omega
      by_cases hLeft : ℓ + 2 < m₀
      · right
        have := warp_push_mono_add hw (show ℓ ≤ m₀ by omega)
        dsimp only [w, m₀] at *; omega
      · left
        have hRight : m + 2 < ℓ := by omega
        have h1 := warp_push_mono_add hw (show m + 1 ≤ ℓ by omega)
        dsimp only [w, m₀] at *; omega
    have hPushLeS : w.push m₀ ≤ s := by
      have := warp_push_mono_add hw hm₀Le
      dsimp only [w, m₀] at *; omega
    have hClearM₀ : IsClearG R (w.push m₀) := hAllClearR (w.push m₀) (Nat.le_refl _) hPushLeS
    have hStretchEq : stretchBoardG R s clear = stretchBoardG R (w.push m₀) hClearM₀ :=
      stretch_run_eq hPushLeS hAllClearR
    refine ⟨rs ++ [m₀], ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact hRsClear r hr1
      · simp only [List.mem_singleton] at hr2
        subst hr2
        exact ⟨hm₀All m₀ (Nat.le_refl _) hm₀Le, hm₀NotPrev⟩
    · rw [hStretchEq, gBoardToPos_stretch]
      let X := rs.map (gCutRank b)
      have hXApp : (rs ++ [m₀]).map (gCutRank b) = X ++ [gCutRank b m₀] := by
        simp [X]
      rw [hXApp]
      have hH : (stretch (gBoardToPos R) (fun _ => w.push m₀)).h =
          (series (gBoardToPos b) (X ++ [gCutRank b m₀])).h := by
        have hh := congrArg Pos.h hSer
        change R.h = b.h + 2 * X.length at hh
        change R.h + 2 = b.h + 2 * (X ++ [gCutRank b m₀]).length
        simp [hh]; omega
      refine Pos.ext hH (funext fun c => ?_)
      have hColR : (gBoardToPos R).col c = evalAxis ((gBoardToPos b).col c) (profile c X) :=
        congrArg (fun p => p.col c) hSer
      have hProfApp : profile c (X ++ [gCutRank b m₀]) = profile c X ++ [gCutRank b m₀ c] := by
        simp [profile]
      change cutAxis ((gBoardToPos R).col c) (w.push m₀) =
        evalAxis ((gBoardToPos b).col c) (profile c (X ++ [gCutRank b m₀]))
      rw [hProfApp, evalAxis_append_singleton, ← hColR]
      have hProfLaw : WarpLaw (profile c X) (warp (profile c X)) := warp_law _
      have hCntCol (y : Nat) (hy : y ≤ (b.cols c).length + 1) :
          (profile c X).countP (fun a => decide (a < y)) =
          rs.countP (fun r => decide (r < min y (b.cols c).length)) := by
        change ((rs.map (gCutRank b)).map (fun k => k c)).countP (fun a => decide (a < y)) = _
        rw [List.map_map, List.countP_map]
        apply List.countP_congr
        intro r _
        simp only [Function.comp_def, decide_eq_true_eq, gCutRank]
        by_cases hle : (b.cols c).length ≤ r
        · rw [ite_eq_left hle]; omega
        · rw [ite_eq_right hle]; omega
      have hTopR : ((gBoardToPos R).col c).top = w.push (b.cols c).length + 1 := by
        have hT := congrArg Axis.top hColR
        change ((gBoardToPos R).col c).top = (warp (profile c X)).push ((b.cols c).length + 1) at hT
        rw [hT, hProfLaw.location, hCntCol ((b.cols c).length + 1) (Nat.le_refl _), hw.location]
        have hMin : min ((b.cols c).length + 1) (b.cols c).length = (b.cols c).length := by omega
        rw [hMin]; omega
      by_cases hShort : (b.cols c).length ≤ m₀
      · have hDich := clearG_col_dichotomy (hm₀All m₀ (Nat.le_refl _) hm₀Le) c
        have hShort3 : (b.cols c).length + 3 ≤ m₀ := by omega
        have hPushGap := warp_push_mono_add hw (show (b.cols c).length ≤ m₀ by omega)
        have hCutR1 : cutAxis ((gBoardToPos R).col c) (w.push m₀) = (gBoardToPos R).col c :=
          cutAxis_above_eq (gBoardToPos_stacks R c).air (by omega)
        have hRankM0 : gCutRank b m₀ c = (b.cols c).length + 2 := ite_eq_left hShort
        have hPush2 : (warp (profile c X)).push (gCutRank b m₀ c) ≥ ((gBoardToPos R).col c).top + 1 := by
          rw [hRankM0, hProfLaw.location, hTopR, hw.location]
          have hGe : ∀ ys : List Nat,
              ys.countP (fun r => decide (r < (b.cols c).length)) ≤
              ys.countP (fun r => decide (gCutRank b r c < (b.cols c).length + 2)) := by
            intro ys
            induction ys with
            | nil => simp
            | cons r rest ih =>
              simp only [List.countP_cons]
              by_cases hlt : r < (b.cols c).length
              · have hgt : gCutRank b r c < (b.cols c).length + 2 := by
                  unfold gCutRank; rw [ite_eq_right (by omega)]; omega
                simp [hlt, hgt]; omega
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                split <;> omega
          have hGe' : rs.countP (fun r => decide (r < (b.cols c).length)) ≤
              (profile c X).countP (fun a => decide (a < (b.cols c).length + 2)) := by
            change _ ≤ ((rs.map (gCutRank b)).map (fun k => k c)).countP _
            rw [List.map_map, List.countP_map]
            exact hGe rs
          omega
        have hCutR2 : cutAxis ((gBoardToPos R).col c) ((warp (profile c X)).push (gCutRank b m₀ c)) =
            (gBoardToPos R).col c :=
          cutAxis_above_eq (gBoardToPos_stacks R c).air hPush2
        rw [hCutR1, hCutR2]
      · have hRankM0 : gCutRank b m₀ c = m₀ := ite_eq_right hShort
        have hPushEq : (warp (profile c X)).push (gCutRank b m₀ c) = w.push m₀ := by
          rw [hRankM0, hProfLaw.location, hCntCol m₀ (by omega), hw.location]
          have hMin : min m₀ (b.cols c).length = m₀ := by omega
          rw [hMin]
        rw [hPushEq]
    · intro y
      rw [hStretchEq, landmark_image hClearM₀]
      have hWarpApp : warp (rs ++ [m₀]) = addCut w m₀ := by
        simp [w, warp, List.foldl_append]
      rw [hWarpApp]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨ℓ, hℓ, rfl⟩ := (hLand l).mp hl
        exact ⟨ℓ, hℓ, rfl⟩
      · rintro ⟨ℓ, hℓ, rfl⟩
        exact ⟨w.push ℓ, (hLand (w.push ℓ)).mpr ⟨ℓ, hℓ, rfl⟩, rfl⟩

/-- Fast G-mode leaf certificate covering all 4 G-cone leaf classes:
    - `gSingleton spec`: zero clear G-cuts on `b` (`GCone b d → d = b`)
    - `gPureAir spec`: all clear G-cuts lie strictly above all stones + 4 headroom (`OddAirMonotonicity`)
    - `gChain hasAir specPool`: contiguous stone clear-cut runs collapsed into one sorted chart,
      checked across the tight-clipped box `[0..oddTightKP]` + `OddAirMonotonicity`
    - `cCone cert`: full SW C-cone leaf (`oddConeLeafCheckP`), valid for both C and G nodes. -/
inductive OddGLeafCert where
  | gSingleton (spec : OddCertSpec)
  | gPureAir (spec : OddCertSpec)
  | gChain (hasAir : Bool) (specPool : List OddCertSpec)
  | cCone (cert : OddConeCert)

/-- Sorted list of minimal cuts of contiguous stone clear-cut intervals of `b`. -/
def gStoneRunStarts (b : GBoard) : List Nat :=
  (List.range (b.h + 1)).filter fun r =>
    isClearGBool b r && !isClearGBool b (r - 1) &&
    anyCols fun c => Nat.ble (r + 1) (b.cols c).length

/-- Kernel-computable G-mode leaf verifier on `OddRep` with `fit : p.GFits`. -/
def oddGLeafCheckG (p : OddRep) (fit : p.GFits) : OddGLeafCert → Bool
  | .gSingleton spec =>
    let b := p.gBoard fit
    (p.h % 2 == 1) &&
    !(List.range (p.h + 1)).any (isClearGBool b) &&
    oddPairLeafCheck p.h p.colsList spec
  | .gPureAir spec =>
    let b := p.gBoard fit
    (p.h % 2 == 1) &&
    allCols (fun c => Nat.ble ((p.cols c).len + 4) p.h) &&
    ((List.range (p.h + 1)).all fun r =>
      !isClearGBool b r || allCols fun c => Nat.ble (p.cols c).len r) &&
    oddPairLeafCheck p.h p.colsList spec
  | .gChain hasAir specPool =>
    let b := p.gBoard fit
    let runs := gStoneRunStarts b
    let marks := runs.map (gCutRank b)
    (p.h % 2 == 1) &&
    (hasAir || ((List.range (p.h + 1)).all fun r =>
      !isClearGBool b r || anyCols fun c => Nat.ble (r + 1) (p.cols c).len)) &&
    chartValidP p marks &&
    oddBoxCheck p marks specPool
  | .cCone cert =>
    oddConeLeafCheckP p cert

/-- Kernel-computable G-mode leaf verifier on `OddRep` (checks `p.GFits` automatically). -/
def oddGLeafCheck (p : OddRep) (cert : OddGLeafCert) : Bool :=
  if h : p.GFits then oddGLeafCheckG p h cert else false

private theorem gCone_no_clear {b d : GBoard} (path : GCone b d)
    (hNo : ∀ r ≤ b.h, ¬ IsClearG b r) : d = b := by
  induction path with
  | refl => rfl
  | step _ clear ih =>
    subst ih
    exact False.elim (hNo _ clear.1 clear)

private theorem gCone_only_air_g {b d : GBoard} (path : GCone b d)
    (hAir : ∀ r ≤ b.h, IsClearG b r → ∀ c, (b.cols c).length ≤ r) :
    d.cols = b.cols ∧ ∃ n, d.h = b.h + 2 * n := by
  induction path with
  | refl => exact ⟨rfl, 0, by simp⟩
  | @step R _ r clear ih =>
    obtain ⟨hCols, n, hH⟩ := ih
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
    exact ⟨hColsNext, n + 1, by change R.h + 2 = _; omega⟩

/-- Exact Soundness Theorem for `oddGLeafCheckG`:
    On a live G-node `p.gBoard fit`, `oddGLeafCheckG p fit cert = true` certifies
    `BWin true (gBoardToPos d)` for EVERY `d` in the infinite G-cone `GCone (p.gBoard fit) d`. -/
theorem oddGLeafCheckG_sound {p : OddRep} (fit : p.GFits) {cert : OddGLeafCert}
    (hLive : Live p.pos)
    (hOk : oddGLeafCheckG p fit cert = true) :
    ∀ d, GCone (p.gBoard fit) d → BWin true (gBoardToPos d) := by
  intro d path
  let b := p.gBoard fit
  have hbH : b.h = p.h := rfl
  have hbPos : gBoardToPos b = p.pos := p.gBoard_pos fit
  have hbLen (c : Col) : (b.cols c).length = (p.cols c).len := by
    simp [b, OddRep.gBoard, OddRep.colsList]
  cases cert with
  | gSingleton spec =>
    simp only [oddGLeafCheckG, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hOk
    obtain ⟨⟨_, hNoClear⟩, hLeaf⟩ := hOk
    have hNo : ∀ r ≤ b.h, ¬ IsClearG b r := by
      intro r hr hc
      have hAny : (List.range (p.h + 1)).any (isClearGBool b) = true :=
        List.any_eq_true.mpr ⟨r, List.mem_range.mpr (by omega), decide_eq_true hc⟩
      rw [hAny] at hNoClear; cases hNoClear
    have hEq : d = b := gCone_no_clear path hNo
    rw [hEq, hbPos]
    exact oddPairLeafCheck_sound p.pos_stacks hLive (by rwa [p.posToCols_eq])
  | gPureAir spec =>
    simp only [oddGLeafCheckG, Bool.and_eq_true, beq_iff_eq, allCols_iff, Nat.ble_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hOk
    obtain ⟨⟨⟨hOdd, hRoom⟩, hAirOnly⟩, hLeaf⟩ := hOk
    have hAir : ∀ r ≤ b.h, IsClearG b r → ∀ c, (b.cols c).length ≤ r := by
      intro r hr hc c
      rcases hAirOnly r (List.mem_range.mpr (by omega)) with hNot | hLe
      · have ht : isClearGBool b r = true := decide_eq_true hc
        rw [ht] at hNot; cases hNot
      · rw [hbLen c]; exact hLe c
    obtain ⟨hCols, n, hH⟩ := gCone_only_air_g path hAir
    have hPosEq : gBoardToPos d = airExtendPos p.pos n := by
      rw [← hbPos]
      refine Pos.ext (by change d.h = b.h + 2 * n; exact hH) (funext fun c => ?_)
      change colsToAxis (d.cols c) = colsToAxis (b.cols c)
      rw [hCols]
    rw [hPosEq]
    have hRoomPos : ∀ c, (p.pos.col c).top - 1 + 4 ≤ p.pos.h := fun c => by
      change (p.cols c).len + 1 - 1 + 4 ≤ p.h
      have := hRoom c; omega
    exact oddAirMonotonicity_bwin p.pos_stacks hLive hOdd hRoomPos
      (by rwa [p.posToCols_eq]) n
  | gChain hasAir specPool =>
    simp only [oddGLeafCheckG, Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨⟨⟨hOdd, _⟩, hValid⟩, hBox⟩ := hOk
    obtain ⟨rs, hRsClear, hSer, _⟩ := gCone_canonical path
    have hSw : Cone p.pos (gBoardToPos d) := hbPos ▸ gCone_to_swCone path
    have hLiveD : Live (gBoardToPos d) := live_cone hSw hLive
    rw [hbPos] at hSer
    rw [hSer] at hLiveD ⊢
    let runs := gStoneRunStarts b
    let marks := runs.map (gCutRank b)
    have hIn : ∀ z ∈ rs.map (gCutRank b), z = oddAirRank p.pos ∨ z ∈ marks := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hrClear, hrNotPrev⟩ := hRsClear r hr
      by_cases hAir : ∀ c, (b.cols c).length ≤ r
      · left
        funext c
        unfold gCutRank oddAirRank
        rw [ite_eq_left (hAir c), hbLen c]
        rfl
      · right
        apply List.mem_map_of_mem
        simp only [runs, gStoneRunStarts, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true', anyCols_iff, Nat.ble_eq]
        refine ⟨by have : r ≤ b.h := hrClear.1; omega, ⟨decide_eq_true hrClear, decide_eq_false hrNotPrev⟩, ?_⟩
        apply Classical.byContradiction
        intro hNo
        apply hAir
        intro c
        apply Nat.le_of_not_gt
        intro hLt
        exact hNo ⟨c, hLt⟩
    have hAirRoom : oddAirRank p.pos ∈ rs.map (gCutRank b) → ∀ c, (p.cols c).len + 4 ≤ p.h := by
      intro hMem c
      obtain ⟨r, hr, hEq⟩ := List.mem_map.mp hMem
      have hrClear := (hRsClear r hr).1
      have hEqC := congrFun hEq c
      unfold gCutRank oddAirRank at hEqC
      change (if (b.cols c).length ≤ r then (b.cols c).length + 2 else r) = (p.cols c).len + 1 + 1 at hEqC
      rw [hbLen c] at hEqC
      have hLenLeR : (b.cols c).length ≤ r := by
        by_cases h : (b.cols c).length ≤ r
        · exact h
        · rw [hbLen c] at h
          rw [ite_eq_right h] at hEqC
          have := clearG_col_dichotomy hrClear c
          rw [hbLen c] at this
          omega
      have hDich := clearG_col_dichotomy hrClear c
      have hBounds : r + 3 ≤ b.h := (clearG_bounds hrClear).2
      rw [hbLen c] at hDich hLenLeR
      omega
    exact oddBoxCheck_series_sound ⟨hOdd, fit⟩ hValid hBox (rs.map (gCutRank b)) hIn hAirRoom hLiveD
  | cCone cert =>
    have hSw : Cone p.pos (gBoardToPos d) := hbPos ▸ gCone_to_swCone path
    exact oddConeLeafCheckP_sound hLive hOk (gBoardToPos d) hSw

theorem oddGLeafCheck_sound {p : OddRep} {cert : OddGLeafCert}
    (hLive : Live p.pos) (hOk : oddGLeafCheck p cert = true) :
    ∀ (fit : p.GFits) d, GCone (p.gBoard fit) d → BWin true (gBoardToPos d) := by
  intro fit
  unfold oddGLeafCheck at hOk
  rw [dite_eq_left fit] at hOk
  exact oddGLeafCheckG_sound fit hLive hOk

-- ============================================================================
-- 5. Hybrid G+C Witness Graph Verifier (`OddHybridFile`)
-- ============================================================================

/-- Hybrid edge: replays `cMarks` when targeting a C-node (`d.isC = true`) or `gCuts`
    when targeting a G-node (`d.isC = false`), in the selected orientation. -/
structure OddHybridEdge where
  move : Col
  vr : Nat
  dst : Nat
  mirrored : Bool := false
  cMarks : List Rank := []
  gCuts : List Nat := []

/-- Node payload in a Hybrid G+C witness graph for Black's forced win (`BWin`). -/
inductive OddHybridPayload where
  | blackFour
  | oddLeaf (cert : OddGLeafCert)
  | castCToG (dst : Nat) (mirrored : Bool) (gCuts : List Nat)
  | extCert (idx : Nat) (mirrored : Bool)
  | blackStep (move : Col) (edges : List OddHybridEdge)
  | whiteStep (edges : List OddHybridEdge)

structure OddHybridNode where
  rep : OddRep
  isC : Bool
  whiteTurn : Bool
  payload : OddHybridPayload

/-- External certificate descriptor supporting both C-mode (`isC = true`) and G-mode (`isC = false`). -/
structure OddExtCert where
  isC : Bool
  whiteTurn : Bool
  rep : OddRep

structure OddHybridFile where
  n : Nat
  nodes : RowTree OddHybridNode n
  extCerts : Array OddExtCert := #[]

/-- Soundness assumption for externally certified C-cone or G-cone subtrees. -/
abbrev ExtOddHybridCertsSound (xs : Array OddExtCert) : Prop :=
  ∀ (i : Nat) (e : OddExtCert), xs[i]? = some e →
    ∀ r, OddHybridCone e.isC e.rep.pos r → BWin e.whiteTurn r

@[simp] theorem extOddHybridCertsSound_empty : ExtOddHybridCertsSound #[] := by
  intro i e h; simp at h

private def orientG (b : GBoard) (mir : Bool) : GBoard :=
  if mir then mirrorGBoard b else b

private theorem orientG_pos (b : GBoard) (mir : Bool) :
    gBoardToPos (orientG b mir) = oriented (gBoardToPos b) mir := by
  cases mir <;> rfl

private theorem gMirror_source {b v : GBoard} {m : Bool} (path : GCone (orientG b m) v) :
    GCone b (orientG v m) := by
  cases m
  · exact path
  · simpa only [orientG, ↓reduceIte, mirrorGBoard_invol] using mirror_gCone path

private theorem oriented_bwin_h (t : Bool) (p : Pos) (mir : Bool) :
    BWin t (oriented p mir) ↔ BWin t p := by
  cases mir
  · exact Iff.rfl
  · exact mirror_bwin t p

private theorem oriented_holes_h (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let f (c : Col) := p.h + 1 - (p.col c).top
    change f 5 + f 4 + f 3 + f 2 + f 1 + f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    omega

private theorem oriented_cone_dest_h {p q r : Pos} {mir : Bool}
    (hWalk : Cone (oriented p mir) q) (hTail : Cone q r) :
    Cone p (oriented r mir) := by
  have hBoth := cone_trans hWalk hTail
  cases mir with
  | false => exact hBoth
  | true =>
    simpa only [oriented, ↓reduceIte, mirror_invol] using (mirror_cone _ _).mpr hBoth

/-- Route check from a C-variant (`q : OddRep`) to a C or G destination. -/
private def routeCheckC (dstC : Bool) (q : OddRep) (dst : OddRep) (mir : Bool)
    (cMarks : List Rank) (gCuts : List Nat) : Bool :=
  if dstC then
    walkCheckP q (orientOddRep dst mir) cMarks
  else if hd : dst.GFits then
    if hq : q.GFits then
      strictGateAtP q hq &&
      (applyGCuts (orientG (dst.gBoard hd) mir) gCuts).any (fun b => decide (b = q.gBoard hq))
    else false
  else false

/-- Route check from a G-variant (`q : GBoard`) to a C or G destination. -/
private def routeCheckG (dstC : Bool) (q : GBoard) (dst : OddRep) (mir : Bool)
    (cMarks : List Rank) (gCuts : List Nat) : Bool :=
  if dstC then
    walkCheckP (gBoardToOddRep q) (orientOddRep dst mir) cMarks
  else if hd : dst.GFits then
    (applyGCuts (orientG (dst.gBoard hd) mir) gCuts).any (fun b => decide (b = q))
  else false

private theorem routeCheckC_sound {dstC q dst mir cMarks gCuts r}
    (ok : routeCheckC dstC q dst mir cMarks gCuts = true) (path : Cone q.pos r) :
    OddHybridCone dstC dst.pos (oriented r mir) := by
  cases dstC with
  | true =>
    have hWalk : Cone (oriented dst.pos mir) q.pos := by
      rw [← orientOddRep_pos]
      exact walkCheckP_sound ok
    exact .col (oriented_cone_dest_h hWalk path)
  | false =>
    simp only [routeCheckC, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i hd
    split at ok <;> try contradiction
    rename_i hq
    obtain ⟨gate, replay⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b, run, same⟩ := (Option.any_eq_true _ _).mp replay
    obtain rfl : b = q.gBoard hq := of_decide_eq_true same
    obtain ⟨d, tail, rfl⟩ := strictGateAtP_sound hq gate path
    have whole := gMirror_source (gCone_trans (applyGCuts_sound run) tail)
    rw [dst.gBoard_eq_posToGBoard hd] at whole
    exact orientG_pos d mir ▸ OddHybridCone.global (dst.gCap hd) whole

private theorem routeCheckG_sound {dstC q dst mir cMarks gCuts r}
    (ok : routeCheckG dstC q dst mir cMarks gCuts = true) (path : OddHybridCone false (gBoardToPos q) r) :
    OddHybridCone dstC dst.pos (oriented r mir) := by
  cases dstC with
  | true =>
    have hWalk : Cone (oriented dst.pos mir) (gBoardToPos q) := by
      rw [← orientOddRep_pos, ← gBoardToOddRep_pos q]
      exact walkCheckP_sound ok
    have hTail : Cone (gBoardToPos q) r := path.toCone (gBoardToPos_stacks q)
    exact .col (oriented_cone_dest_h hWalk hTail)
  | false =>
    simp only [routeCheckG, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i hd
    obtain ⟨b, run, same⟩ := (Option.any_eq_true _ _).mp ok
    obtain rfl : b = q := of_decide_eq_true same
    obtain ⟨d, tail, rfl⟩ := path.globalPath (gBoardToPos_cap b)
    rw [posToGBoard_gBoardToPos] at tail
    have whole := gMirror_source (gCone_trans (applyGCuts_sound run) tail)
    rw [dst.gBoard_eq_posToGBoard hd] at whole
    exact orientG_pos d mir ▸ OddHybridCone.global (dst.gCap hd) whole

private def checkHybridFan {α : Type} (test : α → OddHybridEdge → Bool) (c : Col) :
    Nat → List α → List OddHybridEdge → Bool
  | _, [], [] => true
  | vr, q :: qs, e :: es =>
    (e.move == c && e.vr == vr && test q e) && checkHybridFan test c (vr + 1) qs es
  | _, _, _ => false

private theorem checkHybridFan_covered {α : Type} {test : α → OddHybridEdge → Bool} {c vr qs es}
    (ok : checkHybridFan test c vr qs es = true) :
    ∀ q ∈ qs, ∃ e, test q e = true := by
  induction qs generalizing vr es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨e, (Bool.and_eq_true_iff.mp one).2⟩
      · exact ih rest q later

private def insertHybridEdge (e : OddHybridEdge) : List OddHybridEdge → List OddHybridEdge
  | [] => [e]
  | a :: es => if e.vr ≤ a.vr then e :: a :: es else a :: insertHybridEdge e es

def OddHybridFile.edgeCheckC (f : OddHybridFile) (n : OddHybridNode) (q : OddRep)
    (e : OddHybridEdge) : Bool :=
  (f.nodes.lookup e.dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) && routeCheckC d.isC q d.rep e.mirrored e.cMarks e.gCuts

def OddHybridFile.edgeCheckG (f : OddHybridFile) (n : OddHybridNode) (q : GBoard)
    (e : OddHybridEdge) : Bool :=
  (f.nodes.lookup e.dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) && routeCheckG d.isC q d.rep e.mirrored e.cMarks e.gCuts

def OddHybridFile.checkMove (f : OddHybridFile) (n : OddHybridNode) (c : Col)
    (edges : List OddHybridEdge) : Bool :=
  let sorted := edges.foldr insertHybridEdge []
  if n.isC then
    checkHybridFan (f.edgeCheckC n) c 0 (variantsListP n.rep c n.whiteTurn) sorted
  else if fit : n.rep.GFits then
    checkHybridFan (f.edgeCheckG n) c 0 (variantsG (n.rep.gBoard fit) c (!n.whiteTurn)) sorted
  else false

def OddHybridFile.whiteColumn (f : OddHybridFile) (n : OddHybridNode)
    (edges : List OddHybridEdge) (c : Col) : Bool :=
  let es := edges.filter (fun e => e.move == c)
  if oddFreeP n.rep c then f.checkMove n c es else es.isEmpty

def OddHybridFile.checkPayload (f : OddHybridFile) (n : OddHybridNode) : OddHybridPayload → Bool
  | .blackFour =>
    oddRepFour n.rep false && !oddRepFour n.rep true
  | .oddLeaf cert =>
    n.whiteTurn && oddLiveCheck n.rep &&
    if n.isC then
      match cert with
      | .cCone c => oddConeLeafCheckP n.rep c
      | _ => false
    else
      oddGLeafCheck n.rep cert
  | .castCToG dst mir gCuts =>
    n.isC && strictCToGGateCheck n.rep &&
    (f.nodes.lookup dst).any fun d =>
      !d.isC && (d.whiteTurn == n.whiteTurn) &&
      if hd : d.rep.GFits then
        if hn : n.rep.GFits then
          (applyGCuts (orientG (d.rep.gBoard hd) mir) gCuts).any (fun b => decide (b = n.rep.gBoard hn))
        else false
      else false
  | .extCert idx mir =>
    f.extCerts[idx]?.any fun e =>
      (e.isC || !n.isC) && (n.whiteTurn == e.whiteTurn) &&
      (e.isC || decide e.rep.GFits) &&
      sameOddRepP n.rep (orientOddRep e.rep mir)
  | .blackStep c edges =>
    !n.whiteTurn && oddLiveCheck n.rep && oddFreeP n.rep c && f.checkMove n c edges
  | .whiteStep edges =>
    n.whiteTurn && oddLiveCheck n.rep && allCols fun c => f.whiteColumn n edges c

def OddHybridFile.checkNode (f : OddHybridFile) (n : OddHybridNode) : Bool :=
  (n.isC || decide n.rep.GFits) && f.checkPayload n n.payload

def OddHybridFile.checkRow (f : OddHybridFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNode

def OddHybridFile.checkBlock (f : OddHybridFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def OddHybridFile.check (f : OddHybridFile) : Bool :=
  f.checkBlock 0 f.n

def OddHybridFile.BlocksOK (f : OddHybridFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlock first count = true ∧ f.BlocksOK (first + count) rest

theorem OddHybridFile.block_checked {f : OddHybridFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first + count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo, hi⟩)

theorem OddHybridFile.checkOfBlocks {f : OddHybridFile} (lengths : List Nat)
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

-- ============================================================================
-- 6. Main Hybrid Soundness Theorems (`soundNode`, `soundC`, `soundG`)
-- ============================================================================

private theorem OddHybridFile.row_pass {f : OddHybridFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) : f.checkNode n = true := by
  have hi := RowTree.lookup_lt row
  have h := block_checked 0 f.n ok (i := i) (Nat.zero_le i) (by omega)
  simpa only [checkRow, row, Option.any_some] using h

theorem OddHybridFile.nodeFits {f : OddHybridFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) (g : n.isC = false) : n.rep.GFits := by
  have h := (Bool.and_eq_true_iff.mp (row_pass ok row)).1
  simpa only [g, Bool.false_or, decide_eq_true_eq] using h

private theorem OddHybridFile.move_child {f : OddHybridFile} {n c es r}
    (fit : n.isC = false → n.rep.GFits)
    (ok : f.checkMove n c es = true)
    (path : OddHybridCone n.isC n.rep.pos r) (legal : Free r c) :
    ∃ j d mir, f.nodes.lookup j = some d ∧ d.whiteTurn = !n.whiteTurn ∧
      OddHybridCone d.isC d.rep.pos (oriented (play r c n.whiteTurn) mir) := by
  cases hc : n.isC with
  | true =>
    simp only [checkMove, hc, ↓reduceIte] at ok
    obtain ⟨v, hv, hTail⟩ := move_transfer_bprime n.whiteTurn n.rep.pos_stacks (hc ▸ path).colPath legal
    obtain ⟨q, hqMem, hqPos⟩ := mem_variantsListP.mpr hv
    obtain ⟨e, hEdge⟩ := checkHybridFan_covered ok q hqMem
    obtain ⟨d, hRow, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
    obtain ⟨hTurn, hRoute⟩ := Bool.and_eq_true_iff.mp hBoth
    exact ⟨e.dst, d, e.mirrored, hRow, beq_iff_eq.mp hTurn,
      routeCheckC_sound hRoute (hqPos ▸ hTail)⟩
  | false =>
    have hp := fit hc
    simp only [checkMove, hc, Bool.false_eq_true, ↓reduceIte, dite_eq_left hp] at ok
    obtain ⟨b, gPath, rfl⟩ := (hc ▸ path).globalPath (n.rep.gCap hp)
    rw [← n.rep.gBoard_eq_posToGBoard hp] at gPath
    obtain ⟨_, q, hqMem, hTail⟩ := global_move_transfer gPath c (!n.whiteTurn) ((gFree_iff b c).mp legal)
    obtain ⟨e, hEdge⟩ := checkHybridFan_covered ok q hqMem
    obtain ⟨d, hRow, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
    obtain ⟨hTurn, hRoute⟩ := Bool.and_eq_true_iff.mp hBoth
    have hChildCone : OddHybridCone false (gBoardToPos q) (play (gBoardToPos b) c n.whiteTurn) := by
      have hG : GCone (posToGBoard (gBoardToPos q) (gBoardToPos_cap q))
          (playColG b c (!n.whiteTurn) ((gFree_iff b c).mp legal)) := by
        rw [posToGBoard_gBoardToPos]; exact hTail
      simpa only [gBoardToPos_play, Bool.not_not] using OddHybridCone.global (gBoardToPos_cap q) hG
    exact ⟨e.dst, d, e.mirrored, hRow, beq_iff_eq.mp hTurn, routeCheckG_sound hRoute hChildCone⟩

/-- Strong-induction measure: a move decreases `holes r` by 1 (so `hybridMeasure` drops by ≥ 1);
    a `castCToG` preserves `holes r` and flips `isC` from `true` to `false` (dropping `hybridMeasure` by 1). -/
private def oddHybridMeasure (p : Pos) (isC : Bool) : Nat :=
  2 * holes p + (if isC then 1 else 0)

private theorem oddMeasure_move {r c} (free : Free r c) (t a b m : Bool) :
    oddHybridMeasure (oriented (play r c t) m) b < oddHybridMeasure r a := by
  have := holes_play free t
  simp only [oddHybridMeasure, oriented_holes_h]
  cases a <;> cases b <;> simp <;> omega

private theorem OddHybridFile.winAt {f : OddHybridFile} (ok : f.check = true)
    (ext : ExtOddHybridCertsSound f.extCerts) (k : Nat) :
    ∀ i n, f.nodes.lookup i = some n → ∀ r, oddHybridMeasure r n.isC = k →
      OddHybridCone n.isC n.rep.pos r → BWin n.whiteTurn r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i n row r hk path
    have payload : f.checkPayload n n.payload = true := (Bool.and_eq_true_iff.mp (row_pass ok row)).2
    have sw : Cone n.rep.pos r := path.toCone n.rep.pos_stacks
    have child (c : Col) (es : List OddHybridEdge) (passed : f.checkMove n c es = true)
        (legal : Free r c) : BWin (!n.whiteTurn) (play r c n.whiteTurn) := by
      obtain ⟨j, d, m, hj, turn, link⟩ := move_child (nodeFits ok row) passed path legal
      have smaller := oddMeasure_move legal n.whiteTurn n.isC d.isC m
      have win := ih _ (hk ▸ smaller) j d hj _ rfl link
      exact (oriented_bwin_h _ _ m).mp (turn ▸ win)
    cases kind : n.payload with
    | blackFour =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨hb, hw⟩ := payload
      exact .terminal ((four_cone sw false).mpr ((oddRepFour_spec _ _).mp hb))
        (fun white => by simp [(oddRepFour_spec _ _).mpr ((four_cone sw true).mp white)] at hw)
    | oddLeaf cert =>
      simp only [kind, checkPayload, Bool.and_eq_true] at payload
      obtain ⟨⟨hTurn, hLive⟩, hLeaf⟩ := payload
      rw [hTurn]
      cases hc : n.isC with
      | true =>
        simp only [hc, ↓reduceIte] at hLeaf
        cases cert with
        | cCone c => exact oddConeLeafCheckP_sound ((oddLiveCheck_iff _).mp hLive) hLeaf r sw
        | _ => cases hLeaf
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hLeaf
        have fit := nodeFits ok row hc
        obtain ⟨d, gPath, rfl⟩ := (hc ▸ path).globalPath (n.rep.gCap fit)
        rw [← n.rep.gBoard_eq_posToGBoard fit] at gPath
        exact oddGLeafCheck_sound ((oddLiveCheck_iff _).mp hLive) hLeaf fit d gPath
    | castCToG dst mir gCuts =>
      simp only [kind, checkPayload, Bool.and_eq_true] at payload
      obtain ⟨⟨hMode, hGate⟩, hLink⟩ := payload
      obtain ⟨d, hj, hFlags⟩ := (Option.any_eq_true _ _).mp hLink
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hFlags
      obtain ⟨⟨hDstG, hTurnEq⟩, hReplay⟩ := hFlags
      split at hReplay <;> try contradiction
      rename_i hd
      split at hReplay <;> try contradiction
      rename_i hn
      obtain ⟨b, hRun, hSame⟩ := (Option.any_eq_true _ _).mp hReplay
      obtain rfl : b = n.rep.gBoard hn := of_decide_eq_true hSame
      obtain ⟨d', hTail, rfl⟩ := strictCToGGate_sound hn hGate sw
      have hWhole := gMirror_source (gCone_trans (applyGCuts_sound hRun) hTail)
      rw [d.rep.gBoard_eq_posToGBoard hd] at hWhole
      have hHit : OddHybridCone d.isC d.rep.pos (oriented (gBoardToPos d') mir) :=
        hDstG ▸ (orientG_pos d' mir ▸ OddHybridCone.global (d.rep.gCap hd) hWhole)
      have hSmaller : oddHybridMeasure (oriented (gBoardToPos d') mir) d.isC < k := by
        rw [← hk, hMode, hDstG]
        simp [oddHybridMeasure, oriented_holes_h]
      have hWin := ih _ hSmaller dst d hj _ rfl hHit
      rw [← beq_iff_eq.mp hTurnEq]
      exact (oriented_bwin_h _ _ mir).mp hWin
    | extCert idx mir =>
      simp only [kind, checkPayload] at payload
      obtain ⟨e, hFound, hAll⟩ := (Option.any_eq_true _ _).mp payload
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hAll
      obtain ⟨⟨⟨hModeCompat, hTurnEq⟩, hExtFit⟩, hSame⟩ := hAll
      have hPosEq : n.rep.pos = oriented e.rep.pos mir :=
        (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos e.rep mir)
      have hExtCone : OddHybridCone e.isC e.rep.pos (oriented r mir) := by
        cases heC : e.isC with
        | true =>
          exact .col (oriented_cone_dest_h (Cone.base (oriented e.rep.pos mir)) (hPosEq ▸ sw))
        | false =>
          have hnG : n.isC = false := by
            rcases hModeCompat with h1 | h2
            · rw [heC] at h1; cases h1
            · exact h2
          have hEFit : e.rep.GFits := by
            rcases hExtFit with h1 | h2
            · rw [heC] at h1; cases h1
            · exact h2
          have hNFit := nodeFits ok row hnG
          have hBaseEq : n.rep.gBoard hNFit = orientG (e.rep.gBoard hEFit) mir := by
            apply gBoardToPos_inj
            rw [n.rep.gBoard_pos hNFit, orientG_pos, e.rep.gBoard_pos hEFit, hPosEq]
          obtain ⟨d, gc, rfl⟩ := (hnG ▸ path).globalPath (n.rep.gCap hNFit)
          rw [← n.rep.gBoard_eq_posToGBoard hNFit, hBaseEq] at gc
          have hWhole := gMirror_source gc
          rw [e.rep.gBoard_eq_posToGBoard hEFit] at hWhole
          exact orientG_pos d mir ▸ OddHybridCone.global (e.rep.gCap hEFit) hWhole
      have hWin := ext idx e hFound (oriented r mir) hExtCone
      rw [beq_iff_eq.mp hTurnEq]
      exact (oriented_bwin_h _ _ mir).mp hWin
    | blackStep c edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨hTurn, hLive⟩, hFree⟩, hEdgesOk⟩ := payload
      have hLegal : Free r c := (free_cone sw c).mpr ((oddFreeP_iff _ _).mp hFree)
      rw [hTurn]
      apply BWin.black (live_cone sw ((oddLiveCheck_iff _).mp hLive)) c hLegal
      simpa only [hTurn, Bool.not_false] using child c edges hEdgesOk hLegal
    | whiteStep edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, allCols_iff] at payload
      obtain ⟨⟨hTurn, hLive⟩, hAllCols⟩ := payload
      rw [hTurn]
      apply BWin.white (live_cone sw ((oddLiveCheck_iff _).mp hLive))
      intro c hLegal
      have hFree : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr ((free_cone sw c).mp hLegal)
      have hPassed := hAllCols c
      simp only [whiteColumn, hFree, ↓reduceIte] at hPassed
      simpa only [hTurn, Bool.not_true] using child c _ hPassed hLegal

/-- Unified Hybrid G+C Soundness Theorem for any node `i` in `OddHybridFile`. -/
theorem OddHybridFile.soundNode {f : OddHybridFile} (ok : f.check = true)
    (ext : ExtOddHybridCertsSound f.extCerts) {i : Nat} {n : OddHybridNode}
    (row : f.nodes.lookup i = some n) {r : Pos} (path : OddHybridCone n.isC n.rep.pos r) :
    BWin n.whiteTurn r :=
  winAt ok ext _ i n row r rfl path

/-- C-mode projection of `OddHybridFile.soundNode`. -/
theorem OddHybridFile.soundC {f : OddHybridFile} (ok : f.check = true)
    (ext : ExtOddHybridCertsSound f.extCerts) {i : Nat} {n : OddHybridNode}
    (row : f.nodes.lookup i = some n) (mode : n.isC = true)
    {r : Pos} (path : Cone n.rep.pos r) : BWin n.whiteTurn r :=
  soundNode ok ext row (mode ▸ OddHybridCone.col path)

/-- G-mode projection of `OddHybridFile.soundNode`. -/
theorem OddHybridFile.soundG {f : OddHybridFile} (ok : f.check = true)
    (ext : ExtOddHybridCertsSound f.extCerts) {i : Nat} {n : OddHybridNode}
    (row : f.nodes.lookup i = some n) (mode : n.isC = false) :
    ∀ d, GCone (n.rep.gBoard (nodeFits ok row mode)) d → BWin n.whiteTurn (gBoardToPos d) := by
  intro d path
  rw [n.rep.gBoard_eq_posToGBoard (nodeFits ok row mode)] at path
  exact soundNode ok ext row (mode ▸ OddHybridCone.global (n.rep.gCap (nodeFits ok row mode)) path)

-- ============================================================================
-- 7. Kernel-Verified Hybrid Pilot Tests (`decide +kernel`)
-- ============================================================================

namespace OddHybridPilot

/-
  Pilot exercising ALL Hybrid G+C features via `decide +kernel`:
  - G → G direct edge (`vr = 0`)
  - G → C repaired (stretched) edge with mirror + non-empty `cMarks` (`vr = 1`)
  - C → G `castCToG` via `strictCToGGateCheck` with non-empty `gCuts = [6]`
  - `.gSingleton` G-leaf (height 7, zero clear G-cuts)
  - `.gPureAir` G-leaf (height 9, only pure-air clear G-cuts `r ∈ {5, 6}`)
  - `.gChain` G-leaf (height 11, stone clear G-cut run collapsed into 1 chart!)
  - `extCert` importing both a G-mode external cert and a C-mode external cert (mirrored!)
-/

-- Height 9 tower: 3 Black stones in col 0 (`⟨3, 7⟩`), empty cols 1..5.
-- In G-mode at `h = 9`, `s = len[0] + 3 = 6` IS clear (`3 + 2 < 6` and `6 + 2 < 9`),
-- while `s + 1 = 7` is NOT clear (`7 + 2 = 9`), so `variantsG` has 2 variants:
--   `vr = 0`: direct move `⟨9, col 0 = ⟨4, 15⟩⟩` -> G-node `blackFour` (node 1)
--   `vr = 1`: repaired move `⟨11, col 0 = ⟨4, 15⟩⟩` -> C-node `mirrorOddRep (tower 4)`
--             via `mirrored = true` and pure-air SW `cMarks = [[2,2,2,2,2,6]]` (node 2)!
private def tower (h stones : Nat) : OddRep :=
  ⟨h, six ⟨stones, lowBits stones⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩⟩

private def airMirTower4 : Rank := six 6 2 2 2 2 2

-- Frozen G-leaf (height 7, zero clear G-cuts -> `.gSingleton`):
private def leafSing : OddRep :=
  ⟨7, six ⟨4, 10⟩ ⟨7, 53⟩ ⟨7, 53⟩ ⟨7, 42⟩ ⟨7, 74⟩ ⟨7, 85⟩⟩

private def specC0 : OddCertSpec :=
  { kind := .multiCap, cstar := 0, pairs := [], dcol := 0, allowTiming := false }

-- Pure-Air G-leaf (height 9, max_len = 2, clear G-cuts `r ∈ {5, 6}` are pure air -> `.gPureAir`):
-- Also tested via C → G `castCToG` (node 5 at height 11 is a C-node that casts to G-node 4 at height 9 via `gCuts = [6]`)!
private def leafAir9 : OddRep :=
  ⟨9, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def leafAir11 : OddRep :=
  ⟨11, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def specAir : OddCertSpec :=
  { kind := .multiCap, cstar := 3, pairs := [(0, 1), (2, 5)], dcol := 0, allowTiming := false }

-- Stone G-Chain leaf (height 11, rows 0..7 alternate with no-4 pattern, rows 8..10 give static odd0 threat at row 9):
-- col 0 = len 8 (`W,B`*4 = 170), cols 1..5 = len 11 with `(1,9)=(2,9)=(3,9)=B` and row 8 = `(_, B, B, W, W, B)`!
-- Clear G-cuts on `leafGChain`: `r = 3, 4, 5` (one contiguous run -> `gStoneRunStarts = [3]`)!
private def leafGChain : OddRep :=
  ⟨11, six ⟨8, 170⟩ ⟨11, 853⟩ ⟨11, 853⟩ ⟨11, 682⟩ ⟨11, 1194⟩ ⟨11, 1365⟩⟩

private def hybridPilotFile : OddHybridFile :=
  ⟨7,
    .fork
      (.fork
        (.fork
          -- 0: G-node BTM, G→G (vr=0) and G→C mirrored with cMarks (vr=1)
          (.single ⟨tower 9 3, false, false, .blackStep 0 [
            ⟨0, 0, 1, false, [], []⟩,
            ⟨0, 1, 2, true, [airMirTower4], []⟩]⟩)
          -- 1: G-node WTM `blackFour`
          (.single ⟨tower 9 4, false, true, .blackFour⟩))
        (.fork
          -- 2: C-node WTM `blackFour` (mirrored)
          (.single ⟨mirrorOddRep (tower 9 4), true, true, .blackFour⟩)
          -- 3: G-node WTM `.gSingleton`
          (.single ⟨leafSing, false, true, .oddLeaf (.gSingleton specC0)⟩)))
      (.fork
        (.fork
          -- 4: G-node WTM `.gPureAir` (height 9)
          (.single ⟨leafAir9, false, true, .oddLeaf (.gPureAir specAir)⟩)
          -- 5: C-node WTM `castCToG` -> node 4 via `gCuts = [6]`!
          (.single ⟨leafAir11, true, true, .castCToG 4 false [6]⟩))
        -- 6: G-node WTM `.gChain` (height 11, stone clear cut run `[3]`!)
        (.single ⟨leafGChain, false, true, .oddLeaf (.gChain false [specC0])⟩)),
    #[]⟩

private theorem hybrid_block0 : hybridPilotFile.checkBlock 0 4 = true := by decide +kernel
private theorem hybrid_block1 : hybridPilotFile.checkBlock 4 3 = true := by decide +kernel

theorem hybrid_pilot_checked : hybridPilotFile.check = true :=
  OddHybridFile.checkOfBlocks [4, 3] (by decide +kernel)
    ⟨hybrid_block0, hybrid_block1, trivial⟩

theorem hybrid_pilot_tower_gwin :
    ∀ d, GCone ((tower 9 3).gBoard (OddHybridFile.nodeFits hybrid_pilot_checked (i := 0) rfl rfl)) d →
      BWin false (gBoardToPos d) :=
  hybridPilotFile.soundG hybrid_pilot_checked extOddHybridCertsSound_empty (i := 0) rfl rfl

theorem hybrid_pilot_castCToG_cwin : ∀ r, Cone leafAir11.pos r → BWin true r :=
  fun _ path => hybridPilotFile.soundC hybrid_pilot_checked extOddHybridCertsSound_empty (i := 5) rfl rfl path

theorem hybrid_pilot_gChain_gwin :
    ∀ d, GCone (leafGChain.gBoard (OddHybridFile.nodeFits hybrid_pilot_checked (i := 6) rfl rfl)) d →
      BWin true (gBoardToPos d) :=
  hybridPilotFile.soundG hybrid_pilot_checked extOddHybridCertsSound_empty (i := 6) rfl rfl

-- External cert stitching pilot: imports node 0 (G-mode) AND node 5 (C-mode) mirrored!
private def extStitchFile : OddHybridFile :=
  ⟨2,
    .fork
      (.single ⟨mirrorOddRep (tower 9 3), false, false, .extCert 0 true⟩)
      (.single ⟨mirrorOddRep leafAir11, true, true, .extCert 1 true⟩),
    #[⟨false, false, tower 9 3⟩, ⟨true, true, leafAir11⟩]⟩

private theorem extStitch_checked : extStitchFile.check = true := by decide +kernel

private theorem extStitch_ext_sound : ExtOddHybridCertsSound extStitchFile.extCerts := by
  intro i e h r path
  match i with
  | 0 =>
    have he : ⟨false, false, tower 9 3⟩ = e := by simpa [extStitchFile] using h
    subst he
    exact hybridPilotFile.soundNode hybrid_pilot_checked extOddHybridCertsSound_empty (i := 0) rfl path
  | 1 =>
    have he : ⟨true, true, leafAir11⟩ = e := by simpa [extStitchFile] using h
    subst he
    exact hybridPilotFile.soundNode hybrid_pilot_checked extOddHybridCertsSound_empty (i := 5) rfl path
  | _ + 2 => simp [extStitchFile] at h

theorem hybrid_ext_g_mirrored_win :
    ∀ d, GCone ((mirrorOddRep (tower 9 3)).gBoard (OddHybridFile.nodeFits extStitch_checked (i := 0) rfl rfl)) d →
      BWin false (gBoardToPos d) :=
  extStitchFile.soundG extStitch_checked extStitch_ext_sound (i := 0) rfl rfl

theorem hybrid_ext_c_mirrored_win : ∀ r, Cone (mirrorOddRep leafAir11).pos r → BWin true r :=
  fun _ path => extStitchFile.soundC extStitch_checked extStitch_ext_sound (i := 1) rfl rfl path

end OddHybridPilot

end C4W6OddWin

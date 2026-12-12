/-
  OddShadow.lean
  Semantic soundness for Odd-Height Shadow Projection (`OddShadow` & `OddShadowFinite`):
  - `Fits H k s t`: real board heights `t` matching projected stacks `s` below odd
    ceilings `k`, with paired `(White, Black)` overflow above full odd ceilings.
  - Ultra-fast bitmask-accelerated `guardColsP` (using `maskFour` + `baseHullMask`)
    proven 100% sound for BOTH infinite odd heights (`B = D + 1`, odd `D ≥ max k`)
    and exact finite odd height (`B = H`).
  - General `RowOK` + `table_sound` supporting 1-ply (`terminal`, `ext`, `leaf`, `white`,
    `black`) AND 2-ply compressed WTM (`white2`) shadow graphs with external dependencies.
  - Paired-overflow bridge (`fits_of_paired_overflow`, `airExtend_as_shadow`) connecting
    real boards and `airExtendPos` into `prefixPos H t (shadowPaint s)`.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddShadowResume
import FiniteBWin

namespace C4W6OddWin.Shadow

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)
open C4W6OddWin

-- ============================================================================
-- 1. Projected Stacks, `Fits`, and Ordinary Plays
-- ============================================================================

abbrev Stacks := Col → List Bool

def height (s : Stacks) : Rank := fun c => (s c).length

def drop (s : Stacks) (c : Col) (white : Bool) : Stacks :=
  fun j => if j = c then s j ++ [!white] else s j

structure Fits (H : Nat) (k : Rank) (s : Stacks) (t : Rank) : Prop where
  small : ∀ c, (s c).length ≤ k c
  base : ∀ c, (s c).length ≤ t c
  bound : ∀ c, t c ≤ H
  extra : ∀ c, (s c).length < t c → (s c).length = k c ∧ t c % 2 = 1

theorem ordinary {H k s t} (fit : Fits H k s t) {c} (hc : (s c).length < k c) :
    t c = (s c).length := by
  by_cases e : t c = (s c).length
  · exact e
  have h := (fit.extra c (by have := fit.base c; omega)).1
  omega

theorem dropped {H k s t} (fit : Fits H k s t) {c} (hc : (s c).length < k c)
    (cap : k c ≤ H) (w : Bool) : Fits H k (drop s c w) (bump t c) := by
  have atC := ordinary fit hc
  constructor
  · intro j; by_cases e : j = c
    · subst j; simp [drop]; omega
    · simpa [drop, e] using fit.small j
  · intro j; by_cases e : j = c
    · subst j; simp [drop, bump, atC]
    · simpa [drop, bump, e] using fit.base j
  · intro j; by_cases e : j = c
    · subst j; simp [bump]; omega
    · simpa [bump, e] using fit.bound j
  · intro j; by_cases e : j = c
    · subst j; simp [drop, bump, atC]
    · simpa [drop, bump, e] using fit.extra j

theorem ordinary_play {H k s t} (fit : Fits H k s t) {c} (hc : (s c).length < k c)
    (w : Bool) :
    play (prefixPos H t (shadowPaint s)) c w =
      prefixPos H (bump t c) (shadowPaint (drop s c w)) := by
  have atC := ordinary fit hc
  have eq : prefixPos H t (shadowPaint s) = prefixPos H t (shadowPaint (drop s c w)) := by
    apply prefix_congr
    intro j y below
    by_cases e : j = c
    · subst j
      have low : y < (s c).length := atC ▸ below
      simp [drop, shadowPaint, low, show y < (s c).length + 1 by omega, List.getElem_append_left]
    · simp [shadowPaint, drop, e]
  rw [eq]
  apply prefix_play
  simp [drop, shadowPaint, atC, List.getElem_append_right]

/-- `colsToPos H real` equals `prefixPos H (fun c => (real c).length) (shadowPaint base)`
    whenever `real` agrees with `base` on the prefix and alternates `(W, B)` above `base`. -/
theorem colsToPos_eq_shadowPrefix {H : Nat} {k : Rank} {base real : Stacks}
    (hSmall : ∀ c, (base c).length ≤ k c)
    (hBound : ∀ c, (real c).length ≤ H)
    (hPrefLen : ∀ c, (base c).length ≤ (real c).length)
    (hPrefVal : ∀ c y (hy : y < (base c).length),
        (real c)[y]'(Nat.lt_of_lt_of_le hy (hPrefLen c)) = (base c)[y]'hy)
    (hOver : ∀ c, (base c).length < (real c).length →
      (base c).length = k c ∧ ((real c).length - (base c).length) % 2 = 0 ∧
      ∀ y (hy : y < (real c).length), (base c).length ≤ y →
        (real c)[y]'hy = decide (y % 2 = 0))
    (hOddK : ∀ c, k c % 2 = 1) :
    Fits H k base (fun c => (real c).length) ∧
    colsToPos H real = prefixPos H (fun c => (real c).length) (shadowPaint base) := by
  refine ⟨⟨hSmall, hPrefLen, hBound, fun c hlt => ?_⟩, ?_⟩
  · obtain ⟨hEqK, hEv, _⟩ := hOver c hlt
    have hk := hOddK c
    exact ⟨hEqK, by omega⟩
  · refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
    cases r with
    | zero => rfl
    | succ y =>
      simp only [colsToPos, colsToAxis, prefixPos, prefixAxis]
      by_cases hy : y < (real c).length
      · simp only [hy, ↓reduceDIte, ↓reduceIte]
        congr 1
        unfold shadowPaint
        by_cases hb : y < (base c).length
        · simp only [hb, ↓reduceDIte]
          rw [hPrefVal c y hb]
        · simp only [hb, ↓reduceDIte]
          have hlt : (base c).length < (real c).length := by omega
          have hcol := (hOver c hlt).2.2 y hy (by omega)
          rw [hcol]
          by_cases hp : y % 2 = 0
          · simp [hp]
          · have hp1 : y % 2 = 1 := by omega
            simp [hp1]
      · simp [hy]

/-- Special case: zero overflow (`real = base`) + `airExtendPos`. -/
theorem airExtend_eq_shadowPrefix {p : OddRep} {k : Rank}
    (hSmall : ∀ c, (p.cols c).len ≤ k c) (hCap : ∀ c, k c ≤ p.h) (j : Nat) :
    Fits (p.h + 2 * j) k p.colsList (fun c => (p.colsList c).length) ∧
    airExtendPos p.pos j = prefixPos (p.h + 2 * j) (fun c => (p.colsList c).length) (shadowPaint p.colsList) := by
  have hLen (c : Col) : (p.colsList c).length = (p.cols c).len := by simp [OddRep.colsList]
  refine ⟨⟨fun c => by rw [hLen]; exact hSmall c,
           fun _ => Nat.le_refl _,
           fun c => by rw [hLen]; have := hSmall c; have := hCap c; omega,
           fun _ h => by omega⟩, ?_⟩
  rw [p.pos_eq_colsToPos]
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    simp only [airExtendPos, colsToPos, colsToAxis, prefixPos, prefixAxis]
    by_cases hy : y < (p.colsList c).length
    · simp [hy, shadowPaint]
    · simp [hy]

-- ============================================================================
-- 2. White Hull & Ultra-Fast Bitmask `guardColsP` (Infinite & Exact Finite)
-- ============================================================================

/-- White cells possible before Black's reply, with one optional ordinary White move. -/
def hull (k : Rank) (s : Stacks) (move : Option Col) (c : Col) (y : Nat) : Bool :=
  cellIsWhite s c y ||
  decide ((s c).length = k c ∧ (s c).length ≤ y ∧ y % 2 = 1) ||
  (move == some c && decide (y = (s c).length ∧ (s c).length < k c))

/-- For odd `D ≥ max k`, an infinite White 4-in-a-row in `hull` exists iff one exists
    strictly below `D + 1` (so checking `D + 1` bits suffices for ALL odd heights!). -/
theorem hull_four_bounded_of_inf {D : Nat} {k : Rank} {s : Stacks} {m : Option Col}
    (hOddD : D % 2 = 1) (hBounds : ∀ c, (s c).length ≤ k c ∧ k c ≤ D)
    (hFour : hasFourProp (fun c y => hull k s m c y = true)) :
    hasFourProp (fun c y => y < D + 1 ∧ hull k s m c y = true) := by
  rw [hasFour_window] at hFour ⊢
  obtain ⟨w, hw⟩ := hFour
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  have even_lt (c : Col) (z : Nat) (hz : hull k s m c z = true) (hEv : z % 2 = 0) : z < D := by
    obtain ⟨h1, h2⟩ := hBounds c
    unfold hull at hz
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
    rcases hz with (hw0 | ⟨_, _, hOdd⟩) | ⟨_, rfl, hlt⟩
    · have := cellIsWhite_lt hw0; omega
    · omega
    · omega
  cases a with
  | hz c0 =>
    by_cases hy : y < D + 1
    · refine ⟨(Line.hz c0).win y, fun i => ⟨?_, hw i⟩⟩
      have hdy : (Line.hz c0).dy i = 0 := by rfl
      simp only [Encoding.win_row, hdy, Nat.add_zero]
      exact hy
    · refine ⟨(Line.hz c0).win D, fun i => ?_⟩
      have hdy : (Line.hz c0).dy i = 0 := by rfl
      simp only [Encoding.win_col, Encoding.win_row, hdy, Nat.add_zero]
      refine ⟨by omega, ?_⟩
      have hi := hw i
      simp only [Encoding.win_col, Encoding.win_row, hdy, Nat.add_zero] at hi
      obtain ⟨h1, h2⟩ := hBounds ((Line.hz c0).col i)
      unfold hull at hi ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi ⊢
      rcases hi with (hw0 | ⟨hFull, _, _⟩) | ⟨_, heq, hlt⟩
      · have := cellIsWhite_lt hw0; omega
      · left; right; exact ⟨hFull, by omega, hOddD⟩
      · omega
  | v c0 =>
    have hdy3 (i : Fin 4) : (Line.v c0).dy i ≤ 3 := by change i.val ≤ 3; omega
    have h2 : hull k s m ((Line.v c0).col 2) (y + 2) = true := hw 2
    have h3 : hull k s m ((Line.v c0).col 3) (y + 3) = true := hw 3
    have hy3 : y + 3 < D + 1 := by
      by_cases hev : (y + 2) % 2 = 0
      · have := even_lt _ _ h2 hev; omega
      · have := even_lt _ _ h3 (by omega); omega
    refine ⟨(Line.v c0).win y, fun i => ⟨?_, hw i⟩⟩
    simp only [Encoding.win_row]; have := hdy3 i; omega
  | up c0 =>
    have hdy3 (i : Fin 4) : (Line.up c0).dy i ≤ 3 := by change i.val ≤ 3; omega
    have h2 : hull k s m ((Line.up c0).col 2) (y + 2) = true := hw 2
    have h3 : hull k s m ((Line.up c0).col 3) (y + 3) = true := hw 3
    have hy3 : y + 3 < D + 1 := by
      by_cases hev : (y + 2) % 2 = 0
      · have := even_lt _ _ h2 hev; omega
      · have := even_lt _ _ h3 (by omega); omega
    refine ⟨(Line.up c0).win y, fun i => ⟨?_, hw i⟩⟩
    simp only [Encoding.win_row]; have := hdy3 i; omega
  | dn c0 =>
    have hdy3 (i : Fin 4) : (Line.dn c0).dy i ≤ 3 := by change 3 - i.val ≤ 3; omega
    have h0 : hull k s m ((Line.dn c0).col 0) (y + 3) = true := hw 0
    have h1 : hull k s m ((Line.dn c0).col 1) (y + 2) = true := hw 1
    have hy3 : y + 3 < D + 1 := by
      by_cases hev : (y + 2) % 2 = 0
      · have := even_lt _ _ h1 hev; omega
      · have := even_lt _ _ h0 (by omega); omega
    refine ⟨(Line.dn c0).win y, fun i => ⟨?_, hw i⟩⟩
    simp only [Encoding.win_row]; have := hdy3 i; omega

/-- Bitmask of `hull k p.colsList none` restricted to `0 ≤ y < B`. -/
def baseHullMask (B : Nat) (k : Rank) (p : OddRep) (c : Col) : Nat :=
  oddRepWhiteMask p c |||
  if (p.cols c).len == k c then bandBits (k c) B &&& oddBits B else 0

theorem baseHullMask_bit {B : Nat} {k : Rank} {p : OddRep}
    (hFit : ∀ c, (p.cols c).len ≤ k c ∧ k c ≤ B) (c : Col) (y : Nat) :
    (baseHullMask B k p c).testBit y = (decide (y < B) && hull k p.colsList none c y) := by
  obtain ⟨h1, h2⟩ := hFit c
  unfold baseHullMask hull
  simp only [Nat.testBit_or, ← cellIsWhite_colsList, OddRep.colsList, List.length_ofFn]
  change ((cellIsWhite p.colsList c y) ||
    (if (p.cols c).len == k c then bandBits (k c) B &&& oddBits B else 0).testBit y) =
    (decide (y < B) &&
      (cellIsWhite p.colsList c y || decide ((p.cols c).len = k c ∧ (p.cols c).len ≤ y ∧ y % 2 = 1) || false))
  simp only [Bool.or_false]
  by_cases hw : cellIsWhite p.colsList c y = true
  · have hlt : y < B := by have := cellIsWhite_lt hw; simp only [OddRep.colsList, List.length_ofFn] at this; omega
    simp [hw, hlt]
  · have hwf : cellIsWhite p.colsList c y = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_or]
    by_cases hfull : (p.cols c).len = k c
    · simp only [hfull, beq_self_eq_true, ↓reduceIte, Nat.testBit_and, bandBits_bit, oddBits_bit,
        true_and]
      by_cases hy1 : k c ≤ y <;> by_cases hy2 : y < B <;> by_cases hy3 : y % 2 = 1 <;>
        simp [hy1, hy2, hy3]
    · have hne : ((p.cols c).len == k c) = false := beq_eq_false_iff_ne.mpr hfull
      simp [hne, hfull]

/-- Fast bitmask White-guard check across all 6 White responses (works for BOTH
    infinite mode `B = D + 1` with odd `D ≥ max k` AND finite mode `B = H`). -/
def guardColsP (B : Nat) (k : Rank) (p : OddRep) : Bool :=
  let base := six (baseHullMask B k p 0) (baseHullMask B k p 1) (baseHullMask B k p 2)
                  (baseHullMask B k p 3) (baseHullMask B k p 4) (baseHullMask B k p 5)
  !maskFour base &&
  allCols fun c =>
    if (p.cols c).len < k c then !maskFour (addBit base c (p.cols c).len)
    else true

theorem guardColsP_sound_bounded {B : Nat} {k : Rank} {p : OddRep}
    (hFit : ∀ c, (p.cols c).len ≤ k c ∧ k c ≤ B)
    (hOk : guardColsP B k p = true) (c : Col) :
    ¬ hasFourProp (fun j y => y < B ∧ hull k p.colsList (some c) j y = true) := by
  unfold guardColsP at hOk
  simp only [six_eta, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at hOk
  obtain ⟨hBaseF, hAll⟩ := hOk
  have hC := hAll c
  by_cases hlt : (p.cols c).len < k c
  · simp only [hlt, ↓reduceIte] at hC
    intro h4
    have hM : maskFour (addBit (baseHullMask B k p) c (p.cols c).len) = true := by
      rw [maskFour_spec, hasFour_window]
      rw [hasFour_window] at h4
      obtain ⟨w, hw⟩ := h4
      refine ⟨w, fun i => ?_⟩
      obtain ⟨hyB, hH⟩ := hw i
      rw [addBit_bit, baseHullMask_bit hFit (w.col i) (w.row i)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      unfold hull at hH ⊢
      simp only [OddRep.colsList, List.length_ofFn, Bool.or_eq_true, Bool.and_eq_true,
        Option.some.injEq, beq_iff_eq, decide_eq_true_eq] at hH ⊢
      rcases hH with hCore | ⟨hEq, hRow, _⟩
      · exact Or.inl ⟨hyB, Or.inl hCore⟩
      · exact Or.inr ⟨hEq.symm, hEq ▸ hRow⟩
    rw [hM] at hC; cases hC
  · intro h4
    have hM : maskFour (baseHullMask B k p) = true := by
      rw [maskFour_spec, hasFour_window]
      rw [hasFour_window] at h4
      obtain ⟨w, hw⟩ := h4
      refine ⟨w, fun i => ?_⟩
      obtain ⟨hyB, hH⟩ := hw i
      rw [baseHullMask_bit hFit (w.col i) (w.row i)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      unfold hull at hH ⊢
      simp only [OddRep.colsList, List.length_ofFn, Bool.or_eq_true, Bool.and_eq_true,
        Option.some.injEq, beq_iff_eq, decide_eq_true_eq] at hH ⊢
      rcases hH with hCore | ⟨hEq, _, hlt'⟩
      · exact ⟨hyB, Or.inl hCore⟩
      · subst hEq; exact False.elim (hlt hlt')
    rw [hM] at hBaseF; cases hBaseF

theorem guardColsP_sound_inf {D H : Nat} {k : Rank} {p : OddRep}
    (hOddD : D % 2 = 1) (hFit : ∀ c, (p.cols c).len ≤ k c ∧ k c ≤ D)
    (hOk : guardColsP (D + 1) k p = true) (c : Col) :
    ¬ hasFourProp (fun j y => y < H ∧ hull k p.colsList (some c) j y = true) := by
  intro h4
  have hInf : hasFourProp (fun j y => hull k p.colsList (some c) j y = true) := by
    rw [hasFour_window] at h4 ⊢
    obtain ⟨w, hw⟩ := h4
    exact ⟨w, fun i => (hw i).2⟩
  have hBnd := hull_four_bounded_of_inf hOddD
    (fun j => by simp only [OddRep.colsList, List.length_ofFn]; exact hFit j) hInf
  exact guardColsP_sound_bounded (fun j => ⟨(hFit j).1, by have := (hFit j).2; omega⟩) hOk c hBnd

private theorem in_hull {H k s t} (fit : Fits H k s t) {c y} (lt : y < t c)
    (white : shadowPaint s c y = true) (m : Option Col) : hull k s m c y = true := by
  by_cases low : y < (s c).length
  · have w : (s c)[y]'low = false := by simpa [shadowPaint, low] using white
    simp [hull, (cellIsWhite_iff _ _ _).mpr ⟨low, w⟩]
  · have full := (fit.extra c (by omega)).1
    have par : y % 2 = 1 := by simpa [shadowPaint, low] using white
    simp [hull, full, show k c ≤ y by omega, par]

private theorem noWhiteStep {H k s t c} (fit : Fits H k s t) (oddK : k c % 2 = 1)
    (safe : ¬ hasFourProp (fun j y => y < H ∧ hull k s (some c) j y = true)) :
    ¬ Four (play (prefixPos H t (shadowPaint s)) c true) true := by
  intro four
  apply safe
  apply (hasFour_window _).mpr
  obtain ⟨w, cells⟩ := (four_window _ _).mp four
  refine ⟨w, fun i => ?_⟩
  obtain ⟨hltH, v⟩ := cells i
  refine ⟨hltH, ?_⟩
  by_cases atCol : w.col i = c
  · rw [atCol] at v ⊢
    by_cases atTop : w.row i = t c
    · rw [atTop]
      by_cases room : (s c).length < k c
      · simp [hull, ordinary fit room, room]
      · have full : (s c).length = k c := by have := fit.small c; omega
        have par : t c % 2 = 1 := by
          by_cases more : (s c).length < t c
          · exact (fit.extra c more).2
          · have := fit.base c; omega
        have kt : k c ≤ t c := full ▸ fit.base c
        simp [hull, full, par, kt]
    · simp [play, putAxis, prefixPos, prefixAxis, atTop] at v
      split at v <;> simp_all only [Cell.stone.injEq, reduceCtorEq]
      exact in_hull fit (by assumption) (by assumption) _
  · simp [play, atCol, prefixPos, prefixAxis] at v
    split at v <;> simp_all only [Cell.stone.injEq, reduceCtorEq]
    exact in_hull fit (by assumption) (by assumption) _

-- ============================================================================
-- 3. General Shadow Graph Soundness (`RowOK` & `table_sound`, 1-Ply + 2-Ply + Ext)
-- ============================================================================

def VBlack (s : Stacks) : Prop := hasFourProp (fun c y => cellIsBlack s c y = true)

private theorem vblack_implies_four {H : Nat} {k : Rank} {s : Stacks} {t : Rank}
    (fit : Fits H k s t) (four : VBlack s) :
    Four (prefixPos H t (shadowPaint s)) false := by
  apply (four_prefix fit.bound _ _).mpr
  obtain ⟨line, cells⟩ := (hasFour_window _).mp four
  refine ⟨line, fun i => ?_⟩
  obtain ⟨lo, col⟩ := (cellIsBlack_iff _ _ _).mp (cells i)
  exact ⟨Nat.lt_of_lt_of_le lo (fit.base _), by simp [shadowPaint, lo, col]⟩

private theorem leaf_implies_bwin {H : Nat} {k : Rank} {s : Stacks} {t : Rank}
    (oddK : ∀ c, k c % 2 = 1) (fit : Fits H k s t)
    {spec : OddCertSpec} (checked : oddPairLeafCheck H s spec = true)
    (regular : spec.kind ≠ .multiCap → (s spec.dcol).length < k spec.dcol ∨ k spec.dcol = H)
    (nw : ¬ Four (prefixPos H t (shadowPaint s)) true) :
    BWin true (prefixPos H t (shadowPaint s)) := by
  apply oddPairLeaf_shadow_resume fit.base fit.bound _ nw checked
  intro c more
  obtain ⟨full, par⟩ := fit.extra c more
  refine ⟨full ▸ oddK c, par, ?_⟩
  intro hk eq; subst c
  rcases regular hk with hlt | hEqH
  · omega
  · have := fit.bound spec.dcol; omega

inductive RowOK (R Ext : Bool → Stacks → Prop) (H : Nat) (k : Rank) : Bool → Stacks → Prop where
  | terminal {w s} (four : VBlack s) : RowOK R Ext H k w s
  | ext {w s} (hExt : Ext w s) : RowOK R Ext H k w s
  | leaf {s} (spec : OddCertSpec) (checked : oddPairLeafCheck H s spec = true)
      (regular : spec.kind ≠ .multiCap → (s spec.dcol).length < k spec.dcol ∨ k spec.dcol = H) :
      RowOK R Ext H k true s
  | white {s} (move : ∃ c, (s c).length < k c)
      (safe : ∀ c, ¬ hasFourProp (fun j y => y < H ∧ hull k s (some c) j y = true))
      (edges : ∀ c, (s c).length < k c → R false (drop s c true)) : RowOK R Ext H k true s
  | black {s} (c : Col) (free : (s c).length < k c) (edge : R true (drop s c false)) :
      RowOK R Ext H k false s
  | white2 {s} (move : ∃ c, (s c).length < k c)
      (safe : ∀ c, ¬ hasFourProp (fun j y => y < H ∧ hull k s (some c) j y = true))
      (replies : ∀ c, (s c).length < k c →
        ∃ b : Col, ((drop s c true) b).length < k b ∧
          let s2 := drop (drop s c true) b false
          VBlack s2 ∨ Ext true s2 ∨
          (∃ spec, oddPairLeafCheck H s2 spec = true ∧
            (spec.kind ≠ .multiCap → (s2 spec.dcol).length < k spec.dcol ∨ k spec.dcol = H)) ∨
          R true s2) :
      RowOK R Ext H k true s

/-- Universal Soundness Theorem for Odd Shadow Projection (handles both infinite odd
    heights `H = h0 + 2*j` and exact finite height `H = h0`, 1-ply and 2-ply WTM rows,
    and external shadow dependencies via `extSound`). -/
theorem table_sound {R Ext : Bool → Stacks → Prop} {H : Nat} {k : Rank}
    (oddH : H % 2 = 1) (oddK : ∀ c, k c % 2 = 1)
    (within : ∀ c, k c ≤ H)
    (extSound : ∀ w s t, Ext w s → Fits H k s t →
      ¬ Four (prefixPos H t (shadowPaint s)) true → BWin w (prefixPos H t (shadowPaint s)))
    (rows : ∀ w s, R w s → RowOK R Ext H k w s) {w s t}
    (row : R w s) (fit : Fits H k s t)
    (noWhite : ¬ Four (prefixPos H t (shadowPaint s)) true) :
    BWin w (prefixPos H t (shadowPaint s)) := by
  let Claim (n : Nat) := ∀ w s t, holes (prefixPos H t (shadowPaint s)) = n →
    R w s → Fits H k s t → ¬ Four (prefixPos H t (shadowPaint s)) true →
    BWin w (prefixPos H t (shadowPaint s))
  have all (n : Nat) : Claim n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w s t size row fit nw
      by_cases hb : Four (prefixPos H t (shadowPaint s)) false
      · exact .terminal hb nw
      have localFree (c : Col) (f : (s c).length < k c) :
          Free (prefixPos H t (shadowPaint s)) c := by
        have := ordinary fit f; have := within c
        change t c + 1 ≤ H; omega
      have fullReply {s0 : Stacks} {t0 : Rank} (hR : R true s0) (fit0 : Fits H k s0 t0)
          (hSize : holes (prefixPos H t0 (shadowPaint s0)) = n)
          (safe0 : ∀ c, ¬ hasFourProp (fun j y => y < H ∧ hull k s0 (some c) j y = true))
          (c : Col) (legal : Free (prefixPos H t0 (shadowPaint s0)) c)
          (hNotLt : ¬ (s0 c).length < k c) :
          BWin false (play (prefixPos H t0 (shadowPaint s0)) c true) := by
        have nw1 := noWhiteStep fit0 (oddK c) (safe0 c)
        have less := holes_play legal true
        have full : (s0 c).length = k c := by have := fit0.small c; omega
        have base := fit0.base c
        have par : t0 c % 2 = 1 := by
          by_cases more : (s0 c).length < t0 c
          · exact (fit0.extra c more).2
          · have := oddK c; omega
        have lt : t0 c < H := by change t0 c + 1 ≤ H at legal; omega
        have stepW : play (prefixPos H t0 (shadowPaint s0)) c true =
            prefixPos H (bump t0 c) (shadowPaint s0) :=
          prefix_play (by simp [shadowPaint, show ¬ t0 c < (s0 c).length by omega, par])
        rw [stepW] at nw1 less ⊢
        by_cases won : Four (prefixPos H (bump t0 c) (shadowPaint s0)) false
        · exact .terminal won nw1
        have legalB : Free (prefixPos H (bump t0 c) (shadowPaint s0)) c := by
          change bump t0 c c + 1 ≤ H; simp [bump]; omega
        apply BWin.black ⟨won, nw1, c, legalB⟩ c legalB
        have stepB : play (prefixPos H (bump t0 c) (shadowPaint s0)) c false =
            prefixPos H (bump (bump t0 c) c) (shadowPaint s0) :=
          prefix_play (by simp [shadowPaint, bump, show ¬ t0 c + 1 < (s0 c).length by omega,
            show ¬ (t0 c + 1) % 2 = 1 by omega])
        have less2 := holes_play legalB false
        have nw2 := no_four_other_of_play (x := false) (c := c) nw1
        rw [stepB] at less2 nw2 ⊢
        apply ih _ (by omega) _ _ _ rfl hR _ nw2
        constructor
        · exact fit0.small
        · intro j; by_cases e : j = c
          · subst j; simp [bump]; omega
          · simpa [bump, e] using fit0.base j
        · intro j; by_cases e : j = c
          · subst j; simp [bump]; omega
          · simpa [bump, e] using fit0.bound j
        · intro j; by_cases e : j = c
          · subst j; intro _; exact ⟨full, by simp [bump]; omega⟩
          · simpa [bump, e] using fit0.extra j
      cases rows w s row with
      | terminal four =>
        exact BWin.terminal (vblack_implies_four fit four) nw
      | ext hExt =>
        exact extSound w s t hExt fit nw
      | leaf spec checked regular =>
        exact leaf_implies_bwin oddK fit checked regular nw
      | black c f next =>
        have legal := localFree c f
        apply BWin.black ⟨hb, nw, c, legal⟩ c legal
        have less := holes_play legal false
        have safe := no_four_other_of_play (x := false) (p := prefixPos H t (shadowPaint s)) (c := c) nw
        rw [ordinary_play fit f false] at less safe ⊢
        exact ih _ (by omega) _ _ _ rfl next (dropped fit f (within c) false) safe
      | white avail safe next =>
        obtain ⟨a, fa⟩ := avail
        apply BWin.white ⟨hb, nw, a, localFree a fa⟩
        intro c legal
        by_cases normal : (s c).length < k c
        · have nw1 := noWhiteStep fit (oddK c) (safe c)
          have less := holes_play legal true
          rw [ordinary_play fit normal true] at nw1 less ⊢
          exact ih _ (by omega) _ _ _ rfl (next c normal) (dropped fit normal (within c) true) nw1
        · exact fullReply row fit size safe c legal normal
      | white2 avail safe replies =>
        obtain ⟨a, fa⟩ := avail
        apply BWin.white ⟨hb, nw, a, localFree a fa⟩
        intro c legal
        by_cases normal : (s c).length < k c
        · have nw1 := noWhiteStep fit (oddK c) (safe c)
          have less1 := holes_play legal true
          rw [ordinary_play fit normal true] at nw1 less1 ⊢
          by_cases hB1 : Four (prefixPos H (bump t c) (shadowPaint (drop s c true))) false
          · exact .terminal hB1 nw1
          have fit1 := dropped fit normal (within c) true
          obtain ⟨b, hbLt, hRes⟩ := replies c normal
          have hAtB := ordinary fit1 hbLt
          have legalB : Free (prefixPos H (bump t c) (shadowPaint (drop s c true))) b := by
            have := within b; change bump t c b + 1 ≤ H; omega
          apply BWin.black ⟨hB1, nw1, b, legalB⟩ b legalB
          have less2 := holes_play legalB false
          have nw2 := no_four_other_of_play (x := false) (c := b) nw1
          rw [ordinary_play fit1 hbLt false] at less2 nw2 ⊢
          have fit2 := dropped fit1 hbLt (within b) false
          rcases hRes with hTerm | hExt | ⟨spec, hChk, hReg⟩ | hNext
          · exact BWin.terminal (vblack_implies_four fit2 hTerm) nw2
          · exact extSound true _ _ hExt fit2 nw2
          · exact leaf_implies_bwin oddK fit2 hChk hReg nw2
          · exact ih _ (by omega) _ _ _ rfl hNext fit2 nw2
        · exact fullReply row fit size safe c legal normal
  exact all _ _ _ _ rfl row fit noWhite

end C4W6OddWin.Shadow

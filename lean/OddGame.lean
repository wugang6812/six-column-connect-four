/-
  OddGame.lean
  Core game semantics for 6-column Connect Four First-Player (Black) Forced Win (`BWin`).

  Conventions (aligned with frozen Layer 0 `GapTransport.lean` and `MoveTransferBPrime.lean`):
  - In `SW.Pos`: `Cell.stone false` = Black (first player), `Cell.stone true` = White (second player).
  - Turn flag `whiteTurn : Bool`: `false` = Black to move (BTM), `true` = White to move (WTM).
  - In `cols : Fin 6 → List Bool` (and `GBoard` / `Board6` / C++ solver): `true` = Black, `false` = White.
-/

import GapTransport
import MoveTransferBPrime
import AirMonotonicity
import PairLeafEncoding
import GlobalStretch

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

-- ============================================================================
-- 1. First-Player (Black) Forced Win (`BWin`)
-- ============================================================================

/-- Black's forced win on physical position `p`:
    - `whiteTurn = false`: Black to move (exists a legal Black move winning)
    - `whiteTurn = true`: White to move (all legal White moves lead to Black winning)
    - `terminal`: Black has a 4-in-a-row (`Four p false`) and White does not (`¬ Four p true`). -/
inductive BWin : Bool → Pos → Prop where
  | terminal {p : Pos} {whiteTurn : Bool}
      (black : Four p false) (noWhite : ¬ Four p true) : BWin whiteTurn p
  | white {p : Pos} (live : Live p)
      (reply : ∀ c : Col, Free p c → BWin false (play p c true)) :
      BWin true p
  | black {p : Pos} (live : Live p) (c : Col) (free : Free p c)
      (child : BWin true (play p c false)) : BWin false p

theorem bwin_of_four_black {whiteTurn : Bool} {p : Pos}
    (black : Four p false) (noWhite : ¬ Four p true) : BWin whiteTurn p :=
  .terminal black noWhite

theorem bwin_of_all_replies {p : Pos} (live : Live p)
    (reply : ∀ c : Col, Free p c → BWin false (play p c true)) : BWin true p :=
  .white live reply

theorem bwin_of_move {p : Pos} (live : Live p) (c : Col) (free : Free p c)
    (child : BWin true (play p c false)) : BWin false p :=
  .black live c free child

theorem bwin_not_of_white_four {p : Pos} {t : Bool} (white : Four p true) :
    ¬ BWin t p := by
  intro win
  cases win with
  | terminal _ safe => exact safe white
  | white live _ => exact live.2.1 white
  | black live _ _ _ => exact live.2.1 white

theorem bwin_not_full_no_black_four {p : Pos} {t : Bool}
    (noBlack : ¬ Four p false) (full : ∀ c, ¬ Free p c) : ¬ BWin t p := by
  have noMove (live : Live p) : False := by
    obtain ⟨c, free⟩ := live.2.2
    exact full c free
  intro win
  cases win with
  | terminal black _ => exact noBlack black
  | white live _ => exact noMove live
  | black live _ _ _ => exact noMove live

-- ============================================================================
-- 2. Finite Table Soundness (Dual of `SW.finite_table_sound`)
-- ============================================================================

theorem finite_table_sound_bwin
    (W B : Pos → Prop)
    (wlive : ∀ p, W p → Live p)
    (blive : ∀ p, B p → Live p)
    (wedge : ∀ p, W p →
      BWin true p ∨ ∀ c, Free p c → B (play p c true))
    (bedge : ∀ p, B p → ∃ c, Free p c ∧
      ((Four (play p c false) false ∧ ¬ Four (play p c false) true) ∨
        W (play p c false))) :
    (∀ p, W p → BWin true p) ∧ (∀ p, B p → BWin false p) := by
  let M (n : Nat) := ∀ p : Pos, holes p = n →
    (W p → BWin true p) ∧ (B p → BWin false p)
  have step : ∀ n, (∀ m, m < n → M m) → M n := by
    intro n ih p hn
    constructor
    · intro wp
      rcases wedge p wp with leaf | edge
      · exact leaf
      · apply BWin.white (wlive p wp)
        intro c hc
        have dec := holes_play hc true
        exact (ih _ (by omega) (play p c true) rfl).2 (edge c hc)
    · intro bp
      obtain ⟨c, hc, win | next⟩ := bedge p bp
      · exact .black (blive p bp) c hc (.terminal win.1 win.2)
      · have dec := holes_play hc false
        exact .black (blive p bp) c hc
          ((ih _ (by omega) (play p c false) rfl).1 next)
  have all (n : Nat) : M n := Nat.strongRecOn n step
  exact ⟨fun p => (all (holes p) p rfl).1,
    fun p => (all (holes p) p rfl).2⟩

-- ============================================================================
-- 3. Window / Pattern Bridge & Prefix-Board Helpers
-- ============================================================================

theorem line_pattern (a : Line) : Pattern a.col a.dy := by
  cases a with
  | v c => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
  | hz c => exact .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩
  | up c => exact .inr ⟨fun _ => rfl, .inr (.inl fun _ => rfl)⟩
  | dn c => exact .inr ⟨fun _ => rfl, .inr (.inr fun _ => rfl)⟩

theorem pattern_line {cs off} (pat : Pattern cs off) :
    ∃ a : Line, cs = a.col ∧ off = a.dy := by
  rcases pat with ⟨cols, dy⟩ | ⟨cols, dy⟩
  · exact ⟨.v (cs 0), funext cols, funext dy⟩
  · have last := cols 3
    change (cs 3).val = (cs 0).val + 3 at last
    let c : Fin 3 := ⟨(cs 0).val, by have := (cs 3).isLt; omega⟩
    rcases dy with dy | dy | dy
    · exact ⟨.hz c, funext fun i => Fin.ext (cols i), funext dy⟩
    · exact ⟨.up c, funext fun i => Fin.ext (cols i), funext dy⟩
    · exact ⟨.dn c, funext fun i => Fin.ext (cols i), funext dy⟩

theorem four_window (p : Pos) (white : Bool) :
    Four p white ↔ ∃ w : Window4, ∀ i,
      w.row i < p.h ∧ (p.col (w.col i)).read (w.row i + 1) = .stone white := by
  constructor
  · rintro ⟨cs, off, base, pat, pos, cells⟩
    obtain ⟨a, rfl, rfl⟩ := pattern_line pat
    refine ⟨a.win (base - 1), fun i => ?_⟩
    have eq : base - 1 + a.dy i + 1 = base + a.dy i := by omega
    have ⟨cap, stone⟩ := cells i
    simp only [Encoding.win_col, Encoding.win_row, eq]
    exact ⟨by omega, stone⟩
  · rintro ⟨w, cells⟩
    obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
    refine ⟨a.col, a.dy, y + 1, line_pattern a, by omega, fun i => ?_⟩
    have ⟨cap, stone⟩ := cells i
    simp only [Encoding.win_col, Encoding.win_row] at cap stone
    rw [show y + 1 + a.dy i = y + a.dy i + 1 by omega]
    exact ⟨by omega, stone⟩

theorem hasFour_window (P : Col → Nat → Prop) :
    hasFourProp P ↔ ∃ w : Window4, ∀ i, P (w.col i) (w.row i) := by
  rw [Encoding.four_iff]
  constructor
  · rintro ⟨y, a, cells⟩
    exact ⟨a.win y, by simpa only [Encoding.win_col, Encoding.win_row] using cells⟩
  · rintro ⟨w, cells⟩
    obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
    exact ⟨y, a, by simpa only [Encoding.win_col, Encoding.win_row] using cells⟩

theorem window_injective (w : Window4) {i j : Fin 4}
    (hc : w.col i = w.col j) (hr : w.row i = w.row j) : i = j := by
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  have cols := congrArg Fin.val hc
  apply Fin.ext
  cases a <;> simp [Encoding.Line.win, Window4.col, Window4.row] at cols hr <;> omega

-- ============================================================================
-- 4. Horizontal Mirror Symmetry (`mirror_bwin`)
-- ============================================================================

def mirrorCol (c : Col) : Col := ⟨5 - c.val, by omega⟩

@[simp] theorem mirrorCol_invol (c : Col) : mirrorCol (mirrorCol c) = c := by
  apply Fin.ext
  change 5 - (5 - c.val) = c.val
  omega

def mirrorPos (p : Pos) : Pos := ⟨p.h, fun c => p.col (mirrorCol c)⟩

@[simp] theorem mirror_invol (p : Pos) : mirrorPos (mirrorPos p) = p := by
  refine Pos.ext rfl (funext fun c => ?_)
  simp [mirrorPos]

def mirrorRank (k : Rank) : Rank := fun c => k (mirrorCol c)

@[simp] theorem mirrorRank_invol (k : Rank) : mirrorRank (mirrorRank k) = k := by
  funext c
  simp [mirrorRank]

private def mirrorStart (c : Fin 3) : Fin 3 := ⟨2 - c.val, by omega⟩

private def mirrorLine : Line → Line
  | .v c => .v (mirrorCol c)
  | .hz c => .hz (mirrorStart c)
  | .up c => .dn (mirrorStart c)
  | .dn c => .up (mirrorStart c)

private def mirrorSlot (a : Line) (i : Fin 4) : Fin 4 :=
  match a with
  | .v _ => i
  | _ => ⟨3 - i.val, by omega⟩

private theorem mirror_window (a : Line) (y : Nat) (i : Fin 4) :
    mirrorCol (((mirrorLine a).win y).col i) = (a.win y).col (mirrorSlot a i) ∧
    ((mirrorLine a).win y).row i = (a.win y).row (mirrorSlot a i) := by
  cases a <;> constructor
  all_goals first
    | apply Fin.ext; change 5 - _ = _; dsimp [mirrorCol, mirrorLine, mirrorStart, mirrorSlot,
        Encoding.Line.win, Window4.col] <;> omega
    | dsimp [mirrorLine, mirrorStart, mirrorSlot, Encoding.Line.win, Window4.row] <;> omega

private theorem reflect_four {p : Pos} {x : Bool} (win : Four p x) : Four (mirrorPos p) x := by
  obtain ⟨w, cells⟩ := (four_window p x).mp win
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  apply (four_window _ _).mpr
  refine ⟨(mirrorLine a).win y, fun i => ?_⟩
  obtain ⟨col, row⟩ := mirror_window a y i
  simp only [mirrorPos, row, col]
  exact cells (mirrorSlot a i)

theorem mirror_four (p : Pos) (x : Bool) : Four (mirrorPos p) x ↔ Four p x :=
  ⟨fun h => by simpa only [mirror_invol] using reflect_four h, reflect_four⟩

theorem mirror_free (p : Pos) (c : Col) : Free (mirrorPos p) (mirrorCol c) ↔ Free p c := by
  simp [Free, mirrorPos]

theorem mirror_play (p : Pos) (c : Col) (x : Bool) :
    mirrorPos (play p c x) = play (mirrorPos p) (mirrorCol c) x := by
  refine Pos.ext rfl (funext fun j => ?_)
  have eq : mirrorCol j = c ↔ j = mirrorCol c := by
    constructor <;> intro eq <;> simpa only [mirrorCol_invol] using congrArg mirrorCol eq
  simp [play, mirrorPos, eq]

@[simp] private theorem mirror_dist (i j : Col) : dist (mirrorCol i) (mirrorCol j) = dist i j := by
  unfold dist mirrorCol
  dsimp
  omega

@[simp] private theorem mirror_need (i j : Col) : need (mirrorCol i) (mirrorCol j) = need i j := by
  have eq : (mirrorCol i).val = (mirrorCol j).val ↔ i.val = j.val := by
    change 5 - i.val = 5 - j.val ↔ _
    omega
  simp only [need, eq, mirror_dist]

private theorem reflect_allowed {p : Pos} {k : Rank} (ok : Allowed p k) :
    Allowed (mirrorPos p) (mirrorRank k) := by
  obtain ⟨u, bounds⟩ := ok
  refine ⟨mirrorRank u, fun c => bounds.band (mirrorCol c), ?_⟩
  intro i j near
  have sep := bounds.sep (mirrorCol i) (mirrorCol j) (by simpa only [mirror_dist] using near)
  simpa only [mirrorRank, mirror_need] using sep

theorem mirror_allowed (p : Pos) (k : Rank) :
    Allowed (mirrorPos p) (mirrorRank k) ↔ Allowed p k :=
  ⟨fun h => by simpa only [mirror_invol, mirrorRank_invol] using reflect_allowed h, reflect_allowed⟩

theorem mirror_stretch (p : Pos) (k : Rank) :
    mirrorPos (stretch p k) = stretch (mirrorPos p) (mirrorRank k) := rfl

private theorem reflect_cone {p r : Pos} (path : Cone p r) : Cone (mirrorPos p) (mirrorPos r) := by
  induction path with
  | base => exact .base _
  | step k hk _ ih => exact .step (mirrorRank k) (reflect_allowed hk) ih

theorem mirror_cone (p r : Pos) : Cone (mirrorPos p) (mirrorPos r) ↔ Cone p r :=
  ⟨fun h => by simpa only [mirror_invol] using reflect_cone h, reflect_cone⟩

private theorem reflect_live {p : Pos} (live : Live p) : Live (mirrorPos p) := by
  obtain ⟨noB, noW, c, free⟩ := live
  exact ⟨fun win => noB ((mirror_four _ _).mp win), fun win => noW ((mirror_four _ _).mp win),
    mirrorCol c, (mirror_free _ _).mpr free⟩

private theorem reflect_bwin {whiteTurn : Bool} {p : Pos} (win : BWin whiteTurn p) :
    BWin whiteTurn (mirrorPos p) := by
  induction win with
  | terminal black noWhite =>
    exact .terminal (reflect_four black) fun h => noWhite ((mirror_four _ _).mp h)
  | white live _ ih =>
    apply BWin.white (reflect_live live)
    intro c free
    have child := ih (mirrorCol c) free
    simpa only [mirror_play, mirrorCol_invol] using child
  | black live c free _ ih =>
    apply BWin.black (reflect_live live) (mirrorCol c) ((mirror_free _ _).mpr free)
    simpa only [mirror_play] using ih

theorem mirror_bwin (whiteTurn : Bool) (p : Pos) :
    BWin whiteTurn (mirrorPos p) ↔ BWin whiteTurn p :=
  ⟨fun h => by simpa only [mirror_invol] using reflect_bwin h, reflect_bwin⟩

-- ============================================================================
-- 5. Column-List / Prefix-Pos Bridges & Pure-Air Extension
-- ============================================================================

/-- Convert a bottom-up list of stones (`true = Black`, `false = White`) to an `SW.Axis`. -/
def colsToAxis (xs : List Bool) : Axis where
  top := xs.length + 1
  read
    | 0 => .floor
    | y + 1 => if hy : y < xs.length then .stone (!(xs[y]'hy)) else .air

/-- Convert `(h, cols)` (`true = Black`, `false = White`) to an `SW.Pos`. -/
def colsToPos (h : Nat) (cols : Col → List Bool) : Pos :=
  ⟨h, fun c => colsToAxis (cols c)⟩

/-- Extract bottom-up stone lists (`true = Black`, `false = White`) from an `SW.Pos`. -/
def posToCols (p : Pos) : Col → List Bool :=
  fun c => List.ofFn fun i : Fin ((p.col c).top - 1) =>
    decide ((p.col c).read (i.val + 1) = .stone false)

theorem colsToAxis_stack (xs : List Bool) : Stack (colsToAxis xs) := by
  refine ⟨Nat.zero_lt_succ _, rfl, ?_, ?_⟩
  · intro r pos below
    cases r with
    | zero => omega
    | succ y =>
      change y + 1 < xs.length + 1 at below
      exact ⟨!(xs[y]'(by omega)), dite_eq_left (by omega)⟩
  · intro r above
    change xs.length + 1 ≤ r at above
    cases r with
    | zero => omega
    | succ y => exact dite_eq_right (by omega)

theorem colsToPos_stacks (h : Nat) (cols : Col → List Bool) :
    ∀ c, Stack ((colsToPos h cols).col c) :=
  fun c => colsToAxis_stack (cols c)

theorem posToCols_length (p : Pos) (c : Col) :
    (posToCols p c).length = (p.col c).top - 1 := by
  simp [posToCols]

theorem colsToPos_posToCols (p : Pos) (hs : ∀ c, Stack (p.col c)) :
    colsToPos p.h (posToCols p) = p := by
  refine Pos.ext rfl (funext fun c => ?_)
  have pos := (hs c).positive
  apply Axis.ext
  · change (posToCols p c).length + 1 = (p.col c).top
    rw [posToCols_length]
    omega
  · funext r
    cases r with
    | zero => exact (hs c).floor.symm
    | succ y =>
      change (if hy : y < (posToCols p c).length then
        Cell.stone (!((posToCols p c)[y]'hy)) else Cell.air) = _
      by_cases hy : y < (p.col c).top - 1
      · have hy' : y < (posToCols p c).length := by rw [posToCols_length]; exact hy
        rw [dite_eq_left hy']
        simp only [posToCols, List.getElem_ofFn]
        obtain ⟨x, hx⟩ := (hs c).material (y + 1) (by omega) (by omega)
        cases x <;> simp [hx]
      · have hy' : ¬ y < (posToCols p c).length := by rw [posToCols_length]; exact hy
        rw [dite_eq_right hy']
        exact ((hs c).air _ (by omega)).symm

theorem posToCols_colsToPos (h : Nat) (cols : Col → List Bool) :
    posToCols (colsToPos h cols) = cols := by
  funext c
  refine List.ext_getElem ?_ ?_
  · simp [posToCols, colsToPos, colsToAxis]
  · intro i hi1 hi2
    simp only [posToCols, colsToPos, colsToAxis, List.getElem_ofFn]
    have hi : i < (cols c).length := hi2
    simp [hi]

/-- Prefix position parametrized by height vector `t` and total cell-color oracle `white : Col → Nat → Bool`
    (`false = Black`, `true = White`). -/
def prefixAxis (n : Nat) (white : Nat → Bool) : Axis where
  top := n + 1
  read
    | 0 => .floor
    | y + 1 => if y < n then .stone (white y) else .air

def prefixPos (H : Nat) (t : Rank) (white : Col → Nat → Bool) : Pos :=
  ⟨H, fun c => prefixAxis (t c) (white c)⟩

def bump (t : Rank) (c : Col) : Rank :=
  fun j => if j = c then t j + 1 else t j

theorem below_bump {t : Rank} {c d : Col} {r : Nat} (h : r < bump t c d) :
    r < t d ∨ (d = c ∧ r = t d) := by
  unfold bump at h
  split at h
  · by_cases old : r < t d
    · exact .inl old
    · exact .inr ⟨by assumption, by omega⟩
  · exact .inl h

theorem bump_cap {H : Nat} {t : Rank} {c : Col}
    (cap : ∀ j, t j ≤ H) (free : t c < H) : ∀ j, bump t c j ≤ H := by
  intro j
  by_cases hj : j = c
  · subst j; simp [bump]; omega
  · simpa [bump, hj] using cap j

theorem prefix_play {H : Nat} {t : Rank} {f : Col → Nat → Bool}
    {x : Bool} {c : Col} (color : f c (t c) = x) :
    play (prefixPos H t f) c x = prefixPos H (bump t c) f := by
  refine Pos.ext rfl (funext fun j => ?_)
  by_cases hj : j = c
  · subst j
    simp only [play, prefixPos, bump, ↓reduceIte]
    refine Axis.ext rfl (funext fun r => ?_)
    cases r with
    | zero => rfl
    | succ y =>
      by_cases eq : y = t c
      · subst y; simp [putAxis, prefixAxis, color]
      · by_cases lt : y < t c
        · simp [putAxis, prefixAxis, eq, lt, Nat.lt_succ_of_lt lt]
        · have high : ¬ y < t c + 1 := by omega
          simp [putAxis, prefixAxis, eq, lt, high]
  · simp [play, prefixPos, bump, hj]

theorem prefix_congr {H : Nat} {t : Rank} {f g : Col → Nat → Bool}
    (agree : ∀ c y, y < t c → f c y = g c y) : prefixPos H t f = prefixPos H t g := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    by_cases lt : y < t c
    · simp [prefixPos, prefixAxis, lt, agree c y lt]
    · simp [prefixPos, prefixAxis, lt]

theorem four_prefix {H : Nat} {t : Rank} (cap : ∀ c, t c ≤ H)
    (f : Col → Nat → Bool) (x : Bool) :
    Four (prefixPos H t f) x ↔
      ∃ w : Window4, ∀ i, w.row i < t (w.col i) ∧ f (w.col i) (w.row i) = x := by
  rw [four_window]
  constructor
  · rintro ⟨w, cells⟩
    refine ⟨w, fun i => ?_⟩
    have stone := (cells i).2
    change (if w.row i < t (w.col i) then .stone _ else .air) = Cell.stone x at stone
    split at stone
    · exact ⟨by assumption, Cell.stone.inj stone⟩
    · contradiction
  · rintro ⟨w, cells⟩
    refine ⟨w, fun i => ?_⟩
    obtain ⟨lt, color⟩ := cells i
    exact ⟨Nat.lt_of_lt_of_le lt (cap _), by simp [prefixPos, prefixAxis, lt, color]⟩

theorem other_four_before {H : Nat} {t : Rank} {f : Col → Nat → Bool}
    {c : Col} {x : Bool} (cap : ∀ j, t j ≤ H) (free : t c < H) (other : f c (t c) ≠ x)
    (win : Four (prefixPos H (bump t c) f) x) : Four (prefixPos H t f) x := by
  obtain ⟨w, cells⟩ := (four_prefix (bump_cap cap free) _ _).mp win
  apply (four_prefix cap _ _).mpr
  refine ⟨w, fun i => ⟨?_, (cells i).2⟩⟩
  rcases below_bump (cells i).1 with old | ⟨col, row⟩
  · exact old
  · have color := (cells i).2
    rw [row, col] at color
    exact False.elim (other color)

/-- Adding `n` pairs of empty air rows above every column. -/
def airExtendPos (p : Pos) (n : Nat) : Pos := ⟨p.h + 2 * n, p.col⟩

@[simp] theorem posToCols_airExtendPos (p : Pos) (n : Nat) :
    posToCols (airExtendPos p n) = posToCols p := rfl

@[simp] theorem airExtendPos_colsToPos (h : Nat) (cols : Col → List Bool) (n : Nat) :
    airExtendPos (colsToPos h cols) n = colsToPos (h + 2 * n) cols := rfl

@[simp] theorem airExtendPos_zero (p : Pos) : airExtendPos p 0 = p := by
  cases p; rfl

theorem airExtendPos_succ (p : Pos) (n : Nat) :
    airExtendPos p (n + 1) = airExtendPos (airExtendPos p n) 1 := by
  apply Pos.ext
  · change p.h + 2 * (n + 1) = p.h + 2 * n + 2 * 1
    omega
  · rfl

theorem airExtendPos_stacks (p : Pos) (hs : ∀ c, Stack (p.col c)) (n : Nat) :
    ∀ c, Stack ((airExtendPos p n).col c) := hs

theorem air_band {h : Nat} {s : Axis} (hs : Stack s) (room : s.top + 4 ≤ h) :
    Band h s (s.top + 1) (h + 1) := by
  have pos := hs.positive
  refine ⟨⟨?_, .inl rfl, by omega, ?_⟩, by omega, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩
  · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
    rw [hs.air (s.top + 1) (by omega)]
    exact Ne.symm (not_air_below hs (by omega))
  · intro y lo hi mark
    rcases mark with ceiling | ceiling | ⟨_, _, different⟩
    · omega
    · omega
    · exact different ((hs.air y (by omega)).trans (hs.air (y - 2) (by omega)).symm)

theorem airExtendPos_in_cone (p : Pos) (stacks : ∀ c, Stack (p.col c))
    (room : ∀ c, (p.col c).top + 4 ≤ p.h) (pairs : Nat) : Cone p (airExtendPos p pairs) := by
  induction pairs with
  | zero => exact .base p
  | succ n ih =>
    apply cone_trans ih
    let q := airExtendPos p n
    let lower : Rank := fun c => (q.col c).top + 1
    have qroom : ∀ c, (q.col c).top + 4 ≤ q.h := fun c => Nat.le_add_right_of_le (room c)
    have bounds : Bounds q lower (fun _ => q.h + 1) := by
      refine ⟨fun c => air_band (stacks c) (qroom c), ?_⟩
      intro i j near
      have space := qroom i
      unfold lower need
      split <;> omega
    have eq : stretch q lower = airExtendPos p (n + 1) :=
      Pos.ext (by change p.h + 2 * n + 2 = p.h + 2 * (n + 1); omega)
        (funext fun c => air_cut_eq (stacks c).air)
    rw [← eq]
    exact .step lower ⟨_, bounds⟩ (.base _)

theorem four_airExtendPos (p : Pos) (hs : ∀ c, Stack (p.col c))
    (hCap : ∀ c, (p.col c).top - 1 ≤ p.h) (n : Nat) (x : Bool) :
    Four (airExtendPos p n) x ↔ Four p x := by
  have eq (q : Pos) (hqs : ∀ c, Stack (q.col c)) (hqc : ∀ c, (q.col c).top - 1 ≤ q.h) :
      Four q x ↔ ∃ w : Window4, ∀ i,
        w.row i + 1 < (q.col (w.col i)).top ∧ (q.col (w.col i)).read (w.row i + 1) = .stone x := by
    rw [four_window]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, fun i => ⟨?_, (hw i).2⟩⟩
      by_cases hlt : w.row i + 1 < (q.col (w.col i)).top
      · exact hlt
      · have hair := (hqs (w.col i)).air (w.row i + 1) (by omega)
        have hst := (hw i).2
        rw [hair] at hst
        cases hst
    · rintro ⟨w, hw⟩
      refine ⟨w, fun i => ⟨?_, (hw i).2⟩⟩
      have := hqc (w.col i)
      have := (hw i).1
      omega
  rw [eq (airExtendPos p n) hs (fun c => by change (p.col c).top - 1 ≤ p.h + 2 * n; have := hCap c; omega),
      eq p hs hCap]
  rfl

theorem live_airExtendPos {p : Pos} (hs : ∀ c, Stack (p.col c))
    (hCap : ∀ c, (p.col c).top - 1 ≤ p.h) (hLive : Live p) (n : Nat) :
    Live (airExtendPos p n) := by
  obtain ⟨noB, noW, c, free⟩ := hLive
  refine ⟨fun h => noB ((four_airExtendPos p hs hCap n false).mp h),
    fun h => noW ((four_airExtendPos p hs hCap n true).mp h), c, ?_⟩
  change (p.col c).top ≤ p.h + 2 * n
  have : (p.col c).top ≤ p.h := free
  omega

end C4W6OddWin

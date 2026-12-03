import AirMonotonicity
import GapTransport
import MoveTransferBPrime
import PairLeafEncoding

/-!
# Public copy of the pairing-play machinery of `TheoremSWComplete.lean`

Layer 0 keeps `paired_win` (White wins every prefix position of a PairLeaf colouring) `private`.  The middle-cut
transfer needs it for partially filled even-cut columns at leaves, so this file reproduces the Layer 0 text
verbatim (lines 1 to `pairleaf_implies_wwin`) in the namespace `PairLeaf180.MidCut.Paired` with `private`
removed.  The frozen file itself is not modified.
-/

namespace PairLeaf180.MidCut.Paired

open SW
open Encoding (Line)

/-! The physical coordinate of zero-based row `y` is `y + 1`. -/

def prefixAxis (n : Nat) (white : Nat → Bool) : Axis where
  top := n + 1
  read
    | 0 => .floor
    | y + 1 => if y < n then .stone (white y) else .air

def prefixPos (H : Nat) (t : Rank) (white : Col → Nat → Bool) : Pos :=
  ⟨H, fun c => prefixAxis (t c) (white c)⟩

def board6ToPos (h : Nat) (b : Board6) : Pos :=
  prefixPos h b.ht (fun c y => !(b.stoneB c y))

def posToBoard6 (p : Pos) : Board6 where
  ht c := (p.col c).top - 1
  stoneB c y := decide ((p.col c).read (y + 1) = .stone false)

theorem board6ToPos_stacks (h : Nat) (b : Board6) (c : Col) :
    Stack ((board6ToPos h b).col c) := by
  refine ⟨Nat.zero_lt_succ _, rfl, ?_, ?_⟩
  · intro y pos occupied
    cases y with
    | zero => omega
    | succ y =>
      change y + 1 < b.ht c + 1 at occupied
      exact ⟨_, ite_eq_left (Nat.lt_of_succ_lt_succ occupied)⟩
  · intro y empty
    change b.ht c + 1 ≤ y at empty
    cases y with
    | zero => omega
    | succ y => exact ite_eq_right (by omega)

theorem board6ToPos_posToBoard6 (p : Pos) (hs : ∀ c, Stack (p.col c)) :
    board6ToPos p.h (posToBoard6 p) = p := by
  refine Pos.ext ?_ ?_
  · rfl
  funext c
  have pos := (hs c).positive
  apply Axis.ext
  · change (p.col c).top - 1 + 1 = (p.col c).top
    omega
  · funext r
    cases r with
    | zero => exact (hs c).floor.symm
    | succ y =>
      change (if y < (p.col c).top - 1 then
        Cell.stone (!decide ((p.col c).read (y + 1) = .stone false)) else Cell.air) = _
      split
      · obtain ⟨x, hx⟩ := (hs c).material (y + 1) (by omega) (by omega)
        cases x <;> simp [hx]
      · exact ((hs c).air _ (by omega)).symm

/-- Only occupied entries of the total colour function have a physical meaning. -/
def CanonicalBoard (b : Board6) : Prop :=
  ∀ c y, b.ht c ≤ y → b.stoneB c y = false

theorem board6_roundtrip_stoneB (h : Nat) (b : Board6) (c : Col) (y : Nat) :
    (posToBoard6 (board6ToPos h b)).stoneB c y =
      if y < b.ht c then b.stoneB c y else false := by
  cases e : b.stoneB c y <;> by_cases hy : y < b.ht c <;>
    simp [posToBoard6, board6ToPos, prefixPos, prefixAxis, e, hy]

theorem posToBoard6_board6ToPos (h : Nat) (b : Board6) (hc : CanonicalBoard b) :
    posToBoard6 (board6ToPos h b) = b := by
  have hbits : (posToBoard6 (board6ToPos h b)).stoneB = b.stoneB := by
    funext c y
    rw [board6_roundtrip_stoneB]
    split
    · rfl
    · exact (hc c y (by omega)).symm
  have hht : (posToBoard6 (board6ToPos h b)).ht = b.ht := by
    funext c
    exact Nat.add_sub_cancel (b.ht c) 1
  cases b
  exact Board6.mk.injEq .. |>.mpr ⟨hht, hbits⟩

theorem board6_roundtrip_iff (h : Nat) (b : Board6) :
    posToBoard6 (board6ToPos h b) = b ↔ CanonicalBoard b := by
  refine ⟨?_, posToBoard6_board6ToPos h b⟩
  intro eq c y hy
  have bits := board6_roundtrip_stoneB h b c y
  simpa only [eq, ite_eq_right (Nat.not_lt.mpr hy)] using bits

/-- The empty board with every unused bit set witnesses the obstruction. -/
theorem board6_roundtrip_counterexample (h : Nat) :
    ∃ b : Board6, posToBoard6 (board6ToPos h b) ≠ b := by
  let b : Board6 := ⟨fun _ => 0, fun _ _ => true⟩
  refine ⟨b, fun eq => ?_⟩
  have impossible := (board6_roundtrip_iff h b).mp eq 0 0 (Nat.le_refl 0)
  cases impossible

theorem board6ToPos_collision (h : Nat) :
    ∃ a b : Board6, a ≠ b ∧ board6ToPos h a = board6ToPos h b := by
  obtain ⟨b, different⟩ := board6_roundtrip_counterexample h
  exact ⟨_, b, different, board6ToPos_posToBoard6 _ (board6ToPos_stacks h b)⟩

theorem posToBoard6_canonical (p : Pos) (hs : ∀ c, Stack (p.col c)) :
    CanonicalBoard (posToBoard6 p) :=
  (board6_roundtrip_iff p.h _).mp (congrArg posToBoard6 (board6ToPos_posToBoard6 p hs))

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

/-- Both colours, with the row shift and the reversal of the stored Boolean. -/
theorem board6_pos_bridge (p : Pos)
    (hp : ∀ c, Stack (p.col c) ∧ (p.col c).top - 1 ≤ p.h) :
    (Four p true ↔ hasFourProp (isWhiteStone (posToBoard6 p))) ∧
    (Four p false ↔ hasFourProp (isBlackStone (posToBoard6 p))) := by
  have colors (x : Bool) : Four p x ↔
      hasFourProp (fun c y => y < (posToBoard6 p).ht c ∧ (posToBoard6 p).stoneB c y = !x) := by
    rw [hasFour_window]
    conv => lhs; rw [← board6ToPos_posToBoard6 p (fun c => (hp c).1)]
    unfold board6ToPos
    rw [four_prefix (t := (posToBoard6 p).ht) (fun c => (hp c).2)]
    cases x <;> simp
  exact ⟨colors true, colors false⟩

/-! A completed pairing assigns a colour to every cell. At a Black turn the
    actual board consists of prefixes of those columns. A cross-pair may be
    reoriented until its first stone is played. -/

def claimColor (b : Board6) (o : Col → Bool) (c : Col) (y : Nat) : Bool :=
  if y < b.ht c then !(b.stoneB c y)
  else if b.ht c % 2 = 1 ∧ y = b.ht c then o c
  else decide (y % 2 = 1)

theorem black_candidate {H : Nat} {b : Board6} {o : Col → Bool} {c y}
    (cap : y < H) (black : claimColor b o c y = false) : candB H b o c y := by
  unfold claimColor at black
  split at black
  · exact .inl ⟨by assumption, by simpa using black⟩
  · split at black
    · exact .inr (.inr ⟨by assumption, black⟩)
    · have even : y % 2 = 0 := by simp at black; omega
      exact .inr (.inl ⟨by omega, cap, even⟩)

theorem full_white_cell {H : Nat} {b : Board6} {o : Col → Bool} {c y}
    (even : H % 2 = 0) (cap : ∀ d, b.ht d ≤ H) (hw : Wfull H b o c y) :
    y < H ∧ claimColor b o c y = true := by
  have hc := cap c
  rcases hw with ⟨lt, color⟩ | ⟨round, lt, odd⟩ | ⟨⟨odd, rfl⟩, color⟩
  · exact ⟨by omega, by simp [claimColor, lt, color]⟩
  · have high : ¬ y < b.ht c := by omega
    have vert : ¬ (b.ht c % 2 = 1 ∧ y = b.ht c) := by omega
    exact ⟨lt, by simp [claimColor, high, vert, odd]⟩
  · exact ⟨by omega, by simp [claimColor, odd, color]⟩

theorem initial_prefix (H : Nat) (b : Board6) (o : Col → Bool) :
    prefixPos H b.ht (claimColor b o) = board6ToPos H b := by
  refine Pos.ext rfl (funext fun c => ?_)
  refine Axis.ext rfl (funext fun r => ?_)
  cases r with
  | zero => rfl
  | succ y =>
    by_cases hy : y < b.ht c <;> simp [prefixPos, prefixAxis, board6ToPos, claimColor, hy]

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

structure PairedHeights (H : Nat) (b : Board6) (M : CrossPairing b)
    (t : Rank) : Prop where
  extendsBase : ∀ c, b.ht c ≤ t c
  cap : ∀ c, t c ≤ H
  parity : ∀ c, t c % 2 = 0 ∨ t c = b.ht c
  cross : ∀ c, b.ht c % 2 = 1 →
    (b.ht c < t c ↔ b.ht (M.partner c) < t (M.partner c))

theorem initial_heights {H : Nat} {b : Board6} (M : CrossPairing b)
    (cap : ∀ c, b.ht c ≤ H) : PairedHeights H b M b.ht :=
  ⟨fun _ => Nat.le_refl _, cap, fun _ => .inr rfl, fun _ _ => by simp⟩

theorem exists_orientation {b : Board6} (M : CrossPairing b) :
    ∃ o, ValidOrient b M o := by
  refine ⟨fun c => decide ((M.partner c).val < c.val), fun c odd => ?_⟩
  have ne : (M.partner c).val ≠ c.val := fun e => M.partner_ne c odd (Fin.ext e)
  dsimp only
  rw [M.partner_invol c odd]
  by_cases lt : c.val < (M.partner c).val
  · simp [lt, show ¬ (M.partner c).val < c.val by omega]
  · simp [lt, show (M.partner c).val < c.val by omega]

theorem vertical_heights {H : Nat} {b : Board6} {M : CrossPairing b} {t : Rank}
    (s : PairedHeights H b M t) (c : Col) (even : t c % 2 = 0) (room : t c + 2 ≤ H) :
    PairedHeights H b M (bump (bump t c) c) := by
  let u := bump (bump t c) c
  have hit : u c = t c + 2 := by simp [u, bump]
  have miss (j : Col) (ne : j ≠ c) : u j = t j := by simp [u, bump, ne]
  have crossed (j : Col) (odd : b.ht j % 2 = 1) :
      b.ht j < u j ↔ b.ht j < t j := by
    by_cases eq : j = c
    · subst j
      rw [hit]
      have := s.extendsBase c
      omega
    · rw [miss j eq]
  change PairedHeights H b M u
  constructor
  · intro j
    by_cases eq : j = c
    · subst j; rw [hit]; have := s.extendsBase c; omega
    · rw [miss j eq]; exact s.extendsBase j
  · intro j
    by_cases eq : j = c
    · subst j; rwa [hit]
    · rw [miss j eq]; exact s.cap j
  · intro j
    by_cases eq : j = c
    · subst j; left; rw [hit]; omega
    · rw [miss j eq]; exact s.parity j
  · intro j odd
    exact (crossed j odd).trans ((s.cross j odd).trans
      (crossed (M.partner j) (M.partner_odd j odd)).symm)

theorem cross_heights {H : Nat} {b : Board6} {M : CrossPairing b} {t : Rank}
    (s : PairedHeights H b M t) (c : Col) (odd : b.ht c % 2 = 1)
    (fresh : t c = b.ht c) (freshMate : t (M.partner c) = b.ht (M.partner c))
    (room : t c < H) (mateRoom : t (M.partner c) < H) :
    PairedHeights H b M (bump (bump t c) (M.partner c)) := by
  let d := M.partner c
  let u := bump (bump t c) d
  have ne : d ≠ c := M.partner_ne c odd
  have mateOdd : b.ht d % 2 = 1 := M.partner_odd c odd
  have inv : M.partner d = c := M.partner_invol c odd
  change t d = b.ht d at freshMate
  have hit : u c = t c + 1 := by simp [u, bump, Ne.symm ne]
  have mateHit : u d = t d + 1 := by simp [u, bump, ne]
  have miss (j : Col) (h₁ : j ≠ c) (h₂ : j ≠ d) : u j = t j := by simp [u, bump, h₁, h₂]
  have doneC : b.ht c < u c := by rw [hit, fresh]; omega
  have doneD : b.ht d < u d := by rw [mateHit, freshMate]; omega
  change PairedHeights H b M u
  constructor
  · intro j
    by_cases hc : j = c
    · subst j; exact Nat.le_of_lt doneC
    by_cases hd : j = d
    · subst j; exact Nat.le_of_lt doneD
    · rw [miss j hc hd]; exact s.extendsBase j
  · exact bump_cap (bump_cap s.cap room) (by simpa [bump, ne] using mateRoom)
  · intro j
    by_cases hc : j = c
    · subst j; left; rw [hit, fresh]; omega
    by_cases hd : j = d
    · subst j; left; rw [mateHit, freshMate]; omega
    · rw [miss j hc hd]; exact s.parity j
  · intro j hj
    by_cases hc : j = c
    · subst j; exact ⟨fun _ => doneD, fun _ => doneC⟩
    by_cases hd : j = d
    · subst j; rw [inv]; exact ⟨fun _ => doneC, fun _ => doneD⟩
    have mc : M.partner j ≠ c := fun eq => hd ((M.partner_invol j hj).symm.trans (congrArg M.partner eq))
    have md : M.partner j ≠ d := fun eq => hc (((M.partner_invol j hj).symm.trans (congrArg M.partner eq)).trans inv)
    rw [miss j hc hd, miss (M.partner j) mc md]
    exact s.cross j hj

def orientCross {b : Board6} (M : CrossPairing b) (o : Col → Bool) (c j : Col) : Bool :=
  if j = c then false else if j = M.partner c then true else o j

theorem orientCross_valid {b : Board6} {M : CrossPairing b} {o : Col → Bool}
    (valid : ValidOrient b M o) {c : Col} (odd : b.ht c % 2 = 1) :
    ValidOrient b M (orientCross M o c) := by
  intro j hj
  have invol := M.partner_invol c odd
  have ne := M.partner_ne c odd
  by_cases hc : j = c
  · subst j; simp [orientCross, ne]
  by_cases hd : j = M.partner c
  · subst j; simp [orientCross, invol, ne]
  have mc : M.partner j ≠ c := fun eq =>
    hd ((M.partner_invol j hj).symm.trans (congrArg M.partner eq))
  have md : M.partner j ≠ M.partner c := fun eq =>
    hc (((M.partner_invol j hj).symm.trans (congrArg M.partner eq)).trans invol)
  simpa [orientCross, hc, hd, mc, md] using valid j hj

/-- Choose the orientation before interpreting Black's move and White's paired
    reply. Both resulting positions are prefixes of the same completion. -/
theorem paired_reply {H : Nat} {b : Board6} {M : CrossPairing b} {t : Rank}
    {o : Col → Bool} (valid : ValidOrient b M o) (s : PairedHeights H b M t)
    (even : H % 2 = 0) (c : Col) (free : t c < H) :
    ∃ o' e, ValidOrient b M o' ∧
      prefixPos H t (claimColor b o) = prefixPos H t (claimColor b o') ∧
      claimColor b o' c (t c) = false ∧ bump t c e < H ∧
      claimColor b o' e (bump t c e) = true ∧ PairedHeights H b M (bump (bump t c) e) := by
  have base := s.extendsBase c
  by_cases vert : t c % 2 = 0
  · have room : t c + 2 ≤ H := by omega
    have above : ¬ t c < b.ht c := by omega
    have notCross : ¬ (b.ht c % 2 = 1 ∧ t c = b.ht c) := by omega
    refine ⟨o, c, valid, rfl, ?_, ?_, ?_, vertical_heights s c vert room⟩
    · simp [claimColor, above, notCross, vert]
    · simp [bump]; omega
    · have gt : b.ht c < t c + 1 := by omega
      simp [bump, claimColor, Nat.not_lt.mpr (Nat.le_of_lt gt), Nat.ne_of_gt gt,
        show (t c + 1) % 2 = 1 by omega]
  · have fresh : t c = b.ht c := (s.parity c).resolve_left vert
    have odd : b.ht c % 2 = 1 := by omega
    have ne := M.partner_ne c odd
    have dOdd := M.partner_odd c odd
    have dBase := s.extendsBase (M.partner c)
    have dCap := s.cap (M.partner c)
    have freshMate : t (M.partner c) = b.ht (M.partner c) := by
      have sync := s.cross c odd
      omega
    have mateRoom : t (M.partner c) < H := by omega
    refine ⟨orientCross M o c, M.partner c, orientCross_valid valid odd, ?_, ?_, ?_, ?_,
      cross_heights s c odd fresh freshMate free mateRoom⟩
    · apply prefix_congr
      intro j y hy
      by_cases hc : j = c
      · subst j; have lt : y < b.ht c := by omega
        simp [claimColor, lt]
      by_cases hd : j = M.partner c
      · subst j; have lt : y < b.ht (M.partner c) := by omega
        simp [claimColor, lt]
      · simp [claimColor, orientCross, hc, hd]
    · simp [claimColor, fresh, odd, orientCross]
    · simpa [bump, ne] using mateRoom
    · simp [bump, ne, freshMate, claimColor, dOdd, orientCross]

theorem window_injective (w : Window4) {i j : Fin 4}
    (hc : w.col i = w.col j) (hr : w.row i = w.row j) : i = j := by
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  have cols := congrArg Fin.val hc
  apply Fin.ext
  cases a <;> simp [Encoding.Line.win, Window4.col, Window4.row] at cols hr <;> omega

theorem black_safe {H : Nat} {b : Board6} {M : CrossPairing b}
    {t : Rank} {o : Col → Bool} (s : PairedHeights H b M t) (cert : PairLeafProp H b M)
    (valid : ValidOrient b M o) (c : Col) (free : t c < H)
    (live : Live (prefixPos H t (claimColor b o))) :
    ¬ Four (prefixPos H (bump t c) (claimColor b o)) false := by
  intro black
  obtain ⟨w, cells⟩ := (four_prefix (bump_cap s.cap free) _ _).mp black
  have lastExists : ∃ i, w.col i = c ∧ w.row i = t c := by
    apply Classical.byContradiction
    intro none
    apply live.1
    apply (four_prefix s.cap _ _).mpr
    refine ⟨w, fun i => ⟨?_, (cells i).2⟩⟩
    rcases below_bump (cells i).1 with old | ⟨col, row⟩
    · exact old
    · exact False.elim (none ⟨i, col, col ▸ row⟩)
  obtain ⟨last, lastCol, lastRow⟩ := lastExists
  have upper (i : Fin 4) : w.row i ≤ t (w.col i) := by
    rcases below_bump (cells i).1 with old | ⟨_, row⟩ <;> omega
  have earlier (i : Fin 4) (ne : i ≠ last) : w.row i < t (w.col i) := by
    rcases below_bump (cells i).1 with old | ⟨col, row⟩
    · exact old
    · exact False.elim (ne (window_injective w (col.trans lastCol.symm)
        (row.trans ((congrArg t col).trans lastRow.symm))))
  have candidates (i : Fin 4) : candB H b o (w.col i) (w.row i) :=
    black_candidate (Nat.lt_of_lt_of_le (cells i).1 (bump_cap s.cap free _)) (cells i).2
  have gravity : ValidGravityLast b w last := by
    refine ⟨by rw [lastCol, lastRow]; exact s.extendsBase c, ?_⟩
    intro i _ col
    simpa only [col, lastCol, lastRow] using upper i
  have forced := ((cert.2.2 o valid).2 w candidates).2 last gravity
  apply live.2.1
  apply (four_prefix s.cap _ _).mpr
  apply (hasFour_window (fun d y => y < t d ∧ claimColor b o d y = true)).mp
  apply hasFour_mono (W1 := forcedWhite H b M o w last) _ forced
  intro d y hw
  have owned : Wfull H b o d y := by
    rcases hw with old | ⟨vert, _⟩ | ⟨cross, color, _⟩
    · exact .inl old
    · exact .inr (.inl vert)
    · exact .inr (.inr ⟨cross, color⟩)
  refine ⟨?_, (full_white_cell cert.1 cert.2.1 owned).2⟩
  rcases hw with ⟨lt, _⟩ | ⟨⟨_, _, odd⟩, i, col, _, how⟩ | ⟨⟨odd, rfl⟩, _, i, side, how⟩
  · exact Nat.lt_of_lt_of_le lt (s.extendsBase d)
  · have top := upper i
    rw [col] at top
    rcases how with below | ⟨ne, above, next⟩
    · omega
    · have prior := earlier i ne
      rw [col] at prior
      rcases s.parity d with even | untouched <;> omega
  · have crossed : b.ht (w.col i) < t (w.col i) := by
      rcases how with above | ⟨row, _, ne⟩
      · exact Nat.lt_of_lt_of_le above (upper i)
      · rw [← row]; exact earlier i ne
    rcases side with col | col
    · simpa only [col] using crossed
    · exact (s.cross d odd).mpr (col ▸ crossed)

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

theorem free_or_full_white {H : Nat} {b : Board6} {M : CrossPairing b}
    {t : Rank} {o : Col → Bool} (s : PairedHeights H b M t) (cert : PairLeafProp H b M)
    (valid : ValidOrient b M o) :
    (∃ c, Free (prefixPos H t (claimColor b o)) c) ∨
      Four (prefixPos H t (claimColor b o)) true := by
  by_cases free : ∃ c, t c < H
  · obtain ⟨c, hc⟩ := free
    exact .inl ⟨c, hc⟩
  · right
    have full (c : Col) : t c = H := Nat.le_antisymm (s.cap c)
      (Nat.le_of_not_lt fun lt => free ⟨c, lt⟩)
    apply (four_prefix s.cap _ _).mpr
    apply (hasFour_window (fun c y => y < t c ∧ claimColor b o c y = true)).mp
    apply hasFour_mono (W1 := Wfull H b o) _ (cert.2.2 o valid).1
    intro c y hw
    rw [full c]
    exact full_white_cell cert.1 cert.2.1 hw

theorem paired_win {H : Nat} {b : Board6} {M : CrossPairing b}
    (even : H % 2 = 0) (cert : PairLeafProp H b M) (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool), holes (prefixPos H t (claimColor b o)) = n →
      ValidOrient b M o → PairedHeights H b M t →
      ¬ Four (prefixPos H t (claimColor b o)) false →
      WWin false (prefixPos H t (claimColor b o)) := by
  induction n using Nat.strongRecOn
  rename_i n ih
  intro t o hn valid s noBlack
  by_cases white : Four (prefixPos H t (claimColor b o)) true
  · exact .terminal white noBlack
  have live : Live (prefixPos H t (claimColor b o)) :=
    ⟨noBlack, white, (free_or_full_white s cert valid).resolve_right white⟩
  apply WWin.black live
  intro c legal
  have room : t c < H := legal
  obtain ⟨o', e, valid', same, blackCell, replyRoom, whiteCell, next⟩ :=
    paired_reply valid s even c room
  rw [same] at live hn ⊢
  let t₁ := bump t c
  let t₂ := bump t₁ e
  let f := claimColor b o'
  let q₁ := prefixPos H t₁ f
  let q₂ := prefixPos H t₂ f
  have moveB : play (prefixPos H t f) c false = q₁ := prefix_play blackCell
  have moveW : play q₁ e true = q₂ := prefix_play whiteCell
  have safe : ¬ Four q₁ false := black_safe s cert valid' c room live
  rw [moveB]
  by_cases won : Four q₁ true
  · exact .terminal won safe
  have freeE : Free q₁ e := replyRoom
  have live₁ : Live q₁ := ⟨safe, won, e, freeE⟩
  by_cases immediate : ∃ j, Free q₁ j ∧ Four (play q₁ j true) true ∧ ¬ Four (play q₁ j true) false
  · obtain ⟨j, freeJ, win, safeJ⟩ := immediate
    exact .white live₁ j freeJ (.terminal win safeJ)
  apply WWin.white live₁ e freeE
  rw [moveW]
  have safe₂ : ¬ Four q₂ false := fun bad =>
    safe (other_four_before (bump_cap s.cap room) replyRoom (by simp [f, t₁, whiteCell]) bad)
  have dropB := holes_play (p := prefixPos H t f) (c := c) room false
  have dropW := holes_play freeE true
  rw [moveB] at dropB
  rw [moveW] at dropW
  exact ih (holes q₂) (by change holes (prefixPos H t f) = n at hn; omega)
    t₂ o' rfl valid' next safe₂

/-- A full PairLeaf certificate gives White a winning strategy on the physical board. -/
theorem pairleaf_implies_wwin {p : Pos}
    (hpLive : Live p) (hEven : p.h % 2 = 0)
    (hStacks : ∀ c, Stack (p.col c))
    (hPL : ∃ M : CrossPairing (posToBoard6 p), PairLeafProp p.h (posToBoard6 p) M) :
    WWin false p := by
  obtain ⟨M, cert⟩ := hPL
  obtain ⟨o, valid⟩ := exists_orientation M
  have root := (initial_prefix p.h (posToBoard6 p) o).trans (board6ToPos_posToBoard6 p hStacks)
  have safe : ¬ Four (prefixPos p.h (posToBoard6 p).ht (claimColor (posToBoard6 p) o)) false := by
    rw [root]
    exact hpLive.1
  have win := paired_win hEven cert _ _ o rfl valid (initial_heights M cert.2.1) safe
  exact (congrArg (WWin false) root).mp win



end PairLeaf180.MidCut.Paired

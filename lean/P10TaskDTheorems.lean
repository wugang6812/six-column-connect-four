import GapTransport
import SWTableChecker
import ForcedWindowCone

/-!
# P10 TASK D: General Rank-Transport, Two-Rank Commutation, Infinite 2D Lattice Cone,
# and `decide +kernel` Certificates for All 516 Mode B Roots (661 Transport / 145 Two-Rank)

Imports ONLY frozen Layer 0 (`GapTransport`, `SWTableChecker`, `ForcedWindowCone`).
Zero edits to frozen Layer 0. Zero `sorry`, zero `admit`, zero `native_decide`,
zero `unsafe`, zero `partial`, zero custom axioms.
-/

namespace PairLeaf180.TaskD

open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven
open PairLeaf180.ForcedWindowCone (allowedRanksP allowedRanksP_eq lowBits)

set_option maxHeartbeats 8000000

/-! ## Section 1: Elementary `up` / `imageRank` Algebra -/

theorem up_self (a : Nat) : up a a = a := by
  unfold up; simp

theorem up_of_le {a b : Nat} (h : a ≤ b) : up b a = a := by
  unfold up; simp [h]

theorem up_of_lt {a b : Nat} (h : a < b) : up a b = b + 2 := by
  unfold up
  have hnot : ¬ b ≤ a := by omega
  simp [hnot]

theorem up_injective (a : Nat) : Function.Injective (up a) := by
  intro m n h
  have := congrArg (down a) h
  simpa [down_up] using this

theorem imageRank_self (k : Rank) : imageRank k k = k := by
  funext c; exact up_self (k c)

theorem imageRank_of_below {a b : Rank} (h : Below a b) : imageRank b a = a := by
  funext c; exact up_of_le (h c)

theorem imageRank_injective (k : Rank) : Function.Injective (imageRank k) := by
  intro r₁ r₂ h
  funext c
  exact up_injective (k c) (congrFun h c)

theorem imageRank_mono_below {k a b : Rank} (h : Below a b) :
    Below (imageRank k a) (imageRank k b) := by
  intro c
  exact (up_le (k c) (a c) (b c)).mpr (h c)

/-! ## Section 2: TASK D1 — General Unconditional Allowed-Rank Transport Theorem -/

/-- Unconditional bijection on `Allowed`: stretching any position `p` by any allowed rank `k`
    transports the set of allowed ranks via `r ↦ imageRank k r`, with zero extra and zero lost ranks. -/
theorem allowed_stretch_iff {p : Pos} {k z : Rank} (hk : Allowed p k) :
    Allowed (stretch p k) z ↔ ∃ r, Allowed p r ∧ imageRank k r = z := by
  constructor
  · exact unlift_allowed hk
  · rintro ⟨r, hr, rfl⟩
    exact lift_allowed hk hr

/-- Unconditional set-membership transport on `SWTableChecker.allowedRanks`. -/
theorem mem_allowedRanks_stretch_iff {p : Pos} {k z : Rank} (hk : Allowed p k) :
    z ∈ allowedRanks (stretch p k) ↔ z ∈ (allowedRanks p).map (imageRank k) := by
  rw [mem_allowedRanks, allowed_stretch_iff hk, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, mem_allowedRanks.mpr hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, mem_allowedRanks.mp hr, rfl⟩

/-- Exact bridge from packed `allowedRanksP` to public `allowedRanks` (without touching `SWTableChecker.lean`). -/
theorem allowedRanksP_bridge (p : Rep) : allowedRanksP p = allowedRanks p.pos :=
  allowedRanksP_eq p

theorem mem_allowedRanksP_iff {p : Rep} {k : Rank} :
    k ∈ allowedRanksP p ↔ Allowed p.pos k := by
  rw [allowedRanksP_eq, mem_allowedRanks]

theorem mem_allowedRanksP_stretch_iff {p q : Rep} {k z : Rank}
    (hk : Allowed p.pos k) (hq : q.pos = stretch p.pos k) :
    z ∈ allowedRanksP q ↔ z ∈ (allowedRanksP p).map (imageRank k) := by
  rw [allowedRanksP_eq, hq, mem_allowedRanks_stretch_iff hk, allowedRanksP_eq]

/-! ## Section 3: TASK D2 — General Unconditional Two-Rank Commutation Theorem -/

/-- Unconditional 1D `cutAxis` diamond law (holds for all `s : Axis`, all `a, b : Nat`). -/
theorem cutAxis_diamond (s : Axis) (a b : Nat) :
    cutAxis (cutAxis s a) (up a b) = cutAxis (cutAxis s b) (up b a) := by
  apply Axis.ext
  · exact push_diamond a b s.top
  · funext y
    exact congrArg s.read (pull_diamond a b y)

/-- 1D `cutAxis` commutation for `a ≤ b` (covers empty columns, full columns, `a = b`, and `a < b`). -/
theorem cutAxis_commute_of_le (s : Axis) {a b : Nat} (h : a ≤ b) :
    cutAxis (cutAxis s a) (up a b) = cutAxis (cutAxis s b) a := by
  simpa [up_of_le h] using cutAxis_diamond s a b

/-- Unconditional 6-column `stretch` diamond law. -/
theorem stretch_diamond (p : Pos) (a b : Rank) :
    stretch (stretch p a) (imageRank a b) = stretch (stretch p b) (imageRank b a) := by
  apply Pos.ext
  · simp [stretch]
  · funext c
    exact cutAxis_diamond (p.col c) (a c) (b c)

/-- General two-rank commutation theorem for coordinatewise `a ≤ b` (`Below a b`). -/
theorem stretch_commute_of_rank_le (p : Pos) {a b : Rank} (h : Below a b) :
    stretch (stretch p a) (imageRank a b) = stretch (stretch p b) a := by
  simpa [imageRank_of_below h] using stretch_diamond p a b

/-! ## Section 4: TASK D3 — General Infinite 1D Ray & 2D Lattice Cone Representation -/

def lattice1D (p : Pos) (a : Rank) (i : Nat) : Pos :=
  series p (List.replicate i a)

def lattice2D (p : Pos) (a b : Rank) (i j : Nat) : Pos :=
  series p (List.replicate i a ++ List.replicate j b)

/-- Transported upper rank `b` after `i` stretches along `a` (when `Below a b`). -/
def rankB (a b : Rank) (i : Nat) : Rank :=
  fun c => if b c ≤ a c then b c else b c + 2 * i

theorem rankB_zero (a b : Rank) : rankB a b 0 = b := by
  funext c; unfold rankB; split <;> omega

theorem below_rankB {a b : Rank} (h : Below a b) (i : Nat) : Below a (rankB a b i) := by
  intro c; have hc := h c; unfold rankB; split <;> omega

theorem imageRank_a_rankB {a b : Rank} (h : Below a b) (i : Nat) :
    imageRank a (rankB a b i) = rankB a b (i + 1) := by
  funext c
  have hc := h c
  unfold imageRank rankB up
  by_cases he : b c ≤ a c
  · simp [he]
  · have h1 : ¬ (b c + 2 * i ≤ a c) := by omega
    simp [he, h1]; omega

theorem imageRank_rankB_a {a b : Rank} (h : Below a b) (i : Nat) :
    imageRank (rankB a b i) a = a :=
  imageRank_of_below (below_rankB h i)

theorem imageRank_rankB_self (a b : Rank) (i : Nat) :
    imageRank (rankB a b i) (rankB a b i) = rankB a b i :=
  imageRank_self (rankB a b i)

theorem evalAxis_append_singleton (s : Axis) (xs : List Nat) (a : Nat) :
    evalAxis s (xs ++ [a]) = cutAxis (evalAxis s xs) ((warp xs).push a) := by
  simp [evalAxis, warp, List.foldl_append, addCut, compose, single, cutAxis]

theorem series_append_singleton (p : Pos) (xs : List Rank) (r : Rank) :
    series p (xs ++ [r]) = stretch (series p xs) (fun c => (warp (profile c xs)).push (r c)) := by
  apply Pos.ext
  · simp [series, stretch]; omega
  · funext c
    simp only [series, stretch, profile, List.map_append, List.map_singleton]
    exact evalAxis_append_singleton (p.col c) (xs.map fun k => k c) (r c)

theorem warp_replicate_push (a i m : Nat) :
    (warp (List.replicate i a)).push m = if m ≤ a then m else m + 2 * i := by
  induction i generalizing m with
  | zero =>
    simp [warp, ident]
  | succ i ih =>
    have hrep : List.replicate (i + 1) a = List.replicate i a ++ [a] := by
      rw [List.replicate_succ']
    rw [hrep]
    have hstep : (warp (List.replicate i a ++ [a])).push m =
        up ((warp (List.replicate i a)).push a) ((warp (List.replicate i a)).push m) := by
      simp [warp, List.foldl_append, addCut, compose, single]
    rw [hstep, ih a, ih m]
    unfold up
    by_cases hm : m ≤ a
    · simp [hm]
    · have h1 : ¬ (m + 2 * i ≤ a) := by omega
      simp [hm, h1]; omega

theorem warp_replicate_ab_push {a b : Nat} (hab : a ≤ b) (i j m : Nat) :
    (warp (List.replicate i a ++ List.replicate j b)).push m =
      if m ≤ a then m
      else if m ≤ b then m + 2 * i
      else m + 2 * i + 2 * j := by
  induction j generalizing m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, warp_replicate_push]
    by_cases h1 : m ≤ a
    · simp [h1]
    · by_cases h2 : m ≤ b <;> simp [h1, h2]
  | succ j ih =>
    have hrep : List.replicate i a ++ List.replicate (j + 1) b =
        (List.replicate i a ++ List.replicate j b) ++ [b] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [hrep]
    have hstep : (warp ((List.replicate i a ++ List.replicate j b) ++ [b])).push m =
        up ((warp (List.replicate i a ++ List.replicate j b)).push b)
           ((warp (List.replicate i a ++ List.replicate j b)).push m) := by
      simp [warp, List.foldl_append, addCut, compose, single]
    rw [hstep, ih b, ih m]
    unfold up
    by_cases hba : b ≤ a
    · by_cases hma : m ≤ a
      · have hmb : m ≤ b := by omega
        simp [hba, hma, hmb]
      · have hmb : ¬ m ≤ b := by omega
        have hlt : ¬ (m + 2 * i + 2 * j ≤ b) := by omega
        simp [hba, hma, hmb, hlt]; omega
    · by_cases hma : m ≤ a
      · have hle : m ≤ b + 2 * i := by omega
        simp [hba, hma, hle]
      · by_cases hmb : m ≤ b
        · have hle : m + 2 * i ≤ b + 2 * i := by omega
          simp [hba, hma, hmb, hle]
        · have hlt : ¬ (m + 2 * i + 2 * j ≤ b + 2 * i) := by omega
          simp [hba, hma, hmb, hlt]; omega

private theorem perm_replicate_of_only_a {α : Type} {a : α} (xs : List α)
    (h : ∀ x ∈ xs, x = a) : xs = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = a := h x (by simp)
    have hxs : xs = List.replicate xs.length a := ih (fun y hy => h y (by simp [hy]))
    rw [hx, List.length_cons, List.replicate_succ, ← hxs]

private theorem perm_split_ab {α : Type} {a b : α} (xs : List α)
    (h : ∀ x ∈ xs, x = a ∨ x = b) :
    ∃ i j : Nat, xs.Perm (List.replicate i a ++ List.replicate j b) := by
  induction xs with
  | nil => exact ⟨0, 0, List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨i, j, hp⟩ := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with hxa | hxb
    · refine ⟨i + 1, j, ?_⟩
      rw [hxa]
      simpa [List.replicate_succ] using hp.cons a
    · refine ⟨i, j + 1, ?_⟩
      rw [hxb]
      have h1 : (b :: xs).Perm (b :: (List.replicate i a ++ List.replicate j b)) := hp.cons b
      have h2 : (b :: (List.replicate i a ++ List.replicate j b)).Perm
          (List.replicate i a ++ (b :: List.replicate j b)) := List.perm_middle.symm
      simpa [List.replicate_succ] using h1.trans h2

/-- Infinite 1D ray cone characterization for 1-rank roots. -/
theorem cone_eq_lattice1D {p : Pos} {a : Rank}
    (huniq : ∀ k, Allowed p k ↔ k = a) (r : Pos) :
    Cone p r ↔ ∃ i : Nat, r = lattice1D p a i := by
  rw [cone_series]
  constructor
  · rintro ⟨xs, ok, rfl⟩
    have hxs := perm_replicate_of_only_a xs (fun k hk => (huniq k).mp (ok k hk))
    exact ⟨xs.length, by unfold lattice1D; rw [← hxs]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨List.replicate i a, ?_, rfl⟩
    intro k hk
    rw [List.eq_of_mem_replicate hk]
    exact (huniq a).mpr rfl

/-- Infinite 2D lattice cone characterization for 2-rank roots. -/
theorem cone_eq_lattice2D {p : Pos} {a b : Rank}
    (htwo : ∀ k, Allowed p k ↔ k = a ∨ k = b) (r : Pos) :
    Cone p r ↔ ∃ i j : Nat, r = lattice2D p a b i j := by
  rw [cone_series]
  constructor
  · rintro ⟨xs, ok, rfl⟩
    obtain ⟨i, j, hp⟩ := perm_split_ab xs (fun k hk => (htwo k).mp (ok k hk))
    refine ⟨i, j, ?_⟩
    unfold lattice2D
    apply series_profiles p
    intro c
    exact List.Perm.map (fun k : Rank => k c) hp
  · rintro ⟨i, j, rfl⟩
    refine ⟨List.replicate i a ++ List.replicate j b, ?_, rfl⟩
    intro k hk
    rcases List.mem_append.mp hk with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; exact (htwo a).mpr (Or.inl rfl)
    · rw [List.eq_of_mem_replicate h2]; exact (htwo b).mpr (Or.inr rfl)

theorem lattice2D_zero (p : Pos) (a b : Rank) : lattice2D p a b 0 0 = p := by
  simp [lattice2D, series_nil]

theorem lattice2D_height (p : Pos) (a b : Rank) (i j : Nat) :
    (lattice2D p a b i j).h = p.h + 2 * (i + j) := by
  simp [lattice2D, series]

theorem lattice2D_step_a (p : Pos) {a b : Rank} (h : Below a b) (i j : Nat) :
    stretch (lattice2D p a b i j) a = lattice2D p a b (i + 1) j := by
  have hpush : (fun c => (warp (profile c (List.replicate i a ++ List.replicate j b))).push (a c)) = a := by
    funext c
    simp only [profile, List.map_append, List.map_replicate]
    rw [warp_replicate_ab_push (h c) i j (a c)]
    simp
  have hs := series_append_singleton p (List.replicate i a ++ List.replicate j b) a
  rw [hpush] at hs
  rw [lattice2D, ← hs]
  apply series_profiles p
  intro c
  have hp : ((List.replicate i a ++ List.replicate j b) ++ [a]).Perm
      (List.replicate (i + 1) a ++ List.replicate j b) := by
    have h1 : ((List.replicate i a ++ List.replicate j b) ++ [a]).Perm
        (a :: (List.replicate i a ++ List.replicate j b)) := List.perm_append_singleton a _
    simpa [List.replicate_succ] using h1
  exact List.Perm.map (fun k : Rank => k c) hp

theorem lattice2D_step_b (p : Pos) {a b : Rank} (h : Below a b) (i j : Nat) :
    stretch (lattice2D p a b i j) (rankB a b i) = lattice2D p a b i (j + 1) := by
  have hpush : (fun c => (warp (profile c (List.replicate i a ++ List.replicate j b))).push (b c)) =
      rankB a b i := by
    funext c
    simp only [profile, List.map_append, List.map_replicate]
    rw [warp_replicate_ab_push (h c) i j (b c)]
    unfold rankB
    by_cases hba : b c ≤ a c <;> simp [hba]
  have hs := series_append_singleton p (List.replicate i a ++ List.replicate j b) b
  rw [hpush] at hs
  unfold lattice2D
  rw [← hs, List.append_assoc, ← List.replicate_succ']

/-- At EVERY 2D lattice point `(i, j)` (`i, j : Nat`), the exact set of allowed ranks is `{a, rankB a b i}`. -/
theorem lattice2D_allowed_iff {p : Pos} {a b : Rank} (h : Below a b)
    (htwo : ∀ k, Allowed p k ↔ k = a ∨ k = b) (i j : Nat) :
    ∀ z, Allowed (lattice2D p a b i j) z ↔ z = a ∨ z = rankB a b i := by
  induction j with
  | zero =>
    induction i with
    | zero =>
      intro z
      rw [lattice2D_zero, rankB_zero]
      exact htwo z
    | succ i ih =>
      intro z
      have ha : Allowed (lattice2D p a b i 0) a := (ih a).mpr (Or.inl rfl)
      rw [← lattice2D_step_a p h i 0, allowed_stretch_iff ha]
      constructor
      · rintro ⟨r, hr, hrz⟩
        rcases (ih r).mp hr with hra | hrb
        · exact Or.inl (by rw [← hrz, hra, imageRank_self])
        · exact Or.inr (by rw [← hrz, hrb, imageRank_a_rankB h i])
      · rintro (hza | hzb)
        · exact ⟨a, ha, by rw [hza, imageRank_self]⟩
        · exact ⟨rankB a b i, (ih _).mpr (Or.inr rfl), by rw [hzb, imageRank_a_rankB h i]⟩
  | succ j ih =>
    intro z
    have hb : Allowed (lattice2D p a b i j) (rankB a b i) := (ih _).mpr (Or.inr rfl)
    rw [← lattice2D_step_b p h i j, allowed_stretch_iff hb]
    constructor
    · rintro ⟨r, hr, hrz⟩
      rcases (ih r).mp hr with hra | hrb
      · exact Or.inl (by rw [← hrz, hra, imageRank_rankB_a h i])
      · exact Or.inr (by rw [← hrz, hrb, imageRank_rankB_self])
    · rintro (hza | hzb)
      · exact ⟨a, (ih a).mpr (Or.inl rfl), by rw [hza, imageRank_rankB_a h i]⟩
      · exact ⟨rankB a b i, hb, by rw [hzb, imageRank_rankB_self]⟩

/-- Commutation holds at EVERY point `(i, j)` of the infinite 2D lattice. -/
theorem lattice2D_commute (p : Pos) {a b : Rank} (h : Below a b) (i j : Nat) :
    stretch (stretch (lattice2D p a b i j) a) (rankB a b (i + 1)) =
      stretch (stretch (lattice2D p a b i j) (rankB a b i)) a := by
  rw [← imageRank_a_rankB h i]
  exact stretch_commute_of_rank_le (lattice2D p a b i j) (below_rankB h i)

/-- Exact affine counter law for EVERY column `c` at EVERY 2D lattice point `(i, j)`. -/
theorem lattice2D_col_top (p : Pos) {a b : Rank} (h : Below a b) (i j : Nat) (c : Col) :
    ((lattice2D p a b i j).col c).top =
      if (p.col c).top ≤ a c then (p.col c).top
      else if (p.col c).top ≤ b c then (p.col c).top + 2 * i
      else (p.col c).top + 2 * i + 2 * j := by
  simp only [lattice2D, series, evalAxis, profile, List.map_append, List.map_replicate]
  exact warp_replicate_ab_push (h c) i j (p.col c).top

/-! ## Section 5: Packed `Rep` Mirror, Soundness Bridge, and Boolean Checkers -/

def stretchColP (s : PackedCol) (a : Nat) : PackedCol :=
  bif Nat.ble a s.len then ⟨s.len + 2, (s.black &&& lowBits a) ||| ((s.black >>> (a - 2)) <<< a)⟩ else s

def stretchRepP (p : Rep) (k : Rank) : Rep :=
  ⟨p.h + 2, fun c => stretchColP (p.cols c) (k c)⟩

private theorem rep_pos_col_top (p : Rep) (c : Col) :
    (p.pos.col c).top = (p.cols c).len + 1 := rfl

private theorem rep_pos_col_read_zero (p : Rep) (c : Col) :
    (p.pos.col c).read 0 = .floor := rfl

private theorem rep_pos_col_read_succ (p : Rep) (c : Col) (y : Nat) :
    (p.pos.col c).read (y + 1) =
      if y < (p.cols c).len then .stone (!((p.cols c).black.testBit y)) else .air := rfl

private theorem lowBits_testBit (n y : Nat) : (lowBits n).testBit y = decide (y < n) := by
  unfold lowBits
  change (2 ^ n - 1).testBit y = decide (y < n)
  rw [Nat.testBit_two_pow_sub_one]

/-- Exact semantic bridge: `stretchRepP p k` agrees with `GapTransport.stretch p.pos k`
    for every `p : Rep` and every allowed rank `k` (`Allowed p.pos k`). -/
theorem stretchRepP_pos {p : Rep} {k : Rank} (hk : Allowed p.pos k) :
    (stretchRepP p k).pos = stretch p.pos k := by
  obtain ⟨u, b⟩ := hk
  apply Pos.ext
  · rfl
  · funext c
    obtain ⟨_, two, _, kind⟩ := b.band c
    have ne_top : k c ≠ (p.cols c).len + 1 := by
      rw [rep_pos_col_top] at kind
      rcases kind with ⟨lt, _⟩ | ⟨eq, _⟩ <;> omega
    apply Axis.ext
    · simp only [stretch, cutAxis, stretchRepP, stretchColP, rep_pos_col_top]
      unfold up
      by_cases le : k c ≤ (p.cols c).len
      · rw [Nat.ble_eq_true_of_le le, Bool.cond_true]
        have hnot : ¬ ((p.cols c).len + 1 ≤ k c) := by omega
        simp [hnot]
      · have hbf : Nat.ble (k c) (p.cols c).len = false := by
          rw [Bool.eq_false_iff]; intro h; exact le (Nat.le_of_ble_eq_true h)
        rw [hbf, Bool.cond_false]
        have hle : (p.cols c).len + 1 ≤ k c := by omega
        simp [hle]
    · funext y
      simp only [stretch, cutAxis]
      by_cases le : k c ≤ (p.cols c).len
      · have hbt : Nat.ble (k c) (p.cols c).len = true := Nat.ble_eq_true_of_le le
        rcases y with _ | y
        · simp [rep_pos_col_read_zero, down]
        · rw [rep_pos_col_read_succ]
          simp only [stretchRepP, stretchColP, hbt, Bool.cond_true]
          by_cases ya : y + 1 ≤ k c
          · have hdown : down (k c) (y + 1) = y + 1 := by unfold down; simp [ya]
            rw [hdown, rep_pos_col_read_succ]
            have hyl1 : y < (p.cols c).len := by omega
            have hyl2 : y < (p.cols c).len + 2 := by omega
            simp only [hyl1, hyl2, ↓reduceIte]
            have hbit : (((p.cols c).black &&& lowBits (k c)) ||| (((p.cols c).black >>> (k c - 2)) <<< k c)).testBit y =
                (p.cols c).black.testBit y := by
              simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, lowBits_testBit,
                show y < k c by omega, show ¬ k c ≤ y by omega]
            rw [hbit]
          · obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
            have hdown : down (k c) (z + 2 + 1) = z + 1 := by unfold down; split <;> omega
            rw [hdown, rep_pos_col_read_succ]
            by_cases zl : z < (p.cols c).len
            · have zl2 : z + 2 < (p.cols c).len + 2 := by omega
              simp only [zl, zl2, ↓reduceIte]
              have hbit : (((p.cols c).black &&& lowBits (k c)) ||| (((p.cols c).black >>> (k c - 2)) <<< k c)).testBit (z + 2) =
                  (p.cols c).black.testBit z := by
                simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
                  lowBits_testBit, show ¬ (z + 2 < k c) by omega,
                  show k c ≤ z + 2 by omega, show k c - 2 + (z + 2 - k c) = z by omega]
              rw [hbit]
            · have zl2 : ¬ (z + 2 < (p.cols c).len + 2) := by omega
              simp [zl, zl2]
      · have hbf : Nat.ble (k c) (p.cols c).len = false := by
          rw [Bool.eq_false_iff]; intro h; exact le (Nat.le_of_ble_eq_true h)
        have hkgt : (p.cols c).len + 1 < k c := by omega
        by_cases ya : y ≤ k c
        · have hdown : down (k c) y = y := by unfold down; simp [ya]
          rw [hdown]
          rcases y with _ | y
          · simp [rep_pos_col_read_zero]
          · simp [rep_pos_col_read_succ, stretchRepP, stretchColP, le]
        · obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
          have hdown : down (k c) (z + 3) = z + 1 := by unfold down; split <;> omega
          rw [hdown, show z + 3 = (z + 2) + 1 by omega, rep_pos_col_read_succ, rep_pos_col_read_succ]
          simp only [stretchRepP, stretchColP, hbf, Bool.cond_false]
          have h1 : ¬ (z + 2 < (p.cols c).len) := by omega
          have h2 : ¬ (z < (p.cols c).len) := by omega
          simp [h1, h2]

def colEqBool (s t : PackedCol) : Bool :=
  Nat.beq s.len t.len && Nat.beq (s.black &&& lowBits s.len) (t.black &&& lowBits t.len)

def repEqBool (p q : Rep) : Bool :=
  Nat.beq p.h q.h && (List.finRange 6).all fun c => colEqBool (p.cols c) (q.cols c)

theorem repEqBool_sound {p q : Rep} (h : repEqBool p q = true) : p.pos = q.pos := by
  simp only [repEqBool, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨hh, hcols⟩ := h
  apply Pos.ext
  · exact hh
  · funext c
    have hc := hcols c (List.mem_finRange c)
    simp only [colEqBool, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨hlen, hmask⟩ := hc
    apply Axis.ext
    · simp [rep_pos_col_top, hlen]
    · funext y
      rcases y with _ | y
      · rfl
      · simp only [rep_pos_col_read_succ, hlen]
        by_cases hy : y < (q.cols c).len
        · simp only [hy, ↓reduceIte]
          have h1 := congrArg (fun n => n.testBit y) hmask
          simp [Nat.testBit_and, lowBits_testBit, hlen, hy] at h1
          rw [h1]
        · simp [hy]

def rankEqBool (a b : Rank) : Bool :=
  (List.finRange 6).all fun c => Nat.beq (a c) (b c)

theorem rankEqBool_sound {a b : Rank} (h : rankEqBool a b = true) : a = b := by
  funext c
  simp only [rankEqBool, List.all_eq_true, Nat.beq_eq] at h
  exact h c (List.mem_finRange c)

def rankListEq : List Rank → List Rank → Bool
  | [], [] => true
  | x :: xs, y :: ys => rankEqBool x y && rankListEq xs ys
  | _, _ => false

theorem rankListEq_sound : ∀ {xs ys : List Rank}, rankListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [rankListEq, Bool.and_eq_true] at h
    rw [rankEqBool_sound h.1, rankListEq_sound h.2]
  | [], _ :: _, h => by simp [rankListEq] at h
  | _ :: _, [], h => by simp [rankListEq] at h

def belowCheck (a b : Rank) : Bool :=
  (List.finRange 6).all fun c => Nat.ble (a c) (b c)

theorem belowCheck_sound {a b : Rank} (h : belowCheck a b = true) : Below a b := by
  intro c
  simp only [belowCheck, List.all_eq_true] at h
  exact Nat.le_of_ble_eq_true (h c (List.mem_finRange c))

def checkTransportRoot (p : Rep) : Bool :=
  let rs := allowedRanksP p
  rs.all fun k => rankListEq (allowedRanksP (stretchRepP p k)) (rs.map (imageRank k))

def checkCommuteRoot (p : Rep) : Bool :=
  match allowedRanksP p with
  | [a, b] =>
    belowCheck a b &&
      repEqBool (stretchRepP (stretchRepP p a) (imageRank a b)) (stretchRepP (stretchRepP p b) a)
  | _ => true

def checkRankClass12 (p : Rep) : Bool :=
  let n := (allowedRanksP p).length
  Nat.beq n 1 || Nat.beq n 2

theorem checkTransportRoot_sound {p : Rep} (ok : checkTransportRoot p = true) :
    ∀ k, Allowed p.pos k → allowedRanks (stretch p.pos k) = (allowedRanks p.pos).map (imageRank k) := by
  intro k hk
  simp only [checkTransportRoot, List.all_eq_true] at ok
  have hmem : k ∈ allowedRanksP p := mem_allowedRanksP_iff.mpr hk
  have heq := rankListEq_sound (ok k hmem)
  rw [allowedRanksP_eq, stretchRepP_pos hk, allowedRanksP_eq] at heq
  exact heq

theorem checkCommuteRoot_sound {p : Rep} {a b : Rank}
    (ok : checkCommuteRoot p = true) (hr : allowedRanks p.pos = [a, b]) :
    Below a b ∧ stretch (stretch p.pos a) (imageRank a b) = stretch (stretch p.pos b) a := by
  have hrp : allowedRanksP p = [a, b] := (allowedRanksP_eq p).trans hr
  simp only [checkCommuteRoot, hrp, Bool.and_eq_true] at ok
  have hle : Below a b := belowCheck_sound ok.1
  exact ⟨hle, stretch_commute_of_rank_le p.pos hle⟩

/-! ## Section 6: All 516 Mode B Roots & `decide +kernel` Certificates (661 Transport / 145 Two-Rank) -/

def modeBBlock0 : List Rep := [
  ⟨14, six ⟨1,1⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨1,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_1
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_2
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_3
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_4
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,5⟩ ⟨10,170⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_5
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,5⟩ ⟨12,1194⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_6
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_7
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_8
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_9
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_10
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_11
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_12
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_13
  ⟨14, six ⟨8,85⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_14
  ⟨14, six ⟨9,85⟩ ⟨14,5461⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_15
  ⟨14, six ⟨8,85⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_16
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_17
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_18
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_19
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_20
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_21
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_22
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_23
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_24
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨2,1⟩ ⟨13,2218⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_25
  ⟨14, six ⟨3,3⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨5,21⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_26
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨4,5⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_27
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,1⟩ ⟨14,10410⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_28
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,10410⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_29
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_30
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_31
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,5⟩ ⟨10,170⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_32
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,5⟩ ⟨12,1194⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_33
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_34
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_35
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_36
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_37
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_38
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_39
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_40
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_41
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_42
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_43
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_44
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_45
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨13,2218⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_46
  ⟨14, six ⟨3,3⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨5,21⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_47
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨4,5⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_48
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,1⟩ ⟨14,10410⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_49
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,10410⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_50
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_51
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_52
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,5⟩ ⟨10,170⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_53
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,5⟩ ⟨12,1194⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_54
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_55
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_56
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_57
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_58
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_59
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_60
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_61
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_62
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_63
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_64
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩ -- p10_c3_h10_65
]

def modeBBlock1 : List Rep := [
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_66
  ⟨14, six ⟨4,5⟩ ⟨10,341⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_67
  ⟨14, six ⟨4,5⟩ ⟨12,1365⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_68
  ⟨14, six ⟨4,5⟩ ⟨14,5461⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_69
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨2,1⟩⟩, -- p10_c3_h10_70
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨2,1⟩⟩, -- p10_c3_h10_71
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_72
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨2,1⟩⟩, -- p10_c3_h10_73
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_74
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_75
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_76
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_77
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_78
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_79
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_80
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_81
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_82
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_83
  ⟨14, six ⟨3,3⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨5,21⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_84
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨4,5⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_85
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,10410⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_86
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_87
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_88
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_89
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_90
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_91
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_92
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_93
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_94
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_95
  ⟨14, six ⟨3,3⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨5,21⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_96
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨4,5⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_97
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,10410⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_98
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨13,2218⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_99
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_100
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_101
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_102
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_103
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_104
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_105
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_106
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_107
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨14,5461⟩ ⟨0,0⟩⟩, -- p10_c3_h10_108
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨12,1365⟩ ⟨0,0⟩⟩, -- p10_c3_h10_109
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_110
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨0,0⟩⟩, -- p10_c3_h10_111
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_112
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_113
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_114
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_115
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_116
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_117
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_118
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_119
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_120
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨6,21⟩⟩, -- p10_c3_h10_121
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_122
  ⟨14, six ⟨6,23⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨6,21⟩⟩, -- p10_c3_h10_123
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨6,21⟩ ⟨6,21⟩⟩, -- p10_c3_h10_124
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨6,23⟩⟩, -- p10_c3_h10_125
  ⟨14, six ⟨6,23⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨6,21⟩⟩, -- p10_c3_h10_126
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨6,21⟩ ⟨6,21⟩⟩, -- p10_c3_h10_127
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨6,21⟩⟩, -- p10_c3_h10_128
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨8,85⟩⟩, -- p10_c3_h10_129
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨6,21⟩⟩ -- p10_c3_h10_130
]

def modeBBlock2 : List Rep := [
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨4,7⟩⟩, -- p10_c3_h10_131
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨4,7⟩⟩, -- p10_c3_h10_132
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨8,85⟩ ⟨6,21⟩⟩, -- p10_c3_h10_133
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨6,21⟩ ⟨7,21⟩⟩, -- p10_c3_h10_134
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨7,53⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_135
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_136
  ⟨14, six ⟨9,149⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_137
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨6,21⟩ ⟨6,21⟩⟩, -- p10_c3_h10_138
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨7,53⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_139
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_140
  ⟨14, six ⟨9,149⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_141
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_142
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_143
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_144
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_145
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_146
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_147
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_148
  ⟨14, six ⟨6,23⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_149
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨6,21⟩ ⟨4,5⟩⟩, -- p10_c3_h10_150
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_151
  ⟨14, six ⟨6,23⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_152
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨6,21⟩ ⟨4,5⟩⟩, -- p10_c3_h10_153
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_154
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨4,5⟩⟩, -- p10_c3_h10_155
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_156
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_157
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_158
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_159
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨6,21⟩ ⟨7,37⟩⟩, -- p10_c3_h10_160
  ⟨14, six ⟨9,151⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨6,21⟩ ⟨7,37⟩⟩, -- p10_c3_h10_161
  ⟨14, six ⟨7,37⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨7,23⟩⟩, -- p10_c3_h10_162
  ⟨14, six ⟨9,165⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨7,23⟩⟩, -- p10_c3_h10_163
  ⟨14, six ⟨7,37⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_164
  ⟨14, six ⟨9,165⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_165
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨8,85⟩ ⟨5,5⟩⟩, -- p10_c3_h10_166
  ⟨14, six ⟨7,23⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨8,85⟩ ⟨5,5⟩⟩, -- p10_c3_h10_167
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨5,21⟩ ⟨6,21⟩ ⟨5,5⟩⟩, -- p10_c3_h10_168
  ⟨14, six ⟨5,5⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_169
  ⟨14, six ⟨7,37⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_170
  ⟨14, six ⟨9,165⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_171
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_172
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨6,21⟩ ⟨4,5⟩⟩, -- p10_c3_h10_173
  ⟨14, six ⟨5,5⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_174
  ⟨14, six ⟨7,37⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_175
  ⟨14, six ⟨9,165⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_176
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_177
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_178
  ⟨14, six ⟨8,85⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_179
  ⟨14, six ⟨8,85⟩ ⟨8,85⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_180
  ⟨14, six ⟨9,85⟩ ⟨8,85⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_181
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨7,53⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_182
  ⟨14, six ⟨7,21⟩ ⟨8,85⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_183
  ⟨14, six ⟨9,149⟩ ⟨6,21⟩ ⟨5,21⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_184
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_185
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_186
  ⟨14, six ⟨8,85⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_187
  ⟨14, six ⟨9,85⟩ ⟨10,341⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_189
  ⟨14, six ⟨8,85⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_190
  ⟨14, six ⟨9,85⟩ ⟨12,1365⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_192
  ⟨14, six ⟨10,341⟩ ⟨12,1365⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_193
  ⟨14, six ⟨10,341⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_194
  ⟨14, six ⟨12,1365⟩ ⟨10,341⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_195
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_196
  ⟨14, six ⟨10,341⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩ -- p10_c3_h10_197
]

def modeBBlock3 : List Rep := [
  ⟨14, six ⟨12,1365⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_198
  ⟨14, six ⟨14,5461⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_199
  ⟨14, six ⟨14,5461⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_200
  ⟨14, six ⟨14,5461⟩ ⟨8,85⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_201
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_202
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_203
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_204
  ⟨14, six ⟨6,21⟩ ⟨8,85⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_205
  ⟨14, six ⟨8,85⟩ ⟨6,21⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_206
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_207
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_208
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_209
  ⟨14, six ⟨6,23⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_210
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨6,21⟩ ⟨2,1⟩⟩, -- p10_c3_h10_211
  ⟨14, six ⟨11,343⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_212
  ⟨14, six ⟨4,5⟩ ⟨8,85⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨1,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_215
  ⟨14, six ⟨2,3⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_216
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_217
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_218
  ⟨14, six ⟨6,23⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_219
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨6,21⟩ ⟨2,1⟩⟩, -- p10_c3_h10_220
  ⟨14, six ⟨11,343⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_221
  ⟨14, six ⟨14,5463⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨9,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_222
  ⟨14, six ⟨14,5463⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_223
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_224
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_225
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_226
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨2,1⟩⟩, -- p10_c3_h10_227
  ⟨14, six ⟨11,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_228
  ⟨14, six ⟨11,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨10,341⟩ ⟨3,5⟩⟩, -- p10_c3_h10_229
  ⟨14, six ⟨13,1367⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_230
  ⟨14, six ⟨14,5463⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨3,5⟩⟩, -- p10_c3_h10_231
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨4,5⟩⟩, -- p10_c3_h10_232
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨2,1⟩⟩, -- p10_c3_h10_233
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨6,23⟩⟩, -- p10_c3_h10_234
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_235
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨1,1⟩ ⟨4,7⟩⟩, -- p10_c3_h10_236
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_237
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_238
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_239
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_240
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_241
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_242
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_243
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_244
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_245
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_246
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_247
  ⟨14, six ⟨10,343⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_248
  ⟨14, six ⟨12,1367⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_249
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_251
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,23⟩⟩, -- p10_c3_h10_252
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨6,23⟩⟩, -- p10_c3_h10_253
  ⟨12, six ⟨7,85⟩ ⟨4,5⟩ ⟨3,1⟩ ⟨12,1322⟩ ⟨6,21⟩ ⟨6,23⟩⟩, -- p10_c3_h10_254
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_255
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_256
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_257
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨6,21⟩⟩, -- p10_c3_h10_258
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨4,7⟩⟩, -- p10_c3_h10_259
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_260
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_261
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_262
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_263
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,85⟩ ⟨2,3⟩⟩, -- p10_c3_h10_264
  ⟨14, six ⟨6,21⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,85⟩ ⟨2,3⟩⟩ -- p10_c3_h10_265
]

def modeBBlock4 : List Rep := [
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨6,21⟩ ⟨2,3⟩⟩, -- p10_c3_h10_266
  ⟨14, six ⟨9,341⟩ ⟨4,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_267
  ⟨12, six ⟨7,85⟩ ⟨4,5⟩ ⟨3,1⟩ ⟨12,1322⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_268
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_269
  ⟨14, six ⟨10,341⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,7⟩⟩, -- p10_c3_h10_270
  ⟨14, six ⟨10,341⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨4,5⟩ ⟨4,7⟩⟩, -- p10_c3_h10_271
  ⟨14, six ⟨11,341⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨5,21⟩ ⟨2,3⟩⟩, -- p10_c3_h10_272
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_278
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_279
  ⟨14, six ⟨2,3⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_280
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨10,341⟩ ⟨2,3⟩⟩, -- p10_c3_h10_281
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨12,1365⟩ ⟨2,3⟩⟩, -- p10_c3_h10_282
  ⟨14, six ⟨8,87⟩ ⟨12,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_283
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨12,1365⟩ ⟨2,3⟩⟩, -- p10_c3_h10_284
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨14,5461⟩ ⟨2,3⟩⟩, -- p10_c3_h10_285
  ⟨14, six ⟨4,7⟩ ⟨12,1365⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_287
  ⟨14, six ⟨8,87⟩ ⟨12,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_288
  ⟨14, six ⟨4,7⟩ ⟨10,341⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_289
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_290
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_291
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_292
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_293
  ⟨14, six ⟨11,343⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_295
  ⟨14, six ⟨13,1367⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_297
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_300
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_301
  ⟨14, six ⟨10,343⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨3,5⟩⟩, -- p10_c3_h10_302
  ⟨14, six ⟨12,1367⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨4,1⟩ ⟨3,5⟩ ⟨3,5⟩⟩, -- p10_c3_h10_303
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_305
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_306
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_307
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_308
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_309
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_310
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_311
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_312
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_313
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_314
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_315
  ⟨14, six ⟨4,5⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_316
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_317
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_318
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_319
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_320
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_321
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_322
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_323
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_324
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_325
  ⟨14, six ⟨2,3⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_326
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_327
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_328
  ⟨14, six ⟨6,23⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_329
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨6,21⟩ ⟨0,0⟩⟩, -- p10_c3_h10_330
  ⟨14, six ⟨14,5463⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_331
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_332
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_333
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_334
  ⟨14, six ⟨10,343⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_335
  ⟨14, six ⟨12,1367⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_336
  ⟨14, six ⟨14,5463⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_337
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_338
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_339
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_340
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩ -- p10_c3_h10_341
]

def modeBBlock5 : List Rep := [
  ⟨14, six ⟨2,3⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_342
  ⟨14, six ⟨2,3⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_343
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_344
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_345
  ⟨14, six ⟨6,23⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_346
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨6,21⟩ ⟨0,0⟩⟩, -- p10_c3_h10_347
  ⟨14, six ⟨14,5463⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_348
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_349
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_350
  ⟨14, six ⟨6,23⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_351
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨0,0⟩⟩, -- p10_c3_h10_352
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩, -- p10_c3_h10_353
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_354
  ⟨14, six ⟨2,3⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_355
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_356
  ⟨14, six ⟨8,87⟩ ⟨1,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_357
  ⟨14, six ⟨10,343⟩ ⟨1,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_358
  ⟨12, six ⟨11,343⟩ ⟨1,1⟩ ⟨12,1322⟩ ⟨3,1⟩ ⟨3,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_359
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_361
  ⟨12, six ⟨7,87⟩ ⟨1,0⟩ ⟨12,1322⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_362
  ⟨14, six ⟨2,3⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_363
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_364
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_365
  ⟨14, six ⟨2,3⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_366
  ⟨14, six ⟨4,7⟩ ⟨1,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_367
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨2,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_368
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_369
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨10,170⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_370
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨12,1194⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_371
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_372
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_373
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨6,21⟩⟩, -- p10_c3_h10_374
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_375
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨4,5⟩⟩, -- p10_c3_h10_376
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5418⟩ ⟨1,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_377
  ⟨14, six ⟨10,341⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨1,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_378
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_381
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_382
  ⟨14, six ⟨11,343⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨3,5⟩⟩, -- p10_c3_h10_383
  ⟨14, six ⟨13,1367⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨3,5⟩⟩, -- p10_c3_h10_384
  ⟨14, six ⟨14,5463⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨4,5⟩⟩, -- p10_c3_h10_385
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_386
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_387
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_388
  ⟨14, six ⟨4,5⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_389
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨6,23⟩⟩, -- p10_c3_h10_390
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨6,23⟩⟩, -- p10_c3_h10_391
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨6,21⟩⟩, -- p10_c3_h10_392
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨6,21⟩⟩, -- p10_c3_h10_393
  ⟨14, six ⟨10,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨10,341⟩⟩, -- p10_c3_h10_394
  ⟨14, six ⟨10,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨8,85⟩⟩, -- p10_c3_h10_395
  ⟨14, six ⟨12,1367⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨8,85⟩⟩, -- p10_c3_h10_396
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨8,85⟩⟩, -- p10_c3_h10_397
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨4,5⟩⟩, -- p10_c3_h10_398
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨4,5⟩⟩, -- p10_c3_h10_399
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨4,5⟩⟩, -- p10_c3_h10_400
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_401
  ⟨14, six ⟨8,85⟩ ⟨3,5⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_402
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_403
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨2,3⟩⟩, -- p10_c3_h10_404
  ⟨14, six ⟨9,85⟩ ⟨0,0⟩ ⟨3,5⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_405
  ⟨14, six ⟨8,85⟩ ⟨4,5⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_406
  ⟨14, six ⟨8,85⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_407
  ⟨14, six ⟨10,341⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_408
  ⟨14, six ⟨10,341⟩ ⟨4,5⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩ -- p10_c3_h10_409
]

def modeBBlock6 : List Rep := [
  ⟨14, six ⟨12,1365⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_410
  ⟨14, six ⟨12,1365⟩ ⟨4,5⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_411
  ⟨14, six ⟨14,5461⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨4,7⟩⟩, -- p10_c3_h10_412
  ⟨14, six ⟨14,5461⟩ ⟨0,0⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨8,87⟩⟩, -- p10_c3_h10_413
  ⟨14, six ⟨14,5461⟩ ⟨4,5⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨0,0⟩ ⟨2,3⟩⟩, -- p10_c3_h10_414
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_415
  ⟨14, six ⟨8,85⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨6,23⟩⟩, -- p10_c3_h10_416
  ⟨14, six ⟨8,85⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨6,21⟩ ⟨6,23⟩⟩, -- p10_c3_h10_417
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨6,21⟩⟩, -- p10_c3_h10_418
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨6,21⟩⟩, -- p10_c3_h10_419
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨6,21⟩⟩, -- p10_c3_h10_420
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨4,5⟩⟩, -- p10_c3_h10_421
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨4,5⟩⟩, -- p10_c3_h10_422
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨4,5⟩⟩, -- p10_c3_h10_423
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,85⟩ ⟨2,3⟩⟩, -- p10_c3_h10_424
  ⟨14, six ⟨6,21⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,85⟩ ⟨2,3⟩⟩, -- p10_c3_h10_425
  ⟨14, six ⟨8,85⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨6,21⟩ ⟨2,3⟩⟩, -- p10_c3_h10_426
  ⟨14, six ⟨8,85⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_427
  ⟨14, six ⟨11,341⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨5,21⟩ ⟨2,3⟩⟩, -- p10_c3_h10_429
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_433
  ⟨14, six ⟨2,3⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_434
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨10,341⟩ ⟨2,3⟩⟩, -- p10_c3_h10_435
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨12,1365⟩ ⟨2,3⟩⟩, -- p10_c3_h10_436
  ⟨14, six ⟨4,7⟩ ⟨12,1365⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_438
  ⟨14, six ⟨8,87⟩ ⟨12,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_439
  ⟨14, six ⟨4,7⟩ ⟨10,341⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_441
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_442
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_443
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_444
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_445
  ⟨14, six ⟨11,343⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_447
  ⟨14, six ⟨13,1367⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_449
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_451
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_452
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_453
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_454
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_455
  ⟨14, six ⟨11,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨3,5⟩⟩, -- p10_c3_h10_456
  ⟨14, six ⟨10,343⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_457
  ⟨14, six ⟨13,1367⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨3,5⟩⟩, -- p10_c3_h10_458
  ⟨14, six ⟨12,1367⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_459
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨2,1⟩⟩, -- p10_c3_h10_460
  ⟨14, six ⟨14,5463⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨3,5⟩⟩, -- p10_c3_h10_475
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨12,1194⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_476
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_477
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_478
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_479
  ⟨14, six ⟨4,5⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨10,170⟩ ⟨4,5⟩ ⟨2,3⟩⟩, -- p10_c3_h10_480
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_481
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_482
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨2,1⟩⟩, -- p10_c3_h10_483
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨2,1⟩⟩, -- p10_c3_h10_484
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨14,5290⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_485
  ⟨14, six ⟨8,87⟩ ⟨1,0⟩ ⟨14,5418⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_486
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨12,1194⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_487
  ⟨14, six ⟨4,7⟩ ⟨1,0⟩ ⟨10,170⟩ ⟨3,5⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_488
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_489
  ⟨14, six ⟨8,87⟩ ⟨7,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨7,43⟩⟩, -- p10_c3_h10_490
  ⟨14, six ⟨8,43⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,149⟩ ⟨6,23⟩⟩, -- p10_c3_h10_491
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨7,21⟩ ⟨6,23⟩⟩, -- p10_c3_h10_492
  ⟨14, six ⟨7,23⟩ ⟨8,149⟩ ⟨14,5418⟩ ⟨5,9⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_493
  ⟨14, six ⟨7,23⟩ ⟨8,149⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_494
  ⟨14, six ⟨8,87⟩ ⟨7,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_495
  ⟨14, six ⟨7,23⟩ ⟨8,149⟩ ⟨14,5418⟩ ⟨5,9⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_496
  ⟨14, six ⟨7,23⟩ ⟨8,149⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩ -- p10_c3_h10_497
]

def modeBBlock7 : List Rep := [
  ⟨14, six ⟨8,87⟩ ⟨7,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_498
  ⟨14, six ⟨4,3⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,149⟩ ⟨2,3⟩⟩, -- p10_c3_h10_499
  ⟨14, six ⟨6,11⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,149⟩ ⟨2,3⟩⟩, -- p10_c3_h10_500
  ⟨14, six ⟨8,43⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,149⟩ ⟨2,3⟩⟩, -- p10_c3_h10_501
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨7,21⟩ ⟨2,3⟩⟩, -- p10_c3_h10_502
  ⟨14, six ⟨2,3⟩ ⟨9,149⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_503
  ⟨14, six ⟨7,23⟩ ⟨8,149⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_504
  ⟨14, six ⟨8,87⟩ ⟨7,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_505
  ⟨14, six ⟨2,3⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_506
  ⟨14, six ⟨4,7⟩ ⟨13,2389⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_509
  ⟨14, six ⟨4,7⟩ ⟨11,341⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_510
  ⟨14, six ⟨3,3⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨13,1365⟩ ⟨2,3⟩⟩, -- p10_c3_h10_511
  ⟨14, six ⟨8,87⟩ ⟨13,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨7,43⟩⟩, -- p10_c3_h10_512
  ⟨14, six ⟨8,87⟩ ⟨13,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_513
  ⟨14, six ⟨8,87⟩ ⟨13,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_514
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5290⟩ ⟨13,1365⟩ ⟨4,7⟩⟩, -- p10_c3_h10_515
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨13,1365⟩ ⟨2,3⟩⟩, -- p10_c3_h10_516
  ⟨14, six ⟨4,7⟩ ⟨13,1365⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_519
  ⟨14, six ⟨8,87⟩ ⟨13,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_520
  ⟨14, six ⟨4,7⟩ ⟨12,1365⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_522
  ⟨14, six ⟨8,87⟩ ⟨12,1365⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_523
  ⟨14, six ⟨4,7⟩ ⟨10,341⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_524
  ⟨14, six ⟨6,23⟩ ⟨8,85⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_525
  ⟨14, six ⟨8,87⟩ ⟨6,21⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_526
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_527
  ⟨14, six ⟨8,87⟩ ⟨5,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨7,43⟩⟩, -- p10_c3_h10_528
  ⟨14, six ⟨8,87⟩ ⟨7,37⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨7,43⟩⟩, -- p10_c3_h10_529
  ⟨14, six ⟨8,43⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨8,165⟩ ⟨6,23⟩⟩, -- p10_c3_h10_530
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨7,37⟩ ⟨6,23⟩⟩, -- p10_c3_h10_531
  ⟨14, six ⟨9,171⟩ ⟨1,1⟩ ⟨3,1⟩ ⟨14,5418⟩ ⟨5,5⟩ ⟨6,23⟩⟩, -- p10_c3_h10_532
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨5,9⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_533
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_534
  ⟨14, six ⟨8,87⟩ ⟨7,37⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_535
  ⟨14, six ⟨8,87⟩ ⟨5,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨5,11⟩⟩, -- p10_c3_h10_536
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨5,9⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_537
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_538
  ⟨14, six ⟨8,87⟩ ⟨7,37⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_539
  ⟨14, six ⟨8,87⟩ ⟨5,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨3,3⟩⟩, -- p10_c3_h10_540
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨5,9⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_541
  ⟨14, six ⟨7,23⟩ ⟨8,165⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_542
  ⟨14, six ⟨8,87⟩ ⟨7,37⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_543
  ⟨14, six ⟨8,87⟩ ⟨5,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨1,1⟩⟩, -- p10_c3_h10_544
  ⟨14, six ⟨8,87⟩ ⟨4,5⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_545
  ⟨14, six ⟨11,343⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_546
  ⟨14, six ⟨13,1367⟩ ⟨5,21⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_547
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨14,5290⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_549
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_550
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_551
  ⟨14, six ⟨8,87⟩ ⟨2,1⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_552
  ⟨14, six ⟨8,87⟩ ⟨0,0⟩ ⟨14,5418⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_553
  ⟨12, six ⟨9,87⟩ ⟨0,0⟩ ⟨12,1322⟩ ⟨2,1⟩ ⟨3,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_554
  ⟨14, six ⟨12,1367⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_555
  ⟨14, six ⟨14,5463⟩ ⟨0,0⟩ ⟨14,5290⟩ ⟨2,1⟩ ⟨4,5⟩ ⟨0,0⟩⟩, -- p10_c3_h10_556
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_557
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_558
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨12,1194⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_559
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨12,1194⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩, -- p10_c3_h10_560
  ⟨14, six ⟨2,3⟩ ⟨6,21⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_561
  ⟨14, six ⟨4,7⟩ ⟨4,5⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_562
  ⟨14, six ⟨4,7⟩ ⟨2,1⟩ ⟨10,170⟩ ⟨3,1⟩ ⟨1,1⟩ ⟨0,0⟩⟩, -- p10_c3_h10_563
  ⟨14, six ⟨4,7⟩ ⟨0,0⟩ ⟨10,170⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩ -- p10_c3_h10_564
]

def modeB516 : List Rep :=
  modeBBlock0 ++ modeBBlock1 ++ modeBBlock2 ++ modeBBlock3 ++ modeBBlock4 ++ modeBBlock5 ++ modeBBlock6 ++ modeBBlock7

theorem modeB516_length : modeB516.length = 516 := by decide +kernel

def blockRankSum (xs : List Rep) : Nat := (xs.map fun p => (allowedRanksP p).length).sum
def blockTwoRankCount (xs : List Rep) : Nat := (xs.filter fun p => Nat.beq (allowedRanksP p).length 2).length
def blockOneRankCount (xs : List Rep) : Nat := (xs.filter fun p => Nat.beq (allowedRanksP p).length 1).length

theorem block0_stats : blockRankSum modeBBlock0 = 77 ∧ blockOneRankCount modeBBlock0 = 53 ∧ blockTwoRankCount modeBBlock0 = 12 := by decide +kernel
theorem block0_rank12 : modeBBlock0.all checkRankClass12 = true := by decide +kernel
theorem block0_transport : modeBBlock0.all checkTransportRoot = true := by decide +kernel
theorem block0_commute : modeBBlock0.all checkCommuteRoot = true := by decide +kernel

theorem block1_stats : blockRankSum modeBBlock1 = 76 ∧ blockOneRankCount modeBBlock1 = 54 ∧ blockTwoRankCount modeBBlock1 = 11 := by decide +kernel
theorem block1_rank12 : modeBBlock1.all checkRankClass12 = true := by decide +kernel
theorem block1_transport : modeBBlock1.all checkTransportRoot = true := by decide +kernel
theorem block1_commute : modeBBlock1.all checkCommuteRoot = true := by decide +kernel

theorem block2_stats : blockRankSum modeBBlock2 = 71 ∧ blockOneRankCount modeBBlock2 = 59 ∧ blockTwoRankCount modeBBlock2 = 6 := by decide +kernel
theorem block2_rank12 : modeBBlock2.all checkRankClass12 = true := by decide +kernel
theorem block2_transport : modeBBlock2.all checkTransportRoot = true := by decide +kernel
theorem block2_commute : modeBBlock2.all checkCommuteRoot = true := by decide +kernel

theorem block3_stats : blockRankSum modeBBlock3 = 87 ∧ blockOneRankCount modeBBlock3 = 43 ∧ blockTwoRankCount modeBBlock3 = 22 := by decide +kernel
theorem block3_rank12 : modeBBlock3.all checkRankClass12 = true := by decide +kernel
theorem block3_transport : modeBBlock3.all checkTransportRoot = true := by decide +kernel
theorem block3_commute : modeBBlock3.all checkCommuteRoot = true := by decide +kernel

theorem block4_stats : blockRankSum modeBBlock4 = 91 ∧ blockOneRankCount modeBBlock4 = 39 ∧ blockTwoRankCount modeBBlock4 = 26 := by decide +kernel
theorem block4_rank12 : modeBBlock4.all checkRankClass12 = true := by decide +kernel
theorem block4_transport : modeBBlock4.all checkTransportRoot = true := by decide +kernel
theorem block4_commute : modeBBlock4.all checkCommuteRoot = true := by decide +kernel

theorem block5_stats : blockRankSum modeBBlock5 = 94 ∧ blockOneRankCount modeBBlock5 = 36 ∧ blockTwoRankCount modeBBlock5 = 29 := by decide +kernel
theorem block5_rank12 : modeBBlock5.all checkRankClass12 = true := by decide +kernel
theorem block5_transport : modeBBlock5.all checkTransportRoot = true := by decide +kernel
theorem block5_commute : modeBBlock5.all checkCommuteRoot = true := by decide +kernel

theorem block6_stats : blockRankSum modeBBlock6 = 87 ∧ blockOneRankCount modeBBlock6 = 43 ∧ blockTwoRankCount modeBBlock6 = 22 := by decide +kernel
theorem block6_rank12 : modeBBlock6.all checkRankClass12 = true := by decide +kernel
theorem block6_transport : modeBBlock6.all checkTransportRoot = true := by decide +kernel
theorem block6_commute : modeBBlock6.all checkCommuteRoot = true := by decide +kernel

theorem block7_stats : blockRankSum modeBBlock7 = 78 ∧ blockOneRankCount modeBBlock7 = 44 ∧ blockTwoRankCount modeBBlock7 = 17 := by decide +kernel
theorem block7_rank12 : modeBBlock7.all checkRankClass12 = true := by decide +kernel
theorem block7_transport : modeBBlock7.all checkTransportRoot = true := by decide +kernel
theorem block7_commute : modeBBlock7.all checkCommuteRoot = true := by decide +kernel


theorem modeB516_total_ranks_eq_661 : blockRankSum modeB516 = 661 := by
  simp only [modeB516, blockRankSum, List.map_append, List.sum_append]
  have h0 := block0_stats.1; have h1 := block1_stats.1; have h2 := block2_stats.1; have h3 := block3_stats.1
  have h4 := block4_stats.1; have h5 := block5_stats.1; have h6 := block6_stats.1; have h7 := block7_stats.1
  simp only [blockRankSum] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

theorem modeB516_1rank_count_eq_371 : blockOneRankCount modeB516 = 371 := by
  simp only [modeB516, blockOneRankCount, List.filter_append, List.length_append]
  have h0 := block0_stats.2.1; have h1 := block1_stats.2.1; have h2 := block2_stats.2.1; have h3 := block3_stats.2.1
  have h4 := block4_stats.2.1; have h5 := block5_stats.2.1; have h6 := block6_stats.2.1; have h7 := block7_stats.2.1
  simp only [blockOneRankCount] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

theorem modeB516_2rank_count_eq_145 : blockTwoRankCount modeB516 = 145 := by
  simp only [modeB516, blockTwoRankCount, List.filter_append, List.length_append]
  have h0 := block0_stats.2.2; have h1 := block1_stats.2.2; have h2 := block2_stats.2.2; have h3 := block3_stats.2.2
  have h4 := block4_stats.2.2; have h5 := block5_stats.2.2; have h6 := block6_stats.2.2; have h7 := block7_stats.2.2
  simp only [blockTwoRankCount] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

theorem modeB516_rank12_checked : modeB516.all checkRankClass12 = true := by
  simp only [modeB516, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨block0_rank12, block1_rank12⟩, block2_rank12⟩, block3_rank12⟩,
    block4_rank12⟩, block5_rank12⟩, block6_rank12⟩, block7_rank12⟩

theorem modeB516_transport_661_checked : modeB516.all checkTransportRoot = true := by
  simp only [modeB516, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨block0_transport, block1_transport⟩, block2_transport⟩, block3_transport⟩,
    block4_transport⟩, block5_transport⟩, block6_transport⟩, block7_transport⟩

theorem modeB516_commute_145_checked : modeB516.all checkCommuteRoot = true := by
  simp only [modeB516, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨block0_commute, block1_commute⟩, block2_commute⟩, block3_commute⟩,
    block4_commute⟩, block5_commute⟩, block6_commute⟩, block7_commute⟩

/-! ## Section 7: Semantic Instantiations Over All 516 Mode B Roots -/

/-- Exact ordered-list rank transport for ALL 661 `(p, k)` pairs across all 516 Mode B roots. -/
theorem modeB516_transport_semantic {p : Rep} (hp : p ∈ modeB516) {k : Rank} (hk : Allowed p.pos k) :
    allowedRanks (stretch p.pos k) = (allowedRanks p.pos).map (imageRank k) :=
  checkTransportRoot_sound (List.all_eq_true.mp modeB516_transport_661_checked p hp) k hk

/-- Coordinatewise `a ≤ b` and exact semantic commutation for ALL 145 two-rank Mode B roots. -/
theorem modeB516_commute_semantic {p : Rep} (hp : p ∈ modeB516) {a b : Rank}
    (hr : allowedRanks p.pos = [a, b]) :
    Below a b ∧ stretch (stretch p.pos a) (imageRank a b) = stretch (stretch p.pos b) a :=
  checkCommuteRoot_sound (List.all_eq_true.mp modeB516_commute_145_checked p hp) hr

/-- Complete infinite-cone decomposition for EVERY Mode B root `p ∈ modeB516`:
    either `p` is a 1-rank root whose ENTIRE infinite cone is a 1D ray `lattice1D`,
    or `p` is a 2-rank root with `Below a b` whose ENTIRE infinite cone is a 2D lattice `lattice2D`
    with exact allowed ranks `{a, rankB a b i}` at every point `(i, j)`. -/
theorem modeB516_infinite_cone_decomposition {p : Rep} (hp : p ∈ modeB516) :
    (∃ a, allowedRanks p.pos = [a] ∧ ∀ r, Cone p.pos r ↔ ∃ i, r = lattice1D p.pos a i) ∨
    (∃ a b, allowedRanks p.pos = [a, b] ∧ Below a b ∧
      (∀ r, Cone p.pos r ↔ ∃ i j, r = lattice2D p.pos a b i j) ∧
      (∀ i j z, Allowed (lattice2D p.pos a b i j) z ↔ z = a ∨ z = rankB a b i)) := by
  have h12 := List.all_eq_true.mp modeB516_rank12_checked p hp
  simp only [checkRankClass12, Bool.or_eq_true, Nat.beq_eq, allowedRanksP_eq] at h12
  rcases h12 with h1 | h2
  · cases hr : allowedRanks p.pos with
    | nil => simp [hr] at h1
    | cons a tail =>
      cases tail with
      | nil =>
        left
        refine ⟨a, rfl, cone_eq_lattice1D ?_⟩
        intro k
        rw [← mem_allowedRanks, hr, List.mem_singleton]
      | cons _ _ => simp [hr] at h1
  · cases hr : allowedRanks p.pos with
    | nil => simp [hr] at h2
    | cons a tail =>
      cases tail with
      | nil => simp [hr] at h2
      | cons b tail2 =>
        cases tail2 with
        | nil =>
          right
          have htwo : ∀ k, Allowed p.pos k ↔ k = a ∨ k = b := by
            intro k
            rw [← mem_allowedRanks, hr, List.mem_cons, List.mem_singleton]
          have hle : Below a b := (modeB516_commute_semantic hp hr).1
          exact ⟨a, b, rfl, hle, cone_eq_lattice2D htwo, lattice2D_allowed_iff hle htwo⟩
        | cons _ _ => simp [hr] at h2

end PairLeaf180.TaskD

/-! ## Section 8: Kernel Axiom Audit -/
#print axioms PairLeaf180.TaskD.allowed_stretch_iff
#print axioms PairLeaf180.TaskD.mem_allowedRanks_stretch_iff
#print axioms PairLeaf180.TaskD.allowedRanksP_bridge
#print axioms PairLeaf180.TaskD.cutAxis_commute_of_le
#print axioms PairLeaf180.TaskD.stretch_commute_of_rank_le
#print axioms PairLeaf180.TaskD.cone_eq_lattice1D
#print axioms PairLeaf180.TaskD.cone_eq_lattice2D
#print axioms PairLeaf180.TaskD.lattice2D_step_a
#print axioms PairLeaf180.TaskD.lattice2D_step_b
#print axioms PairLeaf180.TaskD.lattice2D_allowed_iff
#print axioms PairLeaf180.TaskD.lattice2D_commute
#print axioms PairLeaf180.TaskD.lattice2D_col_top
#print axioms PairLeaf180.TaskD.stretchRepP_pos
#print axioms PairLeaf180.TaskD.modeB516_total_ranks_eq_661
#print axioms PairLeaf180.TaskD.modeB516_1rank_count_eq_371
#print axioms PairLeaf180.TaskD.modeB516_2rank_count_eq_145
#print axioms PairLeaf180.TaskD.modeB516_transport_661_checked
#print axioms PairLeaf180.TaskD.modeB516_commute_145_checked
#print axioms PairLeaf180.TaskD.modeB516_transport_semantic
#print axioms PairLeaf180.TaskD.modeB516_commute_semantic
#print axioms PairLeaf180.TaskD.modeB516_infinite_cone_decomposition

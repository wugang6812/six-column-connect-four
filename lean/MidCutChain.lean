import MoveTransferBPrime

/-!
# Middle-cut transfer, part 1: one-parameter and lattice chains in the official cone

Layer 2 module (Claude, 2026-11-29).  Built on the frozen Layer 0 files `GapTransport` and
`MoveTransferBPrime`; nothing there is modified.

* `iter_cone`: if a rank vector `x` is `Allowed` at `b`, then the same `x` is `Allowed` at every iterate
  `stretch^n b x`, and every iterate lies in `Cone b`.  This is the one-dimensional chain used for the
  completion images (K1a) and the zero-fill leaf images (K4) of a middle-cut certificate.
* `lattice_cone`: the same for finitely many shapes stretched in any order; every shape is transported
  along the path with `imageRank`.  This is the lattice used for leaves with an odd cut row.
* `four_black_mono`: Black fours are monotone in the Black stones.  A partially filled middle-cut state has
  a subset of the Black stones of its completion, so it has no Black four when the completion has none.
-/

namespace PairLeaf180.MidCut

open SW

theorem up_self (a : Nat) : up a a = a := by
  unfold up; simp

theorem imageRank_self (x : Rank) : imageRank x x = x := by
  funext c; exact up_self (x c)

/-- `n`-fold stretch with one rank vector. -/
def iterStretch (b : Pos) (x : Rank) : Nat → Pos
  | 0 => b
  | n + 1 => stretch (iterStretch b x n) x

theorem iter_allowed {b : Pos} {x : Rank} (hx : Allowed b x) :
    ∀ n, Allowed (iterStretch b x n) x := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := lift_allowed ih ih
    rw [imageRank_self] at h
    exact h

/-- Every iterate of an allowed rank vector lies in the official cone of the base. -/
theorem iter_cone {b : Pos} {x : Rank} (hx : Allowed b x) :
    ∀ n, Cone b (iterStretch b x n) := by
  intro n
  induction n with
  | zero => exact .base b
  | succ n ih =>
    exact cone_trans ih (.step x (iter_allowed hx n) (.base _))

/-- Consequently the four status is constant along the chain. -/
theorem iter_four {b : Pos} {x : Rank} (hx : Allowed b x) (n : Nat) (w : Bool) :
    Four (iterStretch b x n) w ↔ Four b w :=
  four_cone (iter_cone hx n) w

/-! ## Lattice of several shapes -/

/-- Transport every shape of a list through one stretch by `y`. -/
def transport (y : Rank) (xs : List Rank) : List Rank := xs.map (imageRank y)

/-- Follow a word of shape indices from `b`, transporting the shape list after every step.
    Returns the final position together with the transported shapes. -/
def latticeWalk : Pos → List Rank → List Nat → Pos × List Rank
  | b, xs, [] => (b, xs)
  | b, xs, i :: is =>
    match xs[i]? with
    | none => (b, xs)
    | some y => latticeWalk (stretch b y) (transport y xs) is

theorem transport_allowed {b : Pos} {y : Rank} {xs : List Rank}
    (hy : Allowed b y) (hxs : ∀ x ∈ xs, Allowed b x) :
    ∀ x ∈ transport y xs, Allowed (stretch b y) x := by
  intro x hx
  unfold transport at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact lift_allowed hy (hxs k hk)

/-- Every lattice point reached from `b` lies in `Cone b`, and all transported shapes stay allowed. -/
theorem lattice_cone :
    ∀ (word : List Nat) (b : Pos) (xs : List Rank), (∀ x ∈ xs, Allowed b x) →
      Cone b (latticeWalk b xs word).1 ∧ ∀ x ∈ (latticeWalk b xs word).2, Allowed (latticeWalk b xs word).1 x := by
  intro word
  induction word with
  | nil => intro b xs h; exact ⟨.base b, h⟩
  | cons i is ih =>
    intro b xs h
    unfold latticeWalk
    cases e : xs[i]? with
    | none => exact ⟨.base b, h⟩
    | some y =>
      simp only
      have hy : Allowed b y := h y (List.mem_of_getElem? e)
      obtain ⟨c, a⟩ := ih (stretch b y) (transport y xs) (transport_allowed hy h)
      exact ⟨.step y hy c, a⟩

/-! ## Black-stone monotonicity of fours -/

/-- If every Black stone of `p` is a Black stone of `q` and `q` is at least as tall, a Black four of `p`
    is a Black four of `q`. -/
theorem four_black_mono {p q : Pos} (hh : p.h ≤ q.h)
    (hb : ∀ c y, (p.col c).read y = .stone false → (q.col c).read y = .stone false) :
    Four p false → Four q false := by
  rintro ⟨cs, off, base, pat, pos, cells⟩
  refine ⟨cs, off, base, pat, pos, fun i => ⟨?_, hb _ _ (cells i).2⟩⟩
  exact Nat.le_trans (cells i).1 hh

end PairLeaf180.MidCut

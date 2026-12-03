import MidCutMaster
import P10TaskDTheorems

/-!
# Middle-cut transfer, part 9: the certificate covers the whole official cone of a rank-one root

For a root `ℓ` whose official cone has a single allowed rank `a` (milestone 26, `cone_eq_lattice1D`), the cone is
`{ series ℓ (replicate i a) }`.  If the root's declared cuts are the period-2 insertion points of `a`
(`RootOK`), these lattice points are exactly the middle-cut images `img i ℓ cs0 zeroFill`
(`root_lattice`).  Hence `transfer_all` (levels `i ≥ 1`) together with a proof at level `0` closes the whole cone
(`leaf_cone_win`).
-/

namespace PairLeaf180.MidCut

open SW

/-- The root's declared columns carry their period pair and the allowed rank cuts inside that period. -/
def RootOK (ℓ : Pos) (cs0 : CutState) (a : Rank) : Prop :=
  (∀ c, cs0 c = none → a c = (ℓ.col c).top + 1) ∧
  (∀ c r p0 p1, cs0 c = some (r, p0, p1) → r + 1 < (ℓ.col c).top ∧ 2 ≤ r ∧
     (ℓ.col c).read (r - 1) = .stone p0 ∧ (ℓ.col c).read r = .stone p1 ∧
     a c ≤ r ∧ ∀ y, a c < y → y ≤ r → (ℓ.col c).read y = (ℓ.col c).read (y - 2))

theorem iter_succ_front (p : Pos) (a : Rank) :
    ∀ i, iterStretch (stretch p a) a i = stretch (iterStretch p a i) a := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => show stretch (iterStretch (stretch p a) a i) a = stretch (stretch (iterStretch p a i) a) a; rw [ih]

theorem series_replicate (p : Pos) (a : Rank) : ∀ i, series p (List.replicate i a) = iterStretch p a i := by
  intro i
  induction i generalizing p with
  | zero => exact series_nil p
  | succ i ih =>
    rw [List.replicate_succ, series_cons]
    have : (List.replicate i a).map (imageRank a) = List.replicate i a := by
      rw [List.map_replicate, imageRank_self]
    rw [this, ih (stretch p a), iter_succ_front]
    rfl

/-- First insertion: cutting at the lower mark of the period equals inserting one period pair at `r`. -/
theorem cut_first {s : Axis} {l r : Nat} {p0 p1 : Bool} (hlr : l ≤ r) (hr : r < s.top) (h2 : 2 ≤ r)
    (q0 : s.read (r - 1) = .stone p0) (q1 : s.read r = .stone p1)
    (per : ∀ y, l < y → y ≤ r → s.read y = s.read (y - 2)) :
    cutAxis s l = imgAxis s r p0 p1 1 := by
  apply Axis.ext
  · dsimp only [cutAxis, imgAxis, up]
    have : ¬ s.top ≤ l := by omega
    rw [if_neg this]
  · funext y
    dsimp only [cutAxis, imgAxis, down, pairCell]
    by_cases a : y ≤ l
    · have : y ≤ r := by omega
      rw [if_pos a, if_pos this]
    · rw [if_neg a]
      by_cases b : y ≤ r
      · rw [if_pos b]; exact (per y (by omega) b).symm
      · rw [if_neg b]
        by_cases c : y ≤ r + 2 * 1
        · rw [if_pos c]
          by_cases e : y = r + 1
          · subst e
            have : (r + 1 - r) % 2 = 1 := by omega
            rw [if_pos this]
            have : r + 1 - 2 = r - 1 := by omega
            rw [this, q0]
          · have e2 : y = r + 2 := by omega
            subst e2
            have : ¬ (r + 2 - r) % 2 = 1 := by omega
            rw [if_neg this]
            have : r + 2 - 2 = r := by omega
            rw [this, q1]
        · rw [if_neg c]

theorem img_level_zero (Q : Pos) (cs : CutState) (m : Col → Nat) (hz : ∀ c, Parked Q cs c → m c = 0) :
    img 0 Q cs m = Q := by
  apply Pos.ext
  · simp [img]
  · funext c
    show imgCol 0 Q cs m c = Q.col c
    unfold imgCol fillOf
    cases h : cs c with
    | none => rfl
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      simp only
      by_cases top : (Q.col c).top = r + 1
      · rw [if_pos top, hz c ⟨r, p0, p1, h, top⟩, imgAxis_zero]
      · rw [if_neg top, imgAxis_zero]

/-- The lattice points of a rank-one root are the middle-cut images. -/
theorem root_lattice {ℓ : Pos} {cs0 : CutState} {a : Rank} (st : ∀ c, Stack (ℓ.col c))
    (ok : RootOK ℓ cs0 a) : ∀ i, iterStretch ℓ a i = img i ℓ cs0 zeroFill := by
  obtain ⟨hnone, hsome⟩ := ok
  have air : ∀ c, cutAxis (ℓ.col c) ((ℓ.col c).top + 1) = ℓ.col c :=
    fun c => air_cut_eq (fun y hy => (st c).air y hy)
  -- columns with a declared cut are passed at the root, so `imgCol` is the insertion of `i` pairs
  have colDecl : ∀ i c r p0 p1, cs0 c = some (r, p0, p1) →
      imgCol i ℓ cs0 zeroFill c = imgAxis (ℓ.col c) r p0 p1 i := by
    intro i c r p0 p1 h
    have := (hsome c r p0 p1 h).1
    exact imgCol_zero_passed h (by omega)
  have colNone : ∀ i c, cs0 c = none → imgCol i ℓ cs0 zeroFill c = ℓ.col c := by
    intro i c h; unfold imgCol; rw [h]
  intro i
  induction i with
  | zero =>
    exact (img_level_zero ℓ cs0 zeroFill (fun _ _ => rfl)).symm
  | succ i ih =>
    show stretch (iterStretch ℓ a i) a = img (i + 1) ℓ cs0 zeroFill
    rw [ih]
    apply Pos.ext
    · simp [stretch, img]; omega
    · funext c
      show cutAxis (imgCol i ℓ cs0 zeroFill c) (a c) = imgCol (i + 1) ℓ cs0 zeroFill c
      cases h : cs0 c with
      | none =>
        rw [colNone i c h, colNone (i + 1) c h, hnone c h]; exact air c
      | some t =>
        obtain ⟨r, p0, p1⟩ := t
        obtain ⟨passed, h2, q0, q1, le, per⟩ := hsome c r p0 p1 h
        rw [colDecl i c r p0 p1 h, colDecl (i + 1) c r p0 p1 h]
        cases i with
        | zero =>
          rw [imgAxis_zero]
          exact cut_first le (by omega) h2 q0 q1 per
        | succ k =>
          have hr : r < (ℓ.col c).top := by omega
          rw [← cut_img hr p0 p1 (by omega : 1 ≤ k + 1)]
          apply cut_periodic (by omega)
          · simp [imgAxis]; omega
          · intro y ly yr
            simp only [imgAxis, pairCell]
            by_cases a1 : y ≤ r
            · have a2 : y - 2 ≤ r := by omega
              rw [if_pos a1, if_pos a2]; exact per y ly a1
            · rw [if_neg a1]
              have b1 : y ≤ r + 2 * (k + 1) := by omega
              rw [if_pos b1]
              by_cases e : y = r + 1
              · subst e
                have : (r + 1 - r) % 2 = 1 := by omega
                have a2 : r + 1 - 2 ≤ r := by omega
                rw [if_pos this, if_pos a2]
                have : r + 1 - 2 = r - 1 := by omega
                rw [this, q0]
              · have e2 : y = r + 2 := by omega
                subst e2
                have : ¬ (r + 2 - r) % 2 = 1 := by omega
                have a2 : r + 2 - 2 ≤ r := by omega
                rw [if_neg this, if_pos a2]
                have : r + 2 - 2 = r := by omega
                rw [this, q1]

/-- Every member of the official cone of a rank-one root is a middle-cut image. -/
theorem leaf_cone_eq {ℓ : Pos} {cs0 : CutState} {a : Rank} (st : ∀ c, Stack (ℓ.col c))
    (huniq : ∀ k, Allowed ℓ k ↔ k = a) (ok : RootOK ℓ cs0 a) :
    ∀ r, Cone ℓ r → ∃ i, r = img i ℓ cs0 zeroFill := by
  intro r hr
  obtain ⟨i, rfl⟩ := (TaskD.cone_eq_lattice1D huniq r).mp hr
  refine ⟨i, ?_⟩
  unfold TaskD.lattice1D
  rw [series_replicate, root_lattice st ok]

/-- **Cone closure.** A proof at the base height and the middle-cut images at every level `i ≥ 1` win the whole
    official cone of a rank-one root. -/
theorem leaf_cone_win {ℓ : Pos} {cs0 : CutState} {a : Rank} (st : ∀ c, Stack (ℓ.col c))
    (huniq : ∀ k, Allowed ℓ k ↔ k = a) (ok : RootOK ℓ cs0 a)
    (base : WWin false ℓ) (all : ∀ i, 1 ≤ i → WWin false (img i ℓ cs0 zeroFill)) :
    ∀ r, Cone ℓ r → WWin false r := by
  intro r hr
  obtain ⟨i, rfl⟩ := leaf_cone_eq st huniq ok r hr
  cases i with
  | zero => rw [img_level_zero ℓ cs0 zeroFill (fun _ _ => rfl)]; exact base
  | succ k => exact all (k + 1) (by omega)

end PairLeaf180.MidCut

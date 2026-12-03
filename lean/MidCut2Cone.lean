import MidCut2Master
import MidCutCone

/-!
# Two-dimensional middle-cut transfer, part 6: the certificate covers the whole official cone of a rank-two root

For a root `ℓ` with exactly two allowed shapes `a ≤ b` (milestone 26: `TaskD.cone_eq_lattice2D`), the official
cone is `{ lattice2D ℓ a b i j }`.  If the static cuts and the root cut state realise the two shapes (`RootOK2`),
every lattice point is the zero-fill image `img2 S i j ℓ cs0 zeroFill` (`root_lattice2`), so a certificate whose
images win at every `(i, j)` wins the whole cone (`leaf2_cone_win`).
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut

/-- the period cut `(r, p0, p1)` of the axis `s` realises the official insertion row `l` -/
def BandOK (s : Axis) (l r : Nat) (p0 p1 : Bool) : Prop :=
  l ≤ r ∧ r < s.top ∧ 2 ≤ r ∧ s.read (r - 1) = .stone p0 ∧ s.read r = .stone p1 ∧
    ∀ y, l < y → y ≤ r → s.read y = s.read (y - 2)

/-- One more official insertion at `l` adds one pair to the insertion at the period cut. -/
theorem band_step {s : Axis} {l r : Nat} {p0 p1 : Bool} (ok : BandOK s l r p0 p1) (k : Nat) :
    cutAxis (imgAxis s r p0 p1 k) l = imgAxis s r p0 p1 (k + 1) := by
  obtain ⟨le, hr, h2, q0, q1, per⟩ := ok
  cases k with
  | zero =>
    rw [imgAxis_zero]
    exact cut_first le hr h2 q0 q1 per
  | succ k =>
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

/-- the static cuts and the root cut state realise the two allowed shapes -/
structure RootOK2 (S : Static2) (ℓ : Pos) (cs0 : CutState) (a b : Rank) : Prop where
  tw : ∀ c ra p0 p1 rb q0 q1, S.sa c = some (ra, p0, p1) → S.sb c = some (rb, q0, q1) →
    BandOK (ℓ.col c) (a c) ra p0 p1 ∧ BandOK (ℓ.col c) (b c) rb q0 q1 ∧ ra + 2 ≤ b c
  ac : ∀ c ra p0 p1, S.sa c = some (ra, p0, p1) → S.sb c = none →
    BandOK (ℓ.col c) (a c) ra p0 p1 ∧ b c = (ℓ.col c).top + 1 ∧ cs0 c = none
  nb : ∀ c, S.sa c = none → S.sb c = none
  ns : ∀ c, S.sa c = none → a c = b c
  nn : ∀ c, S.sa c = none → cs0 c = none → a c = (ℓ.col c).top + 1
  np : ∀ c r p0 p1, S.sa c = none → cs0 c = some (r, p0, p1) → (ℓ.col c).top = r + 1 → a c = (ℓ.col c).top + 1
  nd : ∀ c r p0 p1, S.sa c = none → cs0 c = some (r, p0, p1) → ¬ (ℓ.col c).top = r + 1 →
    BandOK (ℓ.col c) (a c) r p0 p1

theorem insOpt_zero (o : Cut) (s : Axis) : insOpt o 0 s = s := by
  cases o with
  | none => rfl
  | some t => obtain ⟨r, p0, p1⟩ := t; exact imgAxis_zero s r p0 p1

theorem imgCol_lev0 (ℓ : Pos) (cs0 : CutState) (c : Col) : imgCol 0 ℓ cs0 zeroFill c = ℓ.col c := by
  unfold imgCol fillOf
  cases cs0 c with
  | none => rfl
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    split <;> simp [zeroFill, imgAxis_zero]

theorem dcnt_zero (o : Cut) : dcnt o 0 = 0 := by cases o <;> rfl

theorem root2_zero {S : Static2} {ℓ : Pos} {cs0 : CutState} : img2 S 0 0 ℓ cs0 zeroFill = ℓ := by
  apply Pos.ext
  · show ℓ.h + 2 * (0 + 0) = ℓ.h; omega
  · funext c
    rw [img2_col]
    have : lev S 0 0 c = 0 := by simp [lev, dcnt_zero]
    rw [this, imgCol_lev0]
    unfold sta; rw [insOpt_zero, insOpt_zero]

/-- a dynamic column of a root with level `k`, realising the official row `a c` -/
theorem root_dyn_step {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (st : ∀ c, Stack (ℓ.col c))
    (ok : RootOK2 S ℓ cs0 a b) {c : Col} (ha : S.sa c = none) (k : Nat) :
    cutAxis (imgCol k ℓ cs0 zeroFill c) (a c) = imgCol (k + 1) ℓ cs0 zeroFill c := by
  cases h : cs0 c with
  | none =>
    rw [imgCol_none h, imgCol_none h, ok.nn c ha h]
    exact air_cut_eq (fun y hy => (st c).air y hy)
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    by_cases top : (ℓ.col c).top = r + 1
    · rw [imgCol_zero_parked h top, imgCol_zero_parked h top, ok.np c r p0 p1 ha h top]
      exact air_cut_eq (fun y hy => (st c).air y hy)
    · rw [imgCol_zero_passed h top, imgCol_zero_passed h top]
      exact band_step (ok.nd c r p0 p1 ha h top) k

theorem root2_stepA {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (st : ∀ c, Stack (ℓ.col c))
    (ok : RootOK2 S ℓ cs0 a b) (i : Nat) :
    stretch (img2 S i 0 ℓ cs0 zeroFill) a = img2 S (i + 1) 0 ℓ cs0 zeroFill := by
  apply Pos.ext
  · show ℓ.h + 2 * (i + 0) + 2 = ℓ.h + 2 * (i + 1 + 0); omega
  · funext c
    show cutAxis ((img2 S i 0 ℓ cs0 zeroFill).col c) (a c) = (img2 S (i + 1) 0 ℓ cs0 zeroFill).col c
    rw [img2_col, img2_col]
    cases ha : S.sa c with
    | some t =>
      obtain ⟨ra, p0, p1⟩ := t
      have hl : ∀ i', lev S i' 0 c = 0 := fun i' => by
        show dcnt (S.sa c) i' + dcnt (S.sb c) 0 = 0
        rw [ha, dcnt_zero]; rfl
      rw [hl, hl, imgCol_lev0]
      unfold sta; rw [ha, insOpt_some, insOpt_some, insOpt_zero]
      have band : BandOK (ℓ.col c) (a c) ra p0 p1 := by
        cases hb : S.sb c with
        | none => exact (ok.ac c ra p0 p1 ha hb).1
        | some u => obtain ⟨rb, q0, q1⟩ := u; exact (ok.tw c ra p0 p1 rb q0 q1 ha hb).1
      exact band_step band i
    | none =>
      have hb := ok.nb c ha
      rw [lev_none ha hb, lev_none ha hb]
      unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
      exact root_dyn_step st ok ha (i + 0)

theorem root2_stepB {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (st : ∀ c, Stack (ℓ.col c))
    (ok : RootOK2 S ℓ cs0 a b) (i j : Nat) :
    stretch (img2 S i j ℓ cs0 zeroFill) (TaskD.rankB a b i) = img2 S i (j + 1) ℓ cs0 zeroFill := by
  apply Pos.ext
  · show ℓ.h + 2 * (i + j) + 2 = ℓ.h + 2 * (i + (j + 1)); omega
  · funext c
    show cutAxis ((img2 S i j ℓ cs0 zeroFill).col c) (TaskD.rankB a b i c) =
      (img2 S i (j + 1) ℓ cs0 zeroFill).col c
    rw [img2_col, img2_col]
    unfold TaskD.rankB
    cases ha : S.sa c with
    | some t =>
      obtain ⟨ra, p0, p1⟩ := t
      cases hb : S.sb c with
      | some u =>
        obtain ⟨rb, q0, q1⟩ := u
        obtain ⟨bandA, bandB, sep⟩ := ok.tw c ra p0 p1 rb q0 q1 ha hb
        have hl : ∀ j', lev S i j' c = 0 := fun j' => by simp [lev, dcnt, ha, hb]
        rw [hl, hl, imgCol_lev0]
        have nle : ¬ b c ≤ a c := by have := bandA.1; omega
        rw [if_neg nle]
        unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_some, insOpt_some]
        rw [cut_above sep p0 p1 i]
        congr 1
        exact band_step bandB j
      | none =>
        obtain ⟨bandA, bair, cnone⟩ := ok.ac c ra p0 p1 ha hb
        have hl : ∀ j', imgCol (lev S i j' c) ℓ cs0 zeroFill c = ℓ.col c := fun j' => imgCol_none cnone
        rw [hl, hl]
        have nle : ¬ b c ≤ a c := by have := bandA.1; have := bandA.2.1; omega
        rw [if_neg nle]
        unfold sta; rw [ha, hb, insOpt_some, insOpt_some, insOpt_none, insOpt_none]
        have hst : Stack (imgAxis (ℓ.col c) ra p0 p1 i) := imgAxis_stack (st c) bandA.2.1 p0 p1 i
        have e : b c + 2 * i = (imgAxis (ℓ.col c) ra p0 p1 i).top + 1 := by
          rw [bair]; simp [imgAxis]; omega
        rw [e]
        exact air_cut_eq (fun y hy => hst.air y hy)
    | none =>
      have hb := ok.nb c ha
      have e := ok.ns c ha
      rw [if_pos (by omega), ← e]
      rw [lev_none ha hb, lev_none ha hb]
      unfold sta; rw [ha, hb, insOpt_none, insOpt_none, insOpt_none, insOpt_none]
      have e2 : i + (j + 1) = i + j + 1 := by omega
      rw [e2]
      exact root_dyn_step st ok ha (i + j)

/-- Every lattice point of a rank-two root is a zero-fill image of the root. -/
theorem root_lattice2 {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (st : ∀ c, Stack (ℓ.col c))
    (hb : Below a b) (ok : RootOK2 S ℓ cs0 a b) :
    ∀ i j, TaskD.lattice2D ℓ a b i j = img2 S i j ℓ cs0 zeroFill := by
  have base : ∀ i, TaskD.lattice2D ℓ a b i 0 = img2 S i 0 ℓ cs0 zeroFill := by
    intro i
    induction i with
    | zero => rw [TaskD.lattice2D_zero, root2_zero]
    | succ i ih =>
      rw [← TaskD.lattice2D_step_a ℓ hb i 0, ih, root2_stepA st ok i]
  intro i j
  induction j with
  | zero => exact base i
  | succ j ih =>
    rw [← TaskD.lattice2D_step_b ℓ hb i j, ih, root2_stepB st ok i j]

/-- **Cone closure for a rank-two root.** -/
theorem leaf2_cone_win {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (st : ∀ c, Stack (ℓ.col c))
    (htwo : ∀ k, Allowed ℓ k ↔ k = a ∨ k = b) (hb : Below a b) (ok : RootOK2 S ℓ cs0 a b)
    (all : ∀ i j, WWin false (img2 S i j ℓ cs0 zeroFill)) :
    ∀ r, Cone ℓ r → WWin false r := by
  intro r hr
  obtain ⟨i, j, rfl⟩ := (TaskD.cone_eq_lattice2D htwo r).mp hr
  rw [root_lattice2 st hb ok i j]
  exact all i j

end PairLeaf180.MidCut2

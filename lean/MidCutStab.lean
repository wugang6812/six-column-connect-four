import MidCutTransfer

/-!
# Middle-cut transfer, part 5: the completion chain (all heights from one level)

For a column with a declared cut `r` and `k ≥ 1` inserted pairs, one more official insertion inside the inserted
band (at row `r + 2`) gives `k + 1` pairs (`cut_img`).  Cutting at any earlier row `l` with no mark in
`(l, r + 2]` gives the same column (`cut_periodic`).  Rows up to `r + 2` do not depend on `k ≥ 1`
(`img_low_rows`), so "no mark in `(l, r+2]`" checked at one level holds at every level.

Consequence (`completion_chain`): if a rank vector `x` with these properties is `Allowed` at the completion image at
level `J ≥ 1`, then every completion image at a level `j ≥ J` lies in the official cone of the level-`J` one, so
its four status is the same (`completion_four`).
-/

namespace PairLeaf180.MidCut

open SW

theorem cut_img {s : Axis} {r : Nat} (hr : r < s.top) (p0 p1 : Bool) {k : Nat} (hk : 1 ≤ k) :
    cutAxis (imgAxis s r p0 p1 k) (r + 2) = imgAxis s r p0 p1 (k + 1) := by
  apply Axis.ext
  · dsimp only [cutAxis, imgAxis, up]
    have : ¬ s.top + 2 * k ≤ r + 2 := by omega
    rw [if_neg this]; omega
  · funext y
    simp only [cutAxis, imgAxis, down, pairCell]
    by_cases a : y ≤ r + 2
    · rw [if_pos a]
      by_cases b : y ≤ r
      · rw [if_pos b, if_pos b]
      · have c1 : y ≤ r + 2 * k := by omega
        have c2 : y ≤ r + 2 * (k + 1) := by omega
        rw [if_neg b, if_pos c1, if_neg b, if_pos c2]
    · rw [if_neg a]
      have b : ¬ y - 2 ≤ r := by omega
      have b' : ¬ y ≤ r := by omega
      rw [if_neg b, if_neg b']
      by_cases c : y - 2 ≤ r + 2 * k
      · have c' : y ≤ r + 2 * (k + 1) := by omega
        rw [if_pos c, if_pos c']
        have par : ((y - 2 - r) % 2 = 1) ↔ ((y - r) % 2 = 1) := by omega
        by_cases q : (y - r) % 2 = 1
        · rw [if_pos (par.mpr q), if_pos q]
        · rw [if_neg (fun h => q (par.mp h)), if_neg q]
      · have c' : ¬ y ≤ r + 2 * (k + 1) := by omega
        rw [if_neg c, if_neg c']
        have : y - 2 - 2 * k = y - 2 * (k + 1) := by omega
        rw [this]

/-- Cutting at `l` or at `a ≥ l` is the same when the column has no mark in `(l, a]` and `a` is a stone row. -/
theorem cut_periodic {t : Axis} {l a : Nat} (hla : l ≤ a) (hat : a < t.top)
    (per : ∀ y, l < y → y ≤ a → t.read y = t.read (y - 2)) : cutAxis t l = cutAxis t a := by
  apply Axis.ext
  · simp only [cutAxis, up]
    have h1 : ¬ t.top ≤ l := by omega
    have h2 : ¬ t.top ≤ a := by omega
    rw [if_neg h1, if_neg h2]
  · funext y
    simp only [cutAxis, down]
    by_cases b : y ≤ l
    · have : y ≤ a := by omega
      rw [if_pos b, if_pos this]
    · rw [if_neg b]
      by_cases c : y ≤ a
      · rw [if_pos c]; exact (per y (by omega) c).symm
      · rw [if_neg c]

/-- Rows up to `r + 2` of the image do not depend on the number `k ≥ 1` of inserted pairs. -/
theorem img_low_rows {s : Axis} {r : Nat} (p0 p1 : Bool) {k k' : Nat} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {y : Nat} (hy : y ≤ r + 2) : (imgAxis s r p0 p1 k).read y = (imgAxis s r p0 p1 k').read y := by
  simp only [imgAxis]
  by_cases b : y ≤ r
  · rw [if_pos b, if_pos b]
  · have c1 : y ≤ r + 2 * k := by omega
    have c2 : y ≤ r + 2 * k' := by omega
    rw [if_neg b, if_pos c1, if_neg b, if_pos c2]

/-! ## Position level -/

/-- canonical insertion rows of the completion chain: inside the inserted band for declared columns, air on top
    of undeclared columns. -/
def canonFull (Q : Pos) (cs : CutState) : Rank := fun c =>
  match cs c with
  | none => (Q.col c).top + 1
  | some (r, _, _) => r + 2

theorem fillOf_full (j : Nat) (Q : Pos) (cs : CutState) (c : Col) : fillOf j Q cs (fullFill j) c = j ∨ cs c = none := by
  unfold fillOf
  cases h : cs c with
  | none => exact .inr rfl
  | some t => obtain ⟨r, p0, p1⟩ := t; simp only; left; split <;> rfl

theorem stretch_canon {j : Nat} (hj : 1 ≤ j) {Q : Pos} {cs : CutState} (g : Good Q cs) :
    stretch (img j Q cs (fullFill j)) (canonFull Q cs) = img (j + 1) Q cs (fullFill (j + 1)) := by
  apply Pos.ext
  · simp [stretch, img]; omega
  · funext c
    simp only [stretch, img, imgCol, canonFull]
    cases h : cs c with
    | none =>
      simp only
      have := air_cut_eq (s := Q.col c) (fun y hy => (g.stack c).air y hy)
      exact this
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      simp only
      have hr := g.below c r p0 p1 h
      have f1 : fillOf j Q cs (fullFill j) c = j := by
        unfold fillOf; rw [h]; simp only; split <;> rfl
      have f2 : fillOf (j + 1) Q cs (fullFill (j + 1)) c = j + 1 := by
        unfold fillOf; rw [h]; simp only; split <;> rfl
      rw [f1, f2]
      exact cut_img hr p0 p1 hj

/-- The completion chain.  `x` is the rank vector whose `Allowed`-ness is checked at level `J`; it must agree with
    the canonical rows on undeclared columns and differ on declared columns only by a mark-free shift. -/
theorem completion_chain {J : Nat} (hJ : 1 ≤ J) {Q : Pos} {cs : CutState} (g : Good Q cs) {x : Rank}
    (ok : Allowed (img J Q cs (fullFill J)) x)
    (agree : ∀ c, cs c = none → x c = (Q.col c).top + 1)
    (shift : ∀ c r p0 p1, cs c = some (r, p0, p1) → x c ≤ r + 2 ∧
      ∀ y, x c < y → y ≤ r + 2 → (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2)) :
    ∀ n, Cone (img J Q cs (fullFill J)) (img (J + n) Q cs (fullFill (J + n))) ∧
      Allowed (img (J + n) Q cs (fullFill (J + n))) x := by
  intro n
  induction n with
  | zero => exact ⟨.base _, ok⟩
  | succ n ih =>
    obtain ⟨cone, al⟩ := ih
    have step : stretch (img (J + n) Q cs (fullFill (J + n))) x = img (J + n + 1) Q cs (fullFill (J + n + 1)) := by
      rw [← stretch_canon (by omega) g]
      apply Pos.ext
      · rfl
      · funext c
        simp only [stretch, img, imgCol, canonFull]
        cases h : cs c with
        | none => simp only; rw [agree c h]
        | some t =>
          obtain ⟨r, p0, p1⟩ := t
          simp only
          obtain ⟨le, per⟩ := shift c r p0 p1 h
          have hr := g.below c r p0 p1 h
          have f1 : fillOf (J + n) Q cs (fullFill (J + n)) c = J + n := by
            unfold fillOf; rw [h]; simp only; split <;> rfl
          rw [f1]
          apply cut_periodic le
          · simp [imgAxis]; omega
          · intro y ly yr
            rw [img_low_rows p0 p1 (k := J + n) (k' := J) (by omega) hJ yr,
              img_low_rows p0 p1 (k := J + n) (k' := J) (by omega) hJ (by omega : y - 2 ≤ r + 2)]
            exact per y ly yr
    have al' := lift_allowed al al
    rw [imageRank_self] at al'
    have e : J + (n + 1) = J + n + 1 := by omega
    rw [e]
    refine ⟨cone_trans cone (.step x al (by rw [step]; exact .base _)), ?_⟩
    rw [← step]; exact al'

/-- Four status of the completion images is constant from level `J` on. -/
theorem completion_four {J : Nat} (hJ : 1 ≤ J) {Q : Pos} {cs : CutState} (g : Good Q cs) {x : Rank}
    (ok : Allowed (img J Q cs (fullFill J)) x)
    (agree : ∀ c, cs c = none → x c = (Q.col c).top + 1)
    (shift : ∀ c r p0 p1, cs c = some (r, p0, p1) → x c ≤ r + 2 ∧
      ∀ y, x c < y → y ≤ r + 2 → (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2))
    (w : Bool) {j : Nat} (hj : J ≤ j) :
    Four (img j Q cs (fullFill j)) w ↔ Four (img J Q cs (fullFill J)) w := by
  obtain ⟨n, rfl⟩ : ∃ n, j = J + n := ⟨j - J, by omega⟩
  exact four_cone (completion_chain hJ g ok agree shift n).1 w

end PairLeaf180.MidCut

namespace PairLeaf180.MidCut

open SW

/-! ## Zero-fill chain (leaves): parked columns stay empty, passed columns grow -/

def zeroFill : Col → Nat := fun _ => 0

def Passed (Q : Pos) (cs : CutState) (c : Col) : Prop :=
  ∃ r p0 p1, cs c = some (r, p0, p1) ∧ r + 1 < (Q.col c).top

/-- canonical rows of the zero-fill chain: inside the band for passed columns, air elsewhere -/
def canonZero (Q : Pos) (cs : CutState) : Rank := fun c =>
  match cs c with
  | none => (Q.col c).top + 1
  | some (r, _, _) => if (Q.col c).top = r + 1 then (Q.col c).top + 1 else r + 2

theorem imgCol_zero_parked {j : Nat} {Q : Pos} {cs : CutState} {c : Col} {r : Nat} {p0 p1 : Bool}
    (h : cs c = some (r, p0, p1)) (top : (Q.col c).top = r + 1) : imgCol j Q cs zeroFill c = Q.col c := by
  unfold imgCol fillOf; rw [h]; simp only; rw [if_pos top]; exact imgAxis_zero _ _ _ _

theorem imgCol_zero_passed {j : Nat} {Q : Pos} {cs : CutState} {c : Col} {r : Nat} {p0 p1 : Bool}
    (h : cs c = some (r, p0, p1)) (top : ¬ (Q.col c).top = r + 1) :
    imgCol j Q cs zeroFill c = imgAxis (Q.col c) r p0 p1 j := by
  unfold imgCol fillOf; rw [h]; simp only; rw [if_neg top]

theorem stretch_canonZero {j : Nat} (hj : 1 ≤ j) {Q : Pos} {cs : CutState} (g : Good Q cs) :
    stretch (img j Q cs zeroFill) (canonZero Q cs) = img (j + 1) Q cs zeroFill := by
  apply Pos.ext
  · simp [stretch, img]; omega
  · funext c
    show cutAxis (imgCol j Q cs zeroFill c) (canonZero Q cs c) = imgCol (j + 1) Q cs zeroFill c
    have air := air_cut_eq (s := Q.col c) (fun y hy => (g.stack c).air y hy)
    unfold canonZero
    cases h : cs c with
    | none =>
      simp only
      have e1 : imgCol j Q cs zeroFill c = Q.col c := by unfold imgCol; rw [h]
      have e2 : imgCol (j + 1) Q cs zeroFill c = Q.col c := by unfold imgCol; rw [h]
      rw [e1, e2]; exact air
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      simp only
      by_cases top : (Q.col c).top = r + 1
      · rw [if_pos top, imgCol_zero_parked h top, imgCol_zero_parked h top]; exact air
      · rw [if_neg top, imgCol_zero_passed h top, imgCol_zero_passed h top]
        exact cut_img (g.below c r p0 p1 h) p0 p1 hj

/-- The zero-fill chain: same statement as `completion_chain` with empty parked columns. -/
theorem zero_chain {J : Nat} (hJ : 1 ≤ J) {Q : Pos} {cs : CutState} (g : Good Q cs) {x : Rank}
    (ok : Allowed (img J Q cs zeroFill) x)
    (agree : ∀ c, x c = canonZero Q cs c ∨ (∃ r p0 p1, cs c = some (r, p0, p1) ∧ ¬ (Q.col c).top = r + 1 ∧
      x c ≤ r + 2 ∧ ∀ y, x c < y → y ≤ r + 2 →
        (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2))) :
    ∀ n, Cone (img J Q cs zeroFill) (img (J + n) Q cs zeroFill) ∧ Allowed (img (J + n) Q cs zeroFill) x := by
  intro n
  induction n with
  | zero => exact ⟨.base _, ok⟩
  | succ n ih =>
    obtain ⟨cone, al⟩ := ih
    have step : stretch (img (J + n) Q cs zeroFill) x = img (J + n + 1) Q cs zeroFill := by
      rw [← stretch_canonZero (by omega) g]
      apply Pos.ext
      · rfl
      · funext c
        show cutAxis (imgCol (J + n) Q cs zeroFill c) (x c) = cutAxis (imgCol (J + n) Q cs zeroFill c) (canonZero Q cs c)
        rcases agree c with same | ⟨r, p0, p1, h, top, le, per⟩
        · rw [same]
        · have cz : canonZero Q cs c = r + 2 := by unfold canonZero; rw [h]; simp only; rw [if_neg top]
          rw [cz, imgCol_zero_passed h top]
          have hr := g.below c r p0 p1 h
          apply cut_periodic le
          · simp [imgAxis]; omega
          · intro y ly yr
            rw [img_low_rows p0 p1 (k := J + n) (k' := J) (by omega) hJ yr,
              img_low_rows p0 p1 (k := J + n) (k' := J) (by omega) hJ (by omega : y - 2 ≤ r + 2)]
            exact per y ly yr
    have al' := lift_allowed al al
    rw [imageRank_self] at al'
    have e : J + (n + 1) = J + n + 1 := by omega
    rw [e]
    refine ⟨cone_trans cone (.step x al (by rw [step]; exact .base _)), ?_⟩
    rw [← step]; exact al'

/-- Full-cone leaf property at the level-`J` zero-fill image gives the leaf property at every higher level
    (this is exactly the `leaf` field of the official `TableSpec`). -/
theorem zero_leaf_all {J : Nat} (hJ : 1 ≤ J) {Q : Pos} {cs : CutState} (g : Good Q cs) {x : Rank}
    (ok : Allowed (img J Q cs zeroFill) x)
    (agree : ∀ c, x c = canonZero Q cs c ∨ (∃ r p0 p1, cs c = some (r, p0, p1) ∧ ¬ (Q.col c).top = r + 1 ∧
      x c ≤ r + 2 ∧ ∀ y, x c < y → y ≤ r + 2 →
        (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2)))
    {P : Pos → Prop} (leaf : ∀ r, Cone (img J Q cs zeroFill) r → P r) {j : Nat} (hj : J ≤ j) :
    P (img j Q cs zeroFill) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = J + n := ⟨j - J, by omega⟩
  exact leaf _ (zero_chain hJ g ok agree n).1

end PairLeaf180.MidCut

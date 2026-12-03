import MidCutLeaf

/-!
# Middle-cut transfer, part 8: Theorem M for **every** level from finite hypotheses

`transfer_all` turns the per-level hypotheses of `transfer_sound` into hypotheses that mention only finitely many
levels (`1 … J`) plus one `Allowed` witness per node (completion chain) and per leaf (zero-fill chain), the
terminal window rule, and the full-cone leaf property of the level-`J` zero-fill leaf images (the official
`TableSpec.leaf` condition).  Leaves whose parked odd-cut columns carry virtual pairs are covered by the separate
hypothesis `oddOK`; the regime lattice (`lattice_cone`) that discharges it is not assembled here yet.
-/

namespace PairLeaf180.MidCut

open SW
open Paired

/-- The completion-chain witness at level `J` for a state `(Q, cs)`. -/
def ChainOK (J : Nat) (Q : Pos) (cs : CutState) : Prop :=
  ∃ x : Rank, Allowed (img J Q cs (fullFill J)) x ∧
    (∀ c, cs c = none → x c = (Q.col c).top + 1) ∧
    (∀ c r p0 p1, cs c = some (r, p0, p1) → x c ≤ r + 2 ∧
      ∀ y, x c < y → y ≤ r + 2 →
        (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2))

/-- The zero-fill-chain witness at level `J` for a leaf `(Q, cs)`. -/
def ZeroChainOK (J : Nat) (Q : Pos) (cs : CutState) : Prop :=
  ∃ x : Rank, Allowed (img J Q cs zeroFill) x ∧
    ∀ c, x c = canonZero Q cs c ∨ (∃ r p0 p1, cs c = some (r, p0, p1) ∧ ¬ (Q.col c).top = r + 1 ∧
      x c ≤ r + 2 ∧ ∀ y, x c < y → y ≤ r + 2 →
        (imgAxis (Q.col c) r p0 p1 J).read y = (imgAxis (Q.col c) r p0 p1 J).read (y - 2))

/-- No Black four in the completion image at every level `j ≥ 1`, from levels `1 … J` and the chain. -/
theorem noBlack_all {J : Nat} (hJ : 1 ≤ J) {Q : Pos} {cs : CutState} (g : Good Q cs)
    (direct : ∀ j, 1 ≤ j → j ≤ J → ¬ Four (img j Q cs (fullFill j)) false) (ch : ChainOK J Q cs)
    {j : Nat} (hj : 1 ≤ j) : ¬ Four (img j Q cs (fullFill j)) false := by
  by_cases le : j ≤ J
  · exact direct j hj le
  · obtain ⟨x, ok, agree, shift⟩ := ch
    rw [completion_four hJ g ok agree shift false (by omega)]
    exact direct J hJ (Nat.le_refl _)

/-- Images only depend on the fills of parked columns. -/
theorem img_congr_fill {j : Nat} {Q : Pos} {cs : CutState} {m m' : Col → Nat}
    (h : ∀ c, Parked Q cs c → m c = m' c) : img j Q cs m = img j Q cs m' := by
  apply Pos.ext
  · rfl
  · funext c
    show imgCol j Q cs m c = imgCol j Q cs m' c
    unfold imgCol fillOf
    cases hc : cs c with
    | none => rfl
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      simp only
      by_cases top : (Q.col c).top = r + 1
      · rw [if_pos top, if_pos top, h c ⟨r, p0, p1, hc, top⟩]
      · rw [if_neg top, if_neg top]

/-- the odd part of a fill: odd parked columns keep their pairs, everything else is emptied -/
def oddPart (Q : Pos) (cs : CutState) (m : Col → Nat) : Col → Nat := fun c =>
  match cs c with
  | none => 0
  | some (r, _, _) => if (Q.col c).top = r + 1 ∧ r % 2 = 1 then m c else 0

theorem oddPart_fill {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (f : FillOK j Q cs m) :
    FillOK j Q cs (oddPart Q cs m) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨r, p0, p1, h, top⟩
    simp only [oddPart, h]
    split
    · exact f.le c ⟨r, p0, p1, h, top⟩
    · omega
  · intro c h; simp [oddPart, h]

theorem transfer_all {J : Nat} (hJ : 1 ≤ J) {BN LF : Pos → CutState → Prop}
    {rep : Pos → CutState → Col → Option Col} (cl : Closed BN LF rep)
    (even : ∀ Q cs, LF Q cs → Q.h % 2 = 0)
    -- K1a for nodes and White nodes: levels 1..J plus the completion chain
    (k1a : ∀ Q cs, BN Q cs ∨ LF Q cs →
      (∀ j, 1 ≤ j → j ≤ J → ¬ Four (img j Q cs (fullFill j)) false) ∧ ChainOK J Q cs)
    (k1aW : ∀ Q cs c, BN Q cs → Free Q c →
      (∀ j, 1 ≤ j → j ≤ J →
        ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false) ∧
      ChainOK J (play Q c false) (afterMove cs (play Q c false) c))
    -- K1b: a surviving window for every terminal four
    (k1b : ∀ Q cs c e, BN Q cs → Free Q c → rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      ∃ (wc : Slot → Col) (off : Slot → Nat) (base : Nat), Pattern wc off ∧ 0 < base ∧
        (∀ i, base + off i ≤ (play (play Q c false) e true).h ∧
          ((play (play Q c false) e true).col (wc i)).read (base + off i) = .stone true) ∧
        ((∀ i, Keep0 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i)) ∨
         (∀ i, Keep2 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i))))
    -- K4: zero-fill leaves (levels 1..J-1 directly, the chain, and the full-cone leaf property at level J)
    (k4low : ∀ Q cs, LF Q cs → ∀ j, 1 ≤ j → j < J →
      ∃ M, PairLeafProp (img j Q cs zeroFill).h (posToBoard6 (img j Q cs zeroFill)) M)
    (k4chain : ∀ Q cs, LF Q cs → ZeroChainOK J Q cs)
    (k4cone : ∀ Q cs, LF Q cs → ∀ r, Cone (img J Q cs zeroFill) r → ∃ M, PairLeafProp r.h (posToBoard6 r) M)
    -- leaves with filled odd-cut columns
    (oddOK : ∀ Q cs, LF Q cs → ∀ j, 1 ≤ j → ∀ m0, FillOK j Q cs m0 → oddPart Q cs m0 = m0 →
      (∃ c, Parked Q cs c ∧ 0 < m0 c) →
      ∃ M, PairLeafProp (img j Q cs m0).h (posToBoard6 (img j Q cs m0)) M) :
    ∀ j, 1 ≤ j → ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK j Q cs m → WWin false (img j Q cs m) := by
  intro j hj
  have low : ∀ Q cs, Good Q cs → ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false :=
    fun Q cs g c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1
  apply transfer_sound hj cl
  · intro Q cs h
    exact noBlack_all hJ (cl.good Q cs h) (k1a Q cs h).1 (k1a Q cs h).2 hj
  · intro Q cs c bn hc
    have g1 := good_after (c := c) false (cl.good Q cs (.inl bn)) hc
    exact noBlack_all hJ g1 (k1aW Q cs c bn hc).1 (k1aW Q cs c bn hc).2 hj
  · intro Q cs c e m bn hc hrep term f
    have g := cl.good Q cs (.inl bn)
    have g1 := good_after (c := c) false g hc
    have g2 := good_after (c := e) true g1 (cl.move Q cs c bn hc |>.elim
      (fun ⟨e', h', fe, _⟩ => by rw [hrep] at h'; cases h'; exact fe) (fun ⟨h', _⟩ => by rw [hrep] at h'; cases h'))
    obtain ⟨wc, off, base, pat, pos, cells, keep⟩ := k1b Q cs c e bn hc hrep term
    rcases keep with k0 | k2
    · exact terminal_keep0 hj g2 pat pos cells k0
    · exact terminal_keep2 hj pat pos cells k2
  · intro Q cs m lf f live
    have g := cl.good Q cs (.inr lf)
    have nb : ¬ Four (img j Q cs m) false := fun bad =>
      noBlack_all hJ g (k1a Q cs (.inr lf)).1 (k1a Q cs (.inr lf)).2 hj
        (img_four_black g.below g.stack (low Q cs g) f.le bad)
    let m0 := oddPart Q cs m
    have f0 : FillOK j Q cs m0 := oddPart_fill f
    have oddSame : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 1 → m0 c = m c := by
      intro c r p0 p1 h top od; simp only [m0, oddPart, h]; rw [if_pos ⟨top, od⟩]
    have evenEmpty : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 0 → m0 c = 0 := by
      intro c r p0 p1 h top ev; simp only [m0, oddPart, h]; rw [if_neg (by omega)]
    -- a PairLeaf certificate of the base board `img j Q cs m0`
    have cert : ∃ M, PairLeafProp (img j Q cs m0).h (posToBoard6 (img j Q cs m0)) M := by
      by_cases some_odd : ∃ c, Parked Q cs c ∧ 0 < m0 c
      · have idem : oddPart Q cs m0 = m0 := by
          funext c; simp only [m0, oddPart]
          cases h : cs c with
          | none => rfl
          | some t => obtain ⟨r, p0, p1⟩ := t; simp only; split <;> simp_all
        exact oddOK Q cs lf j hj m0 f0 idem some_odd
      · have same : img j Q cs m0 = img j Q cs zeroFill := by
          apply img_congr_fill
          intro c pk
          by_cases z : m0 c = 0
          · exact z
          · exact absurd ⟨c, pk, by omega⟩ some_odd
        rw [same]
        by_cases lt : j < J
        · exact k4low Q cs lf j hj lt
        · obtain ⟨x, ok, agree⟩ := k4chain Q cs lf
          exact zero_leaf_all hJ g ok agree (k4cone Q cs lf) (by omega)
    obtain ⟨M, pl⟩ := cert
    exact leaf_partial (even Q cs lf) g f f0 oddSame evenEmpty pl nb

end PairLeaf180.MidCut

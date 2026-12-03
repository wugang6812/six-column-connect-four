import MidCut2Leaf

/-!
# Two-dimensional middle-cut transfer, part 5: every lattice point from finite hypotheses

For a certificate of G′ without FREEZE answers (top freezes are automatic), the per-point hypotheses of
`transfer2_sound` follow, for **all** `(i, j)`, from data on the box `[0, Ja] × [0, Jb]`:

* K1a (every node, also after Black's move): no Black four in the completion images of the box, and the
  completion chain (`Chain2`, `full = true`);
* K1b (every terminal): a White four in the zero-fill images of the box, and the zero-fill chain;
* K4 (every leaf): even parked cut rows, the zero-fill chain, single-board PairLeaf inside the box and full-cone
  PairLeaf on its frontier (`LeafBox`).

Without FREEZE answers the point `(0, 0)` is the base game itself, so the same certificate is also the
fixed-height proof.
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut
open Paired

def ChainW (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja Jb : Nat) : Prop :=
  ∃ xa xb, Chain2 S Q cs full Ja Jb xa xb

def NoBlackBox (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Prop :=
  ∀ i j, i ≤ Ja → j ≤ Jb → ¬ Four (img2 S i j Q cs (full2 S i j)) false

def WhiteBox (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Prop :=
  ∀ i j, i ≤ Ja → j ≤ Jb → Four (img2 S i j Q cs zeroFill) true

def PL (p : Pos) : Prop := ∃ M : CrossPairing (posToBoard6 p), PairLeafProp p.h (posToBoard6 p) M

/-- single-board PairLeaf inside the box, full-cone PairLeaf on its frontier -/
def LeafBox (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Prop :=
  ∀ i j, i ≤ Ja → j ≤ Jb →
    ((i = Ja ∨ j = Jb) → ∀ q, Cone (img2 S i j Q cs zeroFill) q → PL q) ∧ PL (img2 S i j Q cs zeroFill)

def EvenParked (Q : Pos) (cs : CutState) : Prop :=
  ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 0

theorem noBlack2_all {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat} (g : Good Q cs) (w : Wf2 S Q cs)
    (ch : ChainW S Q cs true Ja Jb) (box : NoBlackBox S Q cs Ja Jb) :
    ∀ i j, ¬ Four (img2 S i j Q cs (full2 S i j)) false := by
  obtain ⟨xa, xb, ch⟩ := ch
  intro i j h
  exact (four2_all g w ch false (P := False)
    (fun i j hi hj => ⟨fun h => box i j hi hj h, False.elim⟩) i j).mp h

theorem white2_all {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat} (g : Good Q cs) (w : Wf2 S Q cs)
    (ch : ChainW S Q cs false Ja Jb) (box : WhiteBox S Q cs Ja Jb) :
    ∀ i j m, Four (img2 S i j Q cs m) true := by
  obtain ⟨xa, xb, ch⟩ := ch
  intro i j m
  apply img2_white_all g
  exact (four2_all g w ch true (P := True)
    (fun i j hi hj => ⟨fun _ => trivial, fun _ => box i j hi hj⟩) i j).mpr trivial

theorem leaf2_all {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat} (hH : Q.h % 2 = 0) (g : Good Q cs)
    (w : Wf2 S Q cs) (ch : ChainW S Q cs false Ja Jb) (lb : LeafBox S Q cs Ja Jb) (ev : EvenParked Q cs)
    (nb : ∀ i j m, FillOK2 S i j Q cs m → ¬ Four (img2 S i j Q cs m) false) :
    ∀ i j m, FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  obtain ⟨xa, xb, ch⟩ := ch
  intro i j m f
  have cert : PL (img2 S i j Q cs zeroFill) := by
    rcases chain2_cone g w ch i j with ⟨hi, hj⟩ | ⟨i0, j0, fr, hi0, hj0, cone⟩
    · exact (lb i j hi hj).2
    · exact (lb i0 j0 hi0 hj0).1 fr _ cone
  obtain ⟨M, pl⟩ := cert
  exact leaf2_partial hH g w.stat f ev pl (nb i j m f)

/-- **Theorem M for every lattice point.** -/
theorem transfer2_all {S : Static2} {BN LF : Pos → CutState → Prop} {rep : Pos → CutState → Col → Option Col}
    (cl : Closed BN LF rep) {Ja Jb : Nat}
    (hH : ∀ Q cs, BN Q cs ∨ LF Q cs → Q.h % 2 = 0)
    (noFreeze : ∀ Q cs c, BN Q cs → Free Q c → rep Q cs c ≠ none)
    (wf : ∀ Q cs, BN Q cs ∨ LF Q cs → Wf2 S Q cs)
    (k1a : ∀ Q cs, BN Q cs ∨ LF Q cs → ChainW S Q cs true Ja Jb ∧ NoBlackBox S Q cs Ja Jb)
    (k1aW : ∀ Q cs c, BN Q cs → Free Q c →
      Wf2 S (play Q c false) (afterMove cs (play Q c false) c) ∧
      ChainW S (play Q c false) (afterMove cs (play Q c false) c) true Ja Jb ∧
      NoBlackBox S (play Q c false) (afterMove cs (play Q c false) c) Ja Jb)
    (k1b : ∀ Q cs c e, BN Q cs → Free Q c → rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      Wf2 S (play (play Q c false) e true)
          (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) ∧
      ChainW S (play (play Q c false) e true)
          (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) false Ja Jb ∧
      WhiteBox S (play (play Q c false) e true)
          (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) Ja Jb)
    (k4 : ∀ Q cs, LF Q cs → ChainW S Q cs false Ja Jb ∧ LeafBox S Q cs Ja Jb ∧ EvenParked Q cs) :
    ∀ i j Q cs m, (BN Q cs ∨ LF Q cs) → FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  intro i j
  have low : ∀ Q cs, Good Q cs → ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false :=
    fun Q cs g c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1
  apply transfer2_sound cl (fun Q cs h => (wf Q cs h).stat)
  · intro Q cs c bn hc hr; exact absurd hr (noFreeze Q cs c bn hc)
  · intro Q cs h
    exact noBlack2_all (cl.good Q cs h) (wf Q cs h) (k1a Q cs h).1 (k1a Q cs h).2 i j
  · intro Q cs c bn hc
    have g1 := good_after false (cl.good Q cs (.inl bn)) hc
    obtain ⟨w1, ch1, box1⟩ := k1aW Q cs c bn hc
    exact noBlack2_all g1 w1 ch1 box1 i j
  · intro Q cs c e m bn hc hrep term _
    have g := cl.good Q cs (.inl bn)
    have g1 := good_after false g hc
    have hfe : Free (play Q c false) e := by
      rcases cl.move Q cs c bn hc with ⟨e', hrep', hfe', _, _⟩ | ⟨hrn, _, _, _⟩
      · rw [hrep] at hrep'; cases hrep'; exact hfe'
      · rw [hrep] at hrn; cases hrn
    have g2 := good_after true g1 hfe
    obtain ⟨w2, ch2, box2⟩ := k1b Q cs c e bn hc hrep term
    exact white2_all g2 w2 ch2 box2 i j m
  · intro Q cs m lf f _
    have g := cl.good Q cs (.inr lf)
    obtain ⟨ch, lb, ev⟩ := k4 Q cs lf
    apply leaf2_all (hH Q cs (.inr lf)) g (wf Q cs (.inr lf)) ch lb ev _ i j m f
    intro i j m f h
    exact noBlack2_all g (wf Q cs (.inr lf)) (k1a Q cs (.inr lf)).1 (k1a Q cs (.inr lf)).2 i j
      (img2_four_black g.stack (low Q cs g) f.le h)

end PairLeaf180.MidCut2

import MidCut2Cone
import MidCutCheck

/-!
# Two-dimensional middle-cut transfer, part 7: Boolean certificate checker with soundness

The certificate data are the one-dimensional ones (`Cert`, `Entry`; `closedB` gives the level-0 structure
`Closed`).  The two-dimensional checks of an entry use the static cuts `S` and the box `[0, Ja] × [0, Jb]`:

* `wf2B`: static cuts below the column tops, `b`-cuts only with `a`-cuts, `a`-cut below `b`-cut and dynamic cut;
* `chain2B`: the two chains of `Chain2` with shapes `lowMark` (band lower mark below the canonical row);
* `noBlackBoxB` (every node and every state after Black's move), `whiteBoxB` (terminals, zero fill),
  `leafBoxB` (leaves: single-board PairLeaf inside, full-cone PairLeaf on the frontier), `evenParkedB`;
* the root: `allowedRanks` is exactly `[a, b]` (either order) with `a ≤ b`, and `rootOK2B` (`RootOK2`).

**Main theorem** `cert2_cone_win`: `cert2B k S Ja Jb = true` and `root2B` at a non-leaf entry ⇒ every member of the
official cone of the root is a White win.  No FREEZE answers are accepted.
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut MidCut.Check
open PairLeaf180.AllEven (allowedCheck allowedCheck_spec allowedRanks mem_allowedRanks)

/-! ## Small Boolean helpers -/

def rangeAll (n : Nat) (f : Nat → Bool) : Bool := (List.range (n + 1)).all f

theorem rangeAll_spec {n : Nat} {f : Nat → Bool} (h : rangeAll n f = true) : ∀ i, i ≤ n → f i = true :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def cutBelowB (o : Cut) (s : Axis) : Bool :=
  match o with
  | none => true
  | some (r, _, _) => decide (r < s.top)

theorem cutBelowB_spec {o : Cut} {s : Axis} (h : cutBelowB o s = true) : CutBelow o s := by
  intro r p0 p1 e
  rw [e] at h
  exact of_decide_eq_true h

def sbOK (o b : Cut) : Bool :=
  match b with
  | none => true
  | some _ => o.isSome

def abB (o b : Cut) : Bool :=
  match o, b with
  | some (ra, _, _), some (rb, _, _) => decide (ra ≤ rb)
  | _, _ => true

def wf2B (S : Static2) (Q : Pos) (cs : CutState) : Bool :=
  allCols fun c => sbOK (S.sa c) (S.sb c) && abB (S.sa c) (S.sb c) && abB (S.sa c) (cs c) &&
    cutBelowB (S.sa c) (Q.col c) && cutBelowB (S.sb c) (Q.col c)

theorem abB_spec {o b : Cut} (h : abB o b = true) :
    ∀ ra p0 p1 rb q0 q1, o = some (ra, p0, p1) → b = some (rb, q0, q1) → ra ≤ rb := by
  intro ra p0 p1 rb q0 q1 ho hb
  rw [ho, hb] at h
  exact of_decide_eq_true h

theorem wf2B_spec {S : Static2} {Q : Pos} {cs : CutState} (h : wf2B S Q cs = true) : Wf2 S Q cs := by
  have hc := allCols_iff.mp h
  have parts : ∀ c, sbOK (S.sa c) (S.sb c) = true ∧ abB (S.sa c) (S.sb c) = true ∧ abB (S.sa c) (cs c) = true ∧
      cutBelowB (S.sa c) (Q.col c) = true ∧ cutBelowB (S.sb c) (Q.col c) = true := by
    intro c
    have := hc c
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hb ha
    have h1 := (parts c).1
    unfold sbOK at h1
    cases e : S.sb c with
    | none => exact hb e
    | some t => rw [e, ha] at h1; simp at h1
  · intro c ra p0 p1 rb q0 q1 ha hb; exact abB_spec (parts c).2.1 ra p0 p1 rb q0 q1 ha hb
  · intro c ra p0 p1 r q0 q1 ha hr; exact abB_spec (parts c).2.2.1 ra p0 p1 r q0 q1 ha hr
  · intro c; exact ⟨cutBelowB_spec (parts c).2.2.2.1, cutBelowB_spec (parts c).2.2.2.2⟩

/-! ## Chains -/

def shiftB (t : Axis) (a : Nat) : Bool := lowMark t a == a || decide (a < t.top)

theorem shiftB_spec {t : Axis} {a : Nat} (h : shiftB t a = true) : ShiftOK t (lowMark t a) a := by
  simp only [shiftB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  by_cases e : lowMark t a = a
  · exact .inl e
  · rcases h with h | lt
    · exact absurd h e
    · exact .inr ⟨by have := lowMark_le t a; omega, lt, fun y h1 h2 => lowMark_periodic t a y h1 h2⟩

def xaOf (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja : Nat) : Rank :=
  fun c => lowMark ((F2 S Q cs full Ja 0).col c) (canonA S Q cs c)

def xbOf (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Jb i : Nat) : Rank :=
  fun c => lowMark ((F2 S Q cs full i Jb).col c) (canonB S i Q cs c)

def chain2B (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja Jb : Nat) : Bool :=
  decide (1 ≤ Ja) && decide (1 ≤ Jb) &&
  rangeAll Jb (fun j => allowedCheck (F2 S Q cs full Ja j) (xaOf S Q cs full Ja)) &&
  rangeAll Ja (fun i => allowedCheck (F2 S Q cs full i Jb) (xbOf S Q cs full Jb i)) &&
  allCols (fun c => shiftB ((F2 S Q cs full Ja 0).col c) (canonA S Q cs c)) &&
  rangeAll Ja (fun i => allCols fun c => shiftB ((F2 S Q cs full i Jb).col c) (canonB S i Q cs c)) &&
  allCols (fun c => decide (xaOf S Q cs full Ja c ≤ xbOf S Q cs full Jb Ja c))

theorem chain2B_spec {S : Static2} {Q : Pos} {cs : CutState} {full : Bool} {Ja Jb : Nat}
    (h : chain2B S Q cs full Ja Jb = true) : ChainW S Q cs full Ja Jb := by
  simp only [chain2B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ja, jb⟩, al1⟩, al2⟩, sh1⟩, sh2⟩, ord⟩ := h
  refine ⟨xaOf S Q cs full Ja, xbOf S Q cs full Jb, ja, jb, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact allowedCheck_spec.mp (rangeAll_spec al1 j hj)
  · intro i hi; exact allowedCheck_spec.mp (rangeAll_spec al2 i hi)
  · intro c; exact shiftB_spec (allCols_iff.mp sh1 c)
  · intro i hi c; exact shiftB_spec (allCols_iff.mp (rangeAll_spec sh2 i hi) c)
  · intro c; exact of_decide_eq_true (allCols_iff.mp ord c)

/-! ## Boxes -/

def noBlackBoxB (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j => !fourB (img2 S i j Q cs (full2 S i j)) false

theorem noBlackBoxB_spec {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat}
    (h : noBlackBoxB S Q cs Ja Jb = true) : NoBlackBox S Q cs Ja Jb := by
  intro i j hi hj bad
  have := rangeAll_spec (rangeAll_spec h i hi) j hj
  rw [(fourB_spec _ _).mpr bad] at this
  contradiction

def whiteBoxB (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j => fourB (img2 S i j Q cs zeroFill) true

theorem whiteBoxB_spec {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat}
    (h : whiteBoxB S Q cs Ja Jb = true) : WhiteBox S Q cs Ja Jb :=
  fun i j hi hj => (fourB_spec _ _).mp (rangeAll_spec (rangeAll_spec h i hi) j hj)

def leafBoxB (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j =>
    if i = Ja ∨ j = Jb then coneB (img2 S i j Q cs zeroFill) else lowB (img2 S i j Q cs zeroFill)

theorem leafBoxB_spec {S : Static2} {Q : Pos} {cs : CutState} {Ja Jb : Nat} (g : Good Q cs)
    (sb : StaticBelow S Q) (h : leafBoxB S Q cs Ja Jb = true) : LeafBox S Q cs Ja Jb := by
  intro i j hi hj
  have hb := rangeAll_spec (rangeAll_spec h i hi) j hj
  have st : ∀ c, Stack ((img2 S i j Q cs zeroFill).col c) := fun c => img2_stack g sb c
  by_cases fr : i = Ja ∨ j = Jb
  · rw [if_pos fr] at hb
    have cone := coneB_spec st hb
    exact ⟨fun _ => cone, cone _ (.base _)⟩
  · rw [if_neg fr] at hb
    exact ⟨fun h => absurd h fr, lowB_spec st hb⟩

def evenParkedB (Q : Pos) (cs : CutState) : Bool :=
  allCols fun c => match cs c with
    | none => true
    | some (r, _, _) => !decide ((Q.col c).top = r + 1) || decide (r % 2 = 0)

theorem evenParkedB_spec {Q : Pos} {cs : CutState} (h : evenParkedB Q cs = true) : EvenParked Q cs := by
  intro c r p0 p1 hc top
  have := allCols_iff.mp h c
  rw [hc] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd top h1
  · exact h1

/-! ## The entry check -/

def entry2B (k : Cert) (S : Static2) (Ja Jb : Nat) (n : Entry) : Bool :=
  wf2B S (wordsPos k.H n.words) n.cuts && chain2B S (wordsPos k.H n.words) n.cuts true Ja Jb &&
  noBlackBoxB S (wordsPos k.H n.words) n.cuts Ja Jb &&
  (if n.leaf then
    chain2B S (wordsPos k.H n.words) n.cuts false Ja Jb && leafBoxB S (wordsPos k.H n.words) n.cuts Ja Jb &&
      evenParkedB (wordsPos k.H n.words) n.cuts
  else allCols fun c =>
    if (n.words c).length < k.H then
      wf2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      chain2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) true Ja Jb &&
      noBlackBoxB S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) Ja Jb &&
      (match n.reply c with
       | some (.move e) =>
           !fourB (wordsPos k.H (push (push n.words c false) e true)) true ||
           (wf2B S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e) &&
            chain2B S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
              false Ja Jb &&
            whiteBoxB S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
              Ja Jb)
       | _ => false)
    else true)

def cert2B (k : Cert) (S : Static2) (Ja Jb : Nat) : Bool :=
  closedB k && decide (k.H % 2 = 0) && k.entries.toList.all (entry2B k S Ja Jb)

theorem entry2B_node {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : entry2B k S Ja Jb n = true) :
    wf2B S (wordsPos k.H n.words) n.cuts = true ∧ chain2B S (wordsPos k.H n.words) n.cuts true Ja Jb = true ∧
      noBlackBoxB S (wordsPos k.H n.words) n.cuts Ja Jb = true := by
  simp only [entry2B, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem entry2B_leaf {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : entry2B k S Ja Jb n = true)
    (lf : n.leaf = true) :
    chain2B S (wordsPos k.H n.words) n.cuts false Ja Jb = true ∧ leafBoxB S (wordsPos k.H n.words) n.cuts Ja Jb = true ∧
      evenParkedB (wordsPos k.H n.words) n.cuts = true := by
  simp only [entry2B, Bool.and_eq_true, lf, if_true] at h
  obtain ⟨_, ⟨⟨a, b⟩, c⟩⟩ := h
  exact ⟨a, b, c⟩

theorem entry2B_move {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : entry2B k S Ja Jb n = true)
    (lf : n.leaf = false) {c : Col} (hc : (n.words c).length < k.H) :
    wf2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) = true ∧
    chain2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) true Ja Jb
      = true ∧
    noBlackBoxB S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) Ja Jb
      = true ∧
    n.reply c ≠ some .freeze ∧
    ∀ e, n.reply c = some (.move e) → fourB (wordsPos k.H (push (push n.words c false) e true)) true = true →
      wf2B S (wordsPos k.H (push (push n.words c false) e true))
          (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
          = true ∧
      chain2B S (wordsPos k.H (push (push n.words c false) e true))
          (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
          false Ja Jb = true ∧
      whiteBoxB S (wordsPos k.H (push (push n.words c false) e true))
          (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
          Ja Jb = true := by
  simp only [entry2B, Bool.and_eq_true, lf, Bool.false_eq_true, if_false] at h
  have hm' := allCols_iff.mp h.2 c
  rw [if_pos hc] at hm'
  simp only [Bool.and_eq_true] at hm'
  obtain ⟨⟨⟨w1, c1⟩, b1⟩, rp⟩ := hm'
  refine ⟨w1, c1, b1, ?_, ?_⟩
  · intro e; rw [e] at rp; simp at rp
  · intro e he four
    rw [he] at rp
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at rp
    rcases rp with nf | ⟨⟨w2, c2⟩, b2⟩
    · rw [four] at nf; contradiction
    · exact ⟨w2, c2, b2⟩

theorem cert2B_parts {k : Cert} {S : Static2} {Ja Jb : Nat} (h : cert2B k S Ja Jb = true) :
    closedB k = true ∧ k.H % 2 = 0 ∧ ∀ n ∈ k.entries.toList, entry2B k S Ja Jb n = true := by
  simp only [cert2B, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun n mem => List.all_eq_true.mp h.2 n mem⟩

/-- Every image of every certificate state wins, at every lattice point. -/
theorem cert2_levels {k : Cert} {S : Static2} {Ja Jb : Nat} (ok : cert2B k S Ja Jb = true) :
    ∀ i j Q cs m, (k.BN Q cs ∨ k.LF Q cs) → FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  obtain ⟨cb, heven, ents⟩ := cert2B_parts ok
  have cl := closed_of_check cb
  apply transfer2_all cl (Ja := Ja) (Jb := Jb)
  · rintro Q cs (⟨n, _, _, rfl, rfl⟩ | ⟨n, _, _, rfl, rfl⟩) <;> exact heven
  · intro Q cs c bn hc hnone
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hnone
    have he := (entryOK_parts (List.all_eq_true.mp cb n mem)).2.2 lf c
    unfold edgeOK at he
    rw [if_pos (wordsPos_free.mp hc)] at he
    have nf := (entry2B_move (ents n mem) lf (wordsPos_free.mp hc)).2.2.2.1
    cases hrc : n.reply c with
    | none => rw [hrc] at he; contradiction
    | some r =>
      cases r with
      | move e => rw [hrc] at hnone; simp [replyCol] at hnone
      | freeze => exact nf hrc
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩) <;>
      exact wf2B_spec (entry2B_node (ents n mem)).1
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩) <;>
      exact ⟨chain2B_spec (entry2B_node (ents n mem)).2.1, noBlackBoxB_spec (entry2B_node (ents n mem)).2.2⟩
  · rintro Q cs c ⟨n, mem, lf, rfl, rfl⟩ hc
    obtain ⟨w1, c1, b1, _, _⟩ := entry2B_move (ents n mem) lf (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact ⟨wf2B_spec w1, chain2B_spec c1, noBlackBoxB_spec b1⟩
  · intro Q cs c e bn hc hrep four
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hrep
    have hre := replyCol_some hrep
    obtain ⟨_, _, _, _, term⟩ := entry2B_move (ents n mem) lf (wordsPos_free.mp hc)
    rw [wordsPos_play, wordsPos_play] at four ⊢
    rw [afterMove_words, afterMove_words]
    obtain ⟨w2, c2, b2⟩ := term e hre ((fourB_spec _ _).mpr four)
    exact ⟨wf2B_spec w2, chain2B_spec c2, whiteBoxB_spec b2⟩
  · intro Q cs lfp
    have g := cl.good Q cs (.inr lfp)
    obtain ⟨n, mem, lf, rfl, rfl⟩ := lfp
    obtain ⟨c0, lb, ev⟩ := entry2B_leaf (ents n mem) lf
    have w := wf2B_spec (entry2B_node (ents n mem)).1
    exact ⟨chain2B_spec c0, leafBoxB_spec g w.stat lb, evenParkedB_spec ev⟩

/-! ## The root -/

def bandOKB (s : Axis) (l r : Nat) (p0 p1 : Bool) : Bool :=
  decide (l ≤ r) && decide (r < s.top) && decide (2 ≤ r) && (s.read (r - 1) == .stone p0) &&
    (s.read r == .stone p1) && (List.range (r + 1)).all fun y => !decide (l < y) || (s.read y == s.read (y - 2))

theorem bandOKB_spec {s : Axis} {l r : Nat} {p0 p1 : Bool} (h : bandOKB s l r p0 p1 = true) :
    BandOK s l r p0 p1 := by
  simp only [bandOKB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun y l u => ?_⟩
  have := List.all_eq_true.mp h6 y (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
  rcases this with h7 | h7
  · exact absurd l h7
  · exact h7

def rootColB (S : Static2) (ℓ : Pos) (cs0 : CutState) (a b : Rank) (c : Col) : Bool :=
  match S.sa c with
  | some (ra, p0, p1) =>
    (match S.sb c with
     | some (rb, q0, q1) =>
       bandOKB (ℓ.col c) (a c) ra p0 p1 && bandOKB (ℓ.col c) (b c) rb q0 q1 && decide (ra + 2 ≤ b c)
     | none => bandOKB (ℓ.col c) (a c) ra p0 p1 && decide (b c = (ℓ.col c).top + 1) && (cs0 c).isNone)
  | none =>
    (match S.sb c with
     | some _ => false
     | none => decide (a c = b c) &&
        (match cs0 c with
         | none => decide (a c = (ℓ.col c).top + 1)
         | some (r, p0, p1) =>
           if (ℓ.col c).top = r + 1 then decide (a c = (ℓ.col c).top + 1) else bandOKB (ℓ.col c) (a c) r p0 p1))

def rootOK2B (S : Static2) (ℓ : Pos) (cs0 : CutState) (a b : Rank) : Bool := allCols (rootColB S ℓ cs0 a b)

theorem rootOK2B_spec {S : Static2} {ℓ : Pos} {cs0 : CutState} {a b : Rank} (h : rootOK2B S ℓ cs0 a b = true) :
    RootOK2 S ℓ cs0 a b := by
  have hc := allCols_iff.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c ra p0 p1 rb q0 q1 ha hb
    have := hc c
    unfold rootColB at this; rw [ha, hb] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨bandOKB_spec this.1.1, bandOKB_spec this.1.2, this.2⟩
  · intro c ra p0 p1 ha hb
    have := hc c
    unfold rootColB at this; rw [ha, hb] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
    exact ⟨bandOKB_spec this.1.1, this.1.2, this.2⟩
  · intro c ha
    have := hc c
    unfold rootColB at this; rw [ha] at this
    cases hb : S.sb c with
    | none => rfl
    | some t => rw [hb] at this; simp at this
  · intro c ha
    have := hc c
    unfold rootColB at this; rw [ha] at this
    cases hb : S.sb c with
    | none => rw [hb] at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    | some t => rw [hb] at this; simp at this
  · intro c ha hn
    have := hc c
    unfold rootColB at this; rw [ha] at this
    cases hb : S.sb c with
    | none => rw [hb, hn] at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
    | some t => rw [hb] at this; simp at this
  · intro c r p0 p1 ha hs top
    have := hc c
    unfold rootColB at this; rw [ha] at this
    cases hb : S.sb c with
    | none =>
      rw [hb, hs] at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have h2 := this.2; rw [if_pos top] at h2; exact of_decide_eq_true h2
    | some t => rw [hb] at this; simp at this
  · intro c r p0 p1 ha hs top
    have := hc c
    unfold rootColB at this; rw [ha] at this
    cases hb : S.sb c with
    | none =>
      rw [hb, hs] at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have h2 := this.2; rw [if_neg top] at h2; exact bandOKB_spec h2
    | some t => rw [hb] at this; simp at this

/-- the root: exactly two allowed shapes (either order, `a ≤ b`), or one shape `a` (taken as the degenerate lattice
    `b = a`, i.e. the one-dimensional cone with the two-dimensional checks) -/
def root2B (H : Nat) (S : Static2) (n : Entry) : Bool :=
  match allowedRanks (wordsPos H n.words) with
  | [a] => rootOK2B S (wordsPos H n.words) n.cuts a a
  | [a, b] => (belowB a b && rootOK2B S (wordsPos H n.words) n.cuts a b) ||
              (belowB b a && rootOK2B S (wordsPos H n.words) n.cuts b a)
  | _ => false

theorem belowB_spec {a b : Rank} (h : belowB a b = true) : Below a b :=
  fun c => of_decide_eq_true (allCols_iff.mp h c)

theorem root2B_spec {H : Nat} {S : Static2} {n : Entry} (h : root2B H S n = true) :
    ∃ a b, (∀ k, Allowed (wordsPos H n.words) k ↔ k = a ∨ k = b) ∧ Below a b ∧
      RootOK2 S (wordsPos H n.words) n.cuts a b := by
  unfold root2B at h
  split at h
  · rename_i a ha
    refine ⟨a, a, fun k => ?_, fun c => Nat.le_refl _, rootOK2B_spec h⟩
    rw [← mem_allowedRanks, ha]; simp
  · rename_i a b hab
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨bl, ro⟩ | ⟨bl, ro⟩
    · refine ⟨a, b, fun k => ?_, belowB_spec bl, rootOK2B_spec ro⟩
      rw [← mem_allowedRanks, hab]; simp
    · refine ⟨b, a, fun k => ?_, belowB_spec bl, rootOK2B_spec ro⟩
      rw [← mem_allowedRanks, hab]; simp; exact Or.comm
  · contradiction

/-- **Main theorem.** A checked two-dimensional certificate wins the whole official cone of its rank-two root. -/
theorem cert2_cone_win {k : Cert} {S : Static2} {Ja Jb : Nat} (ok : cert2B k S Ja Jb = true)
    {root : Entry} (mem : root ∈ k.entries.toList) (rl : root.leaf = false) (ro : root2B k.H S root = true) :
    ∀ r, Cone (wordsPos k.H root.words) r → WWin false r := by
  obtain ⟨a, b, htwo, hb, rok⟩ := root2B_spec ro
  have bn : k.BN (wordsPos k.H root.words) root.cuts := ⟨root, mem, rl, rfl, rfl⟩
  apply leaf2_cone_win (wordsPos_stack k.H root.words) htwo hb rok
  intro i j
  exact cert2_levels ok i j _ _ zeroFill (.inl bn) ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

end PairLeaf180.MidCut2

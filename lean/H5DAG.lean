import H5Cap

/- Each row follows a physical black move. We work in the colour-exchanged
   coordinates of H5Cap, so the attacking player here is false. Every legal
   attack must be safe immediately, before the prescribed reply is played. -/
namespace C4W6OddWin.H5
open PairLeaf180 PairLeaf180.SW

def blocked (p : OddRep) : Bool :=
  !maskFour (fun c => lowBits p.h ^^^ (lowBits p.h &&& oddRepWhiteMask p c))

private def Covered (p : Pos) : Prop :=
  ∀ w : Window4, (∀ i, w.row i < p.h) → ∃ i,
    w.row i + 1 < (p.col (w.col i)).top ∧
    (p.col (w.col i)).read (w.row i + 1) = .stone true

private theorem blocked_covers {p : OddRep} (pass : blocked p = true) : Covered p.pos := by
  intro w hw
  apply Classical.byContradiction
  intro no
  have bad : maskFour (fun c => lowBits p.h ^^^ (lowBits p.h &&& oddRepWhiteMask p c)) = true := by
    rw [maskFour_spec, hasFour_window]
    refine ⟨w, fun i => ?_⟩
    have hi : w.row i < p.h := hw i
    have bit : (oddRepWhiteMask p (w.col i)).testBit (w.row i) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨lt,read⟩ := (oddRepWhiteMask_bit _ _ _).mp h
      exact no ⟨i, by simp only [OddRep.pos_col, packedAxis_top]; omega, read⟩
    simp [Nat.testBit_xor, Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, hi, bit]
  unfold blocked at pass
  rw [bad] at pass
  cases pass

private theorem keep {p : Pos} (h : Covered p) (c : Col) (x : Bool) :
    Covered (play p c x) := by
  intro w hw
  obtain ⟨i,lt,read⟩ := h w hw
  refine ⟨i, ?_⟩
  by_cases e : w.col i = c
  · subst c
    simpa only [play, ite_true, putAxis, ite_eq_right (Nat.ne_of_lt lt)] using
      And.intro (Nat.lt_succ_of_lt lt) read
  · simpa only [play, ite_eq_right e] using And.intro lt read

private theorem covered_no {p : Pos} {t : Bool} (win : BWin t p) : Covered p → False := by
  induction win with
  | terminal attack _ =>
    intro cov
    obtain ⟨w,hw⟩ := (four_window _ _).mp attack
    obtain ⟨i,_,stop⟩ := cov w (fun i => (hw i).1)
    have clash := (hw i).2
    rw [stop] at clash
    contradiction
  | black _ c _ _ ih => exact fun cov => ih (keep cov c false)
  | white live _ ih =>
    intro cov
    obtain ⟨c,fr⟩ := live.2.2
    exact ih c fr (keep cov c true)

inductive Tail where
  | won
  | cover
  | pair (gs : List (Col × Col × Nat))
  | link (idx : Nat) (reflect : Bool)

structure Action where
  move : Col
  tail : Tail

structure Row where
  pos : OddRep
  reply : Col → Action

structure Book where
  n : Nat
  rows : RowTree Row n

def Book.finish (f : Book) (q : OddRep) : Tail → Bool
  | .won => oddRepFour q true
  | .cover => blocked q
  | .pair gs => capDefense q gs
  | .link i flip =>
    (f.rows.lookup i).any fun d => sameOddRepP q (orientOddRep d.pos flip)

def Book.checkNode (f : Book) (row : Row) : Bool :=
  !oddRepFour row.pos false &&
  allCols fun c =>
    if oddFreeP row.pos c then
      let q := playOddRep row.pos c false
      let act := row.reply c
      !oddRepFour q false && oddFreeP q act.move &&
        f.finish (playOddRep q act.move true) act.tail
    else true

def Book.checkRow (f : Book) (i : Nat) : Bool :=
  (f.rows.lookup i).any f.checkNode

def Book.block (f : Book) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def Book.Parts (f : Book) (first : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => f.block first k = true ∧ f.Parts (first + k) ks

theorem Book.complete {f : Book} {ks : List Nat} (total : f.n = ks.sum) (ok : f.Parts 0 ks)
    {i : Nat} {r : Row} (found : f.rows.lookup i = some r) : f.checkNode r = true := by
  have aux {j : Nat} {ns : List Nat} (parts : f.Parts j ns)
      (lo : j ≤ i) (hi : i < j + ns.sum) : f.checkRow i = true := by
    induction ns generalizing j with
    | nil => simp at hi; omega
    | cons m ms ih =>
      by_cases here : i < j + m
      · exact List.all_eq_true.mp parts.1 i (List.mem_range'_1.mpr ⟨lo,here⟩)
      · rw [List.sum_cons] at hi
        exact ih parts.2 (by omega) (by omega)
  have lt := RowTree.lookup_lt found
  have h := aux ok (Nat.zero_le _) (by omega)
  simpa only [checkRow, found, Option.any_some] using h

private theorem reflectedHoles (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let x (c : Col) := p.h + 1 - (p.col c).top
    change x 5 + x 4 + x 3 + x 2 + x 1 + x 0 = x 0 + x 1 + x 2 + x 3 + x 4 + x 5
    omega

private theorem unreflect {p : Pos} {mir : Bool} (w : BWin false (oriented p mir)) :
    BWin false p := by
  cases mir
  · exact w
  · exact (mirror_bwin false p).mp w

/-- A jump must match the entire position, up to reflection. Strict descent in
    the number of holes, independent of row numbering, rules out circular proofs. -/
theorem Book.sound {f : Book} {ks : List Nat} (total : f.n = ks.sum) (ok : f.Parts 0 ks)
    {i : Nat} {r : Row} (found : f.rows.lookup i = some r) : ¬ BWin false r.pos.pos := by
  suffices aux : ∀ k i r, f.rows.lookup i = some r → holes r.pos.pos = k →
      ¬ BWin false r.pos.pos from aux _ i r found rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j a ha hk win
    have pass := Book.complete total ok ha
    simp only [checkNode, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at pass
    cases win with
    | terminal attack _ =>
      have := (oddRepFour_spec _ _).mpr attack
      exact Bool.noConfusion (this.symm.trans pass.1)
    | black _ c fr child =>
      have hc := pass.2 c
      rw [ite_eq_left ((oddFreeP_iff _ _).mpr fr)] at hc
      let q := playOddRep a.pos c false
      let act := a.reply c
      change (!oddRepFour q false && oddFreeP q act.move &&
        f.finish (playOddRep q act.move true) act.tail) = true at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rw [playOddRep_pos] at child
      cases child with
      | terminal attack _ =>
        have := (oddRepFour_spec _ _).mpr attack
        exact Bool.noConfusion (this.symm.trans hc.1.1)
      | white _ reply =>
        have legal := (oddFreeP_iff q act.move).mp hc.1.2
        have next := reply act.move legal
        rw [playOddRep_pos] at next
        have proof := hc.2
        cases e : act.tail with
        | won =>
          rw [e, finish] at proof
          exact bwin_not_of_white_four ((oddRepFour_spec _ _).mp proof) next
        | cover =>
          rw [e, finish] at proof
          exact covered_no next (blocked_covers proof)
        | pair gs =>
          rw [e, finish] at proof
          exact capDefense_sound proof next
        | link idx mir =>
          rw [e, finish] at proof
          obtain ⟨dest,hd,matchPos⟩ := (Option.any_eq_true _ _).mp proof
          have eq := (sameOddRepP_iff.mp matchPos).trans (orientOddRep_pos dest.pos mir)
          change BWin false (playOddRep q act.move true).pos at next
          rw [eq] at next
          have dec1 := holes_play fr false
          have dec2 := holes_play legal true
          rw [playOddRep_pos] at dec1
          rw [playOddRep_pos, eq, reflectedHoles] at dec2
          change holes q.pos + 1 = holes a.pos.pos at dec1
          exact ih _ (by omega) idx dest hd rfl (unreflect next)

def Book.root (f : Book) (c : Col) (mir : Bool) : Bool :=
  let p := emptyOddRep 5
  !oddRepFour p false && oddFreeP p c &&
    (f.rows.lookup 0).any fun r =>
      sameOddRepP (playOddRep p c true) (orientOddRep r.pos mir)

theorem Book.prevent {f : Book} {ks : List Nat} (total : f.n = ks.sum) (ok : f.Parts 0 ks)
    {c : Col} {mir : Bool} (pass : f.root c mir = true) : ¬ BWin true (emptyPos 5) := by
  simp only [root, Bool.and_eq_true, Bool.not_eq_true'] at pass
  obtain ⟨⟨no,free⟩,hit⟩ := pass
  obtain ⟨r,hr,eq⟩ := (Option.any_eq_true _ _).mp hit
  rw [← emptyOddRep_pos]
  intro win
  cases win with
  | terminal attack _ =>
    have := (oddRepFour_spec _ _).mpr attack
    exact Bool.noConfusion (this.symm.trans no)
  | white _ reply =>
    have h := reply c ((oddFreeP_iff _ _).mp free)
    rw [playOddRep_pos, sameOddRepP_iff.mp eq, orientOddRep_pos] at h
    exact Book.sound total ok hr (unreflect h)
end C4W6OddWin.H5

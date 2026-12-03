import MidCut2Check

namespace PairLeaf180.MidCut2.W3
open PairLeaf180 SW MidCut MidCut.Check Paired

theorem transferAt {i j : Nat} {S : Static2} {BN LF : Pos → CutState → Prop} {rep : Pos → CutState → Col → Option Col}
    (cl : Closed BN LF rep) {Ja Jb : Nat}
    (hH : ∀ Q cs, BN Q cs ∨ LF Q cs → Q.h % 2 = 0)
    (room : ∀ Q cs c, BN Q cs → Free Q c → rep Q cs c = none → 0 < lev S i j c)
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
    ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  have low : ∀ Q cs, Good Q cs → ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false :=
    fun Q cs g c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1
  apply transfer2_sound cl (fun Q cs h => (wf Q cs h).stat)
  · exact room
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

def freezeEntry (k : Cert) (S : Static2) (Ja Jb : Nat) (n : Entry) : Bool :=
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
       | some .freeze => (S.sa c).isNone && (S.sb c).isNone
       | none => false)
    else true)

def freezeCert (k : Cert) (S : Static2) (Ja Jb : Nat) : Bool :=
  closedB k && decide (k.H % 2 = 0) && k.entries.toList.all (freezeEntry k S Ja Jb)

theorem freezeEntry_node {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : freezeEntry k S Ja Jb n = true) :
    wf2B S (wordsPos k.H n.words) n.cuts = true ∧ chain2B S (wordsPos k.H n.words) n.cuts true Ja Jb = true ∧
      noBlackBoxB S (wordsPos k.H n.words) n.cuts Ja Jb = true := by
  simp only [freezeEntry, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem freezeEntry_leaf {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : freezeEntry k S Ja Jb n = true)
    (lf : n.leaf = true) :
    chain2B S (wordsPos k.H n.words) n.cuts false Ja Jb = true ∧ leafBoxB S (wordsPos k.H n.words) n.cuts Ja Jb = true ∧
      evenParkedB (wordsPos k.H n.words) n.cuts = true := by
  simp only [freezeEntry, Bool.and_eq_true, lf, if_true] at h
  obtain ⟨_, ⟨⟨a, b⟩, c⟩⟩ := h
  exact ⟨a, b, c⟩

theorem freezeEntry_move {k : Cert} {S : Static2} {Ja Jb : Nat} {n : Entry} (h : freezeEntry k S Ja Jb n = true)
    (lf : n.leaf = false) {c : Col} (hc : (n.words c).length < k.H) :
    wf2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) = true ∧
    chain2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) true Ja Jb
      = true ∧
    noBlackBoxB S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) Ja Jb
      = true ∧
    (n.reply c = some .freeze → S.sa c = none ∧ S.sb c = none) ∧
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
  simp only [freezeEntry, Bool.and_eq_true, lf, Bool.false_eq_true, if_false] at h
  have hm' := allCols_iff.mp h.2 c
  rw [if_pos hc] at hm'
  simp only [Bool.and_eq_true] at hm'
  obtain ⟨⟨⟨w1, c1⟩, b1⟩, rp⟩ := hm'
  refine ⟨w1, c1, b1, ?_, ?_⟩
  · intro e; rw [e] at rp; simpa using rp
  · intro e he four
    rw [he] at rp
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at rp
    rcases rp with nf | ⟨⟨w2, c2⟩, b2⟩
    · rw [four] at nf; contradiction
    · exact ⟨w2, c2, b2⟩

theorem freezeCert_parts {k : Cert} {S : Static2} {Ja Jb : Nat} (h : freezeCert k S Ja Jb = true) :
    closedB k = true ∧ k.H % 2 = 0 ∧ ∀ n ∈ k.entries.toList, freezeEntry k S Ja Jb n = true := by
  simp only [freezeCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun n mem => List.all_eq_true.mp h.2 n mem⟩

/-- Every image of every certificate state wins, at every lattice point. -/
theorem positiveLevels {k : Cert} {S : Static2} {Ja Jb : Nat} (ok : freezeCert k S Ja Jb = true) (i j : Nat) (positive : 0 < i + j) :
    ∀ Q cs m, (k.BN Q cs ∨ k.LF Q cs) → FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  obtain ⟨cb, heven, ents⟩ := freezeCert_parts ok
  have cl := closed_of_check cb
  apply transferAt (i := i) (j := j) cl (Ja := Ja) (Jb := Jb)
  · rintro Q cs (⟨n, _, _, rfl, rfl⟩ | ⟨n, _, _, rfl, rfl⟩) <;> exact heven
  · intro Q cs c bn hc hnone
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hnone
    have he := (entryOK_parts (List.all_eq_true.mp cb n mem)).2.2 lf c
    unfold edgeOK at he
    rw [if_pos (wordsPos_free.mp hc)] at he
    have nf := (freezeEntry_move (ents n mem) lf (wordsPos_free.mp hc)).2.2.2.1
    cases hrc : n.reply c with
    | none => rw [hrc] at he; contradiction
    | some r =>
      cases r with
      | move e => rw [hrc] at hnone; simp [replyCol] at hnone
      | freeze =>
        obtain ⟨ha, hb⟩ := nf hrc
        simpa [lev, ha, hb, dcnt] using positive
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩) <;>
      exact wf2B_spec (freezeEntry_node (ents n mem)).1
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩) <;>
      exact ⟨chain2B_spec (freezeEntry_node (ents n mem)).2.1, noBlackBoxB_spec (freezeEntry_node (ents n mem)).2.2⟩
  · rintro Q cs c ⟨n, mem, lf, rfl, rfl⟩ hc
    obtain ⟨w1, c1, b1, _, _⟩ := freezeEntry_move (ents n mem) lf (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact ⟨wf2B_spec w1, chain2B_spec c1, noBlackBoxB_spec b1⟩
  · intro Q cs c e bn hc hrep four
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hrep
    have hre := replyCol_some hrep
    obtain ⟨_, _, _, _, term⟩ := freezeEntry_move (ents n mem) lf (wordsPos_free.mp hc)
    rw [wordsPos_play, wordsPos_play] at four ⊢
    rw [afterMove_words, afterMove_words]
    obtain ⟨w2, c2, b2⟩ := term e hre ((fourB_spec _ _).mpr four)
    exact ⟨wf2B_spec w2, chain2B_spec c2, whiteBoxB_spec b2⟩
  · intro Q cs lfp
    have g := cl.good Q cs (.inr lfp)
    obtain ⟨n, mem, lf, rfl, rfl⟩ := lfp
    obtain ⟨c0, lb, ev⟩ := freezeEntry_leaf (ents n mem) lf
    have w := wf2B_spec (freezeEntry_node (ents n mem)).1
    exact ⟨chain2B_spec c0, leafBoxB_spec g w.stat lb, evenParkedB_spec ev⟩


/-- A fixed physical win supplies the origin. On each other lattice point a
    FREEZE in a column with two dynamic coordinates has positive capacity. -/
theorem coneWin {k : Cert} {S : Static2} {Ja Jb : Nat} (ok : freezeCert k S Ja Jb = true)
    {root : Entry} (mem : root ∈ k.entries.toList) (rl : root.leaf = false) (ro : root2B k.H S root = true)
    (base : WWin false (wordsPos k.H root.words)) :
    ∀ r, Cone (wordsPos k.H root.words) r → WWin false r := by
  obtain ⟨a, b, htwo, hb, rok⟩ := root2B_spec ro
  have bn : k.BN (wordsPos k.H root.words) root.cuts := ⟨root, mem, rl, rfl, rfl⟩
  apply leaf2_cone_win (wordsPos_stack k.H root.words) htwo hb rok
  intro i j
  by_cases h : 0 < i + j
  · exact positiveLevels ok i j h _ _ zeroFill (.inl bn) ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simpa [hi, hj, root2_zero] using base

#print axioms transferAt
#print axioms positiveLevels
#print axioms coneWin
end PairLeaf180.MidCut2.W3

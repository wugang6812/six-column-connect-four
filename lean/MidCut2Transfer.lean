import MidCut2Pos

/-!
# Two-dimensional middle-cut transfer, part 2: Theorem M at a lattice point `(i, j)`

The proof is the one-dimensional `transfer_sound_gen` with the image `img2 S i j`: every column carries its own
dynamic level `lev S i j c` (block entries are allowed while `m c < lev S i j c`), and the static insertions of the
rank-two root commute with every move because they lie below the column top (`StaticBelow`).  The certificate
structure `Closed` (level 0, independent of `(i, j)`) is the one-dimensional one.
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut

theorem free_img2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (f : FillOK2 S i j Q cs m) {c : Col} (hc : Free Q c) : Free (img2 S i j Q cs m) c := by
  have hf := fillOf_le_loc (k := lev S i j c) (Q := Q) (cs := cs) (m := m) (c := c) (fun pk => f.le c pk)
  have ls := lev_stc S i j c
  change (sta S i j c (imgCol (lev S i j c) Q cs m c)).top ≤ Q.h + 2 * (i + j)
  rw [sta_top, imgCol_top]; unfold Free at hc; omega

theorem free_of_img2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (f : FillOK2 S i j Q cs m) (hfree : Free (img2 S i j Q cs m) c)
    (nb : ¬ (Parked Q cs c ∧ m c < lev S i j c)) : Free Q c := by
  change (sta S i j c (imgCol (lev S i j c) Q cs m c)).top ≤ Q.h + 2 * (i + j) at hfree
  rw [sta_top, imgCol_top] at hfree
  have ls := lev_stc S i j c
  unfold Free
  have cap := g.cap c
  cases h : cs c with
  | none =>
    have : (Q.col c).top ≠ Q.h + 1 := fun t => g.fullDeclared c t h
    omega
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    by_cases top : (Q.col c).top = r + 1
    · have pk : Parked Q cs c := ⟨r, p0, p1, h, top⟩
      rw [fillOf_parked pk] at hfree
      have := f.le c pk
      have : ¬ m c < lev S i j c := fun lt => nb ⟨pk, lt⟩
      omega
    · unfold fillOf at hfree; rw [h] at hfree; simp only at hfree; rw [if_neg top] at hfree; omega

theorem free_block2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (pk : Parked Q cs c) (lt : m c < lev S i j c) : Free (play (img2 S i j Q cs m) c false) c := by
  unfold Free
  rw [play_col_self, play_h, img2_h, img2_col]
  have t1 : (putAxis (sta S i j c (imgCol (lev S i j c) Q cs m c)) false).top =
      (sta S i j c (imgCol (lev S i j c) Q cs m c)).top + 1 := rfl
  rw [t1, sta_top, imgCol_top, fillOf_parked pk]
  have := g.cap c
  have ls := lev_stc S i j c
  omega

theorem free_freeze2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : Free Q c) (hcs : cs c = none) (hnf : ((play Q c false).col c).top ≠ Q.h + 1) :
    Free (play (img2 S i j Q cs m) c false) c := by
  unfold Free at hc ⊢
  rw [play_col_self, play_h, img2_h, img2_col]
  rw [play_col_self] at hnf
  have t1 : (putAxis (sta S i j c (imgCol (lev S i j c) Q cs m c)) false).top =
      (sta S i j c (imgCol (lev S i j c) Q cs m c)).top + 1 := rfl
  have t2 : imgCol (lev S i j c) Q cs m c = Q.col c := by unfold imgCol; rw [hcs]
  have t3 : (putAxis (Q.col c) false).top = (Q.col c).top + 1 := rfl
  have ls := lev_stc S i j c
  rw [t1, t2, sta_top]; rw [t3] at hnf; omega

theorem block_four_black2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (sb : StaticBelow S Q) (f : FillOK2 S i j Q cs m) (pk : Parked Q cs c)
    (lt : m c < lev S i j c) :
    Four (play (img2 S i j Q cs m) c false) false → Four (img2 S i j Q cs (full2 S i j)) false := by
  apply four_black_mono (p := play (img2 S i j Q cs m) c false) (q := img2 S i j Q cs (full2 S i j))
    (Nat.le_refl _)
  intro d y h
  by_cases e : d = c
  · subst e
    obtain ⟨r, p0, p1, hcs, top⟩ := pk
    have bw := g.parkedBW d r p0 p1 hcs top
    rw [play_col_self, img2_col] at h
    rw [img2_col]
    have t0 := imgCol_top (lev S i j d) Q cs m d
    have ha : CutBelow (S.sa d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).1 (by omega)
    have hb : CutBelow (S.sb d) (imgCol (lev S i j d) Q cs m d) := cutBelow_mono (sb d).2 (by omega)
    rw [put_sta ha hb] at h
    revert y
    apply sta_black_mono
    intro y h
    unfold imgCol at h ⊢
    rw [hcs] at h ⊢
    simp only at h ⊢
    have fm : fillOf (lev S i j d) Q cs m d = m d := fillOf_parked ⟨r, p0, p1, hcs, top⟩
    have ff : fillOf (lev S i j d) Q cs (full2 S i j) d = lev S i j d :=
      fillOf_parked (m := full2 S i j) ⟨r, p0, p1, hcs, top⟩
    rw [fm] at h; rw [ff, bw.1]; rw [bw.1] at h
    exact block_black_mono top.symm (g.stack d) p1 lt y h
  · rw [play_col_other _ e] at h
    exact img2_black_mono g.stack (fun c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1) f.le d y h

theorem img2_regular {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (g : Good Q cs) (sb : StaticBelow S Q) (f : FillOK2 S i j Q cs m)
    (nb : ¬ (Parked Q cs c ∧ m c < lev S i j c)) :
    play (img2 S i j Q cs m) c x = img2 S i j (play Q c x) (afterMove cs (play Q c x) c) m := by
  have full : Parked Q cs c → m c = lev S i j c := fun pk => by
    have := f.le c pk
    by_cases lt : m c < lev S i j c
    · exact absurd ⟨pk, lt⟩ nb
    · omega
  rw [img2_play x g.below sb full]
  unfold afterMove
  by_cases cond : ((play Q c x).col c).top = (play Q c x).h + 1 ∧ cs c = none
  · rw [if_pos cond]
    have pos : 0 < ((play Q c x).col c).top := by rw [play_col_self]; simp [putAxis]
    have m0 : m c = 0 := f.undeclared c cond.2
    have h1 : (play Q c x).h = ((play Q c x).col c).top - 1 := by omega
    rw [h1]
    have hm : upd m c 0 = m := by rw [← m0]; exact upd_eq_self m c
    have := img2_topfreeze (S := S) (i := i) (j := j) (Q := play Q c x) (m := m) cond.2 pos false true
    rw [hm] at this
    exact this.symm
  · rw [if_neg cond]

theorem fill_after2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (g : Good Q cs) (f : FillOK2 S i j Q cs m) :
    FillOK2 S i j (play Q c x) (afterMove cs (play Q c x) c) m := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨r, p0, p1, h, top⟩
    rcases afterMove_cases cs (play Q c x) c d with same | ⟨e, hn, _, _⟩
    · rw [same] at h
      by_cases e : d = c
      · subst e
        have := g.below d r p0 p1 h
        rw [play_col_self] at top; simp [putAxis] at top; omega
      · rw [play_col_other Q e] at top; exact f.le d ⟨r, p0, p1, h, top⟩
    · subst e; rw [f.undeclared d hn]; exact Nat.zero_le _
  · intro d h
    rcases afterMove_cases cs (play Q c x) c d with same | ⟨_, _, _, nw⟩
    · rw [same] at h; exact f.undeclared d h
    · rw [nw] at h; cases h

theorem fill_freeze2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hj : 0 < lev S i j c) (f : FillOK2 S i j Q cs m) :
    FillOK2 S i j Q (upd cs c (some ((Q.col c).top - 1, false, true))) (upd m c 1) := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨r, p0, p1, h, top⟩
    by_cases e : d = c
    · subst e; rw [upd_self]; omega
    · rw [upd_ne _ e] at h ⊢; exact f.le d ⟨r, p0, p1, h, top⟩
  · intro d h
    by_cases e : d = c
    · subst e; rw [upd_self] at h; cases h
    · rw [upd_ne _ e] at h ⊢; exact f.undeclared d h

theorem fill_block2 {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (f : FillOK2 S i j Q cs m) (pk : Parked Q cs c) (lt : m c < lev S i j c) :
    FillOK2 S i j Q cs (upd m c (m c + 1)) := by
  obtain ⟨r0, q0, q1, hc, _⟩ := pk
  refine ⟨?_, ?_⟩
  · intro d pd
    by_cases e : d = c
    · subst e; rw [upd_self]; omega
    · rw [upd_ne _ e]; exact f.le d pd
  · intro d h
    by_cases e : d = c
    · subst e; rw [hc] at h; cases h
    · rw [upd_ne _ e]; exact f.undeclared d h

/-- **Theorem M at a lattice point `(i, j)`.**  A level-0 certificate of the game G′ whose positions keep the
    static cuts below the column tops wins every two-dimensional image `img2 S i j`, given the per-point
    conditions K1a (no Black four in completions), K1b (terminal White fours survive), K4 (leaf images win) and
    room for every FREEZE answer. -/
theorem transfer2_sound {S : Static2} {i j : Nat} {BN LF : Pos → CutState → Prop}
    {rep : Pos → CutState → Col → Option Col} (cl : Closed BN LF rep)
    (stat : ∀ Q cs, BN Q cs ∨ LF Q cs → StaticBelow S Q)
    (hfz : ∀ Q cs c, BN Q cs → Free Q c → rep Q cs c = none → 0 < lev S i j c)
    (K1a : ∀ Q cs, BN Q cs ∨ LF Q cs → ¬ Four (img2 S i j Q cs (full2 S i j)) false)
    (K1aW : ∀ Q cs c, BN Q cs → Free Q c →
      ¬ Four (img2 S i j (play Q c false) (afterMove cs (play Q c false) c) (full2 S i j)) false)
    (K1b : ∀ Q cs c e m, BN Q cs → Free Q c → rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      FillOK2 S i j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m →
      Four (img2 S i j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m) true)
    (K4 : ∀ Q cs m, LF Q cs → FillOK2 S i j Q cs m → Live (img2 S i j Q cs m) →
      WWin false (img2 S i j Q cs m)) :
    ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK2 S i j Q cs m → WWin false (img2 S i j Q cs m) := by
  have low : ∀ Q cs, Good Q cs → ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false :=
    fun Q cs g c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1
  have noBlack : ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK2 S i j Q cs m → ¬ Four (img2 S i j Q cs m) false := by
    intro Q cs m h f bad
    have g := cl.good Q cs h
    exact K1a Q cs h (img2_four_black g.stack (low Q cs g) f.le bad)
  let B : Pos → Prop := fun p => ∃ Q cs m, (BN Q cs ∨ LF Q cs) ∧ FillOK2 S i j Q cs m ∧ p = img2 S i j Q cs m ∧
    Live p
  let W : Pos → Prop := fun p => ∃ Q cs m c, BN Q cs ∧ FillOK2 S i j Q cs m ∧ Free (img2 S i j Q cs m) c ∧
    p = play (img2 S i j Q cs m) c false ∧ Live p
  have outcome : ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK2 S i j Q cs m →
      (Four (img2 S i j Q cs m) true ∧ ¬ Four (img2 S i j Q cs m) false) ∨ B (img2 S i j Q cs m) := by
    intro Q cs m h f
    have nb := noBlack Q cs m h f
    by_cases w : Four (img2 S i j Q cs m) true
    · exact .inl ⟨w, nb⟩
    · obtain ⟨c, hc⟩ := cl.room Q cs h
      exact .inr ⟨Q, cs, m, h, f, rfl, nb, w, c, free_img2 f hc⟩
  have sound := finite_table_sound B W
    (fun p ⟨_, _, _, _, _, _, live⟩ => live)
    (fun p ⟨_, _, _, _, _, _, _, _, live⟩ => live)
    (by
      rintro p ⟨Q, cs, m, hq, f, rfl, live⟩
      rcases hq with bn | lf
      · right
        intro c hfree
        have g := cl.good Q cs (.inl bn)
        have sb := stat Q cs (.inl bn)
        refine ⟨Q, cs, m, c, bn, f, hfree, rfl, ?_, ?_, ?_⟩
        · by_cases blk : Parked Q cs c ∧ m c < lev S i j c
          · exact fun h => K1a Q cs (.inl bn) (block_four_black2 g sb f blk.1 blk.2 h)
          · have hc : Free Q c := free_of_img2 g f hfree blk
            rw [img2_regular false g sb f blk]
            intro h
            have g1 := good_after false g hc
            exact K1aW Q cs c bn hc (img2_four_black g1.stack (low _ _ g1) (fill_after2 false g f).le h)
        · exact fun h => live.2.1 (four_other_before (by decide) h)
        · by_cases blk : Parked Q cs c ∧ m c < lev S i j c
          · exact ⟨c, free_block2 g blk.1 blk.2⟩
          · have hc : Free Q c := free_of_img2 g f hfree blk
            rcases cl.move Q cs c bn hc with ⟨e, _, hfe, _, _⟩ | ⟨_, hnone, hnf, _⟩
            · refine ⟨e, ?_⟩
              rw [img2_regular false g sb f blk]
              exact free_img2 (fill_after2 false g f) hfe
            · exact ⟨c, free_freeze2 hc hnone hnf⟩
      · exact .inl (K4 Q cs m lf f live))
    (by
      rintro p ⟨Q, cs, m, c, bn, f, hfree, rfl, live⟩
      have g := cl.good Q cs (.inl bn)
      have sb := stat Q cs (.inl bn)
      by_cases blk : Parked Q cs c ∧ m c < lev S i j c
      · obtain ⟨r, p0, p1, hcs, top⟩ := blk.1
        have bw := g.parkedBW c r p0 p1 hcs top
        refine ⟨c, free_block2 g blk.1 blk.2, ?_⟩
        have eq : play (play (img2 S i j Q cs m) c false) c true = img2 S i j Q cs (upd m c (m c + 1)) := by
          have := img2_block (S := S) (i := i) (j := j) (m := m) sb hcs top (g.stack c)
          rw [bw.1, bw.2] at this; exact this
        rw [eq]
        exact outcome Q cs _ (.inl bn) (fill_block2 f blk.1 blk.2)
      · have hc : Free Q c := free_of_img2 g f hfree blk
        have e1 := img2_regular false g sb f blk
        have g1 := good_after false g hc
        have f1 := fill_after2 (c := c) false g f
        have sb1 := staticBelow_play sb c false
        rcases cl.move Q cs c bn hc with ⟨e, hrep, hfe, hnp, out⟩ | ⟨hrn, hnone, hnf, nxt⟩
        · refine ⟨e, by rw [e1]; exact free_img2 f1 hfe, ?_⟩
          have e2 := img2_regular true g1 sb1 f1 (fun h => hnp h.1)
          have eq : play (play (img2 S i j Q cs m) c false) e true =
              img2 S i j (play (play Q c false) e true)
                (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m := by
            rw [e1, e2]
          rcases out with term | nd
          · left
            refine ⟨?_, fun h => live.1 (four_other_before (by decide) h)⟩
            rw [eq]
            exact K1b Q cs c e m bn hc hrep term (fill_after2 true g1 f1)
          · rw [eq]
            exact outcome _ _ m nd (fill_after2 true g1 f1)
        · refine ⟨c, free_freeze2 hc hnone hnf, ?_⟩
          rw [img2_freeze sb hnone (g.stack c) false true]
          exact outcome Q _ _ nxt (fill_freeze2 (hfz Q cs c bn hc hrn) f))
  intro Q cs m hq f
  rcases outcome Q cs m hq f with ⟨w, nb⟩ | b
  · exact .terminal w nb
  · exact sound.1 _ b

end PairLeaf180.MidCut2

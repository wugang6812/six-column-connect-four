import MidCut2Stab

/-!
# Two-dimensional middle-cut transfer, part 4: fills at terminals and leaves

* `img2_white_all`: the stones of the zero-fill image are stones of every fill (parked bands are only added on top),
  so a White four of the zero-fill image is a White four of every admissible fill (K1b).
* `leaf2_partial`: at a leaf whose parked columns all have even cut rows, every admissible fill is a prefix of the
  pairing play from the zero-fill image (the static insertions lie below the parked bands: `sta_ins`), so a
  PairLeaf certificate of the zero-fill image wins every fill (K4).
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut
open Paired

theorem insOpt_mono (o : Cut) (k : Nat) {s s' : Axis} {x : Bool}
    (hb : ∀ y, s.read y = .stone x → s'.read y = .stone x) :
    ∀ y, (insOpt o k s).read y = .stone x → (insOpt o k s').read y = .stone x := by
  cases o with
  | none => exact hb
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    intro y
    simp only [insOpt, imgAxis]
    by_cases a : y ≤ r
    · rw [if_pos a, if_pos a]; exact hb y
    · rw [if_neg a, if_neg a]
      by_cases b : y ≤ r + 2 * k
      · rw [if_pos b, if_pos b]; exact id
      · rw [if_neg b, if_neg b]; exact hb _

theorem sta_mono (S : Static2) (i j : Nat) (c : Col) {s s' : Axis} {x : Bool}
    (hb : ∀ y, s.read y = .stone x → s'.read y = .stone x) :
    ∀ y, (sta S i j c s).read y = .stone x → (sta S i j c s').read y = .stone x :=
  insOpt_mono _ _ (insOpt_mono _ _ hb)

theorem four_mono {p q : Pos} {x : Bool} (hh : p.h ≤ q.h)
    (hb : ∀ c y, (p.col c).read y = .stone x → (q.col c).read y = .stone x) : Four p x → Four q x := by
  rintro ⟨cs, off, base, pat, pos, cells⟩
  exact ⟨cs, off, base, pat, pos, fun i => ⟨Nat.le_trans (cells i).1 hh, hb _ _ (cells i).2⟩⟩

theorem img2_zero_mono {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (g : Good Q cs)
    (x : Bool) (c : Col) (y : Nat) :
    ((img2 S i j Q cs zeroFill).col c).read y = .stone x → ((img2 S i j Q cs m).col c).read y = .stone x := by
  rw [img2_col, img2_col]
  apply sta_mono
  intro y
  unfold imgCol fillOf
  cases hc : cs c with
  | none => exact id
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    by_cases top : (Q.col c).top = r + 1
    · rw [if_pos top, if_pos top]
      simp only [zeroFill, imgAxis_zero]
      intro h
      have hy : y ≤ r := by
        by_cases hh : y ≤ r
        · exact hh
        · exfalso; rw [(g.stack c).air y (by omega)] at h; cases h
      simp only [imgAxis]; rw [if_pos hy]; exact h
    · rw [if_neg top, if_neg top]; exact id

/-- K1b from the zero-fill image. -/
theorem img2_white_all {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (g : Good Q cs) :
    Four (img2 S i j Q cs zeroFill) true → Four (img2 S i j Q cs m) true :=
  four_mono (Nat.le_refl _) (img2_zero_mono g true)

/-! ## Stacks and parked bands under the static insertions -/

theorem insOpt_stack {o : Cut} {s : Axis} (hs : Stack s) (h : CutBelow o s) (k : Nat) : Stack (insOpt o k s) := by
  cases o with
  | none => exact hs
  | some t => obtain ⟨r, p0, p1⟩ := t; exact imgAxis_stack hs (h r p0 p1 rfl) p0 p1 k

theorem img2_stack {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (g : Good Q cs)
    (sb : StaticBelow S Q) (c : Col) : Stack ((img2 S i j Q cs m).col c) := by
  rw [img2_col]
  have hD : Stack (imgCol (lev S i j c) Q cs m c) := by
    unfold imgCol
    cases h : cs c with
    | none => exact g.stack c
    | some t => obtain ⟨r, p0, p1⟩ := t; exact imgAxis_stack (g.stack c) (g.below c r p0 p1 h) p0 p1 _
  have t0 := imgCol_top (lev S i j c) Q cs m c
  unfold sta
  apply insOpt_stack (insOpt_stack hD (cutBelow_mono (sb c).2 (by omega)) j)
  exact cutBelow_mono (sb c).1 (by rw [insOpt_top]; omega)

theorem insOpt_ins {o : Cut} {s : Axis} {r : Nat} (h : CutBelow o s) (top : s.top = r + 1) (k' : Nat)
    (p0 p1 : Bool) (k : Nat) :
    insOpt o k' (imgAxis s r p0 p1 k) = imgAxis (insOpt o k' s) (r + 2 * scnt o k') p0 p1 k := by
  cases o with
  | none => simp [insOpt, scnt]
  | some t =>
    obtain ⟨ra, q0, q1⟩ := t
    have := h ra q0 q1 rfl
    simp only [insOpt, scnt]
    exact ins_comm (by omega) q0 q1 p0 p1 k' k

theorem sta_ins {S : Static2} {i j : Nat} {c : Col} {s : Axis} {r : Nat}
    (ha : CutBelow (S.sa c) s) (hb : CutBelow (S.sb c) s) (top : s.top = r + 1) (p0 p1 : Bool) (k : Nat) :
    sta S i j c (imgAxis s r p0 p1 k) = imgAxis (sta S i j c s) (r + 2 * stc S i j c) p0 p1 k := by
  unfold sta stc
  rw [insOpt_ins hb top j p0 p1 k]
  have ha' : CutBelow (S.sa c) (insOpt (S.sb c) j s) := cutBelow_mono ha (by rw [insOpt_top]; omega)
  rw [insOpt_ins ha' (by rw [insOpt_top]; omega) i p0 p1 k]
  congr 1; omega

/-! ## Leaves -/

/-- Every admissible fill of a leaf whose parked columns have even cut rows wins once the zero-fill image is a
    PairLeaf. -/
theorem leaf2_partial {S : Static2} {i j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (hH : Q.h % 2 = 0) (g : Good Q cs) (sb : StaticBelow S Q) (f : FillOK2 S i j Q cs m)
    (evenParked : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 0)
    {M : CrossPairing (posToBoard6 (img2 S i j Q cs zeroFill))}
    (cert : PairLeafProp (img2 S i j Q cs zeroFill).h (posToBoard6 (img2 S i j Q cs zeroFill)) M)
    (nb : ¬ Four (img2 S i j Q cs m) false) : WWin false (img2 S i j Q cs m) := by
  let Z := img2 S i j Q cs zeroFill
  let b := posToBoard6 Z
  obtain ⟨o, valid⟩ := exists_orientation M
  let ext : Col → Nat := fun c => match cs c with
    | none => 0
    | some (r, _, _) => if (Q.col c).top = r + 1 then m c else 0
  let t : Rank := fun c => b.ht c + 2 * ext c
  have zst : ∀ c, Stack (Z.col c) := fun c => img2_stack g sb c
  have ls : ∀ c, lev S i j c + stc S i j c = i + j := fun c => lev_stc S i j c
  have zcap : ∀ c, b.ht c ≤ Z.h := by
    intro c
    change (sta S i j c (imgCol (lev S i j c) Q cs zeroFill c)).top - 1 ≤ Q.h + 2 * (i + j)
    rw [sta_top, imgCol_top]
    have := fillOf_le_loc (k := lev S i j c) (Q := Q) (cs := cs) (m := zeroFill) (c := c)
      (fun _ => Nat.zero_le _)
    have := g.cap c; have := ls c; omega
  have base : ∀ c, prefixAxis (b.ht c) (claimColor b o c) = Z.col c := by
    intro c
    have h1 := congrArg (fun p => p.col c) (initial_prefix Z.h b o)
    have h2 := congrArg (fun p => p.col c) (board6ToPos_posToBoard6 Z zst)
    exact h1.trans h2
  have extCases : ∀ c, (ext c = 0 ∧ Z.col c = (img2 S i j Q cs m).col c) ∨
      (∃ r', r' % 2 = 0 ∧ (Z.col c).top = r' + 1 ∧ ext c = m c ∧ m c ≤ lev S i j c ∧
        r' + 2 * lev S i j c ≤ Q.h + 2 * (i + j) ∧
        (img2 S i j Q cs m).col c = imgAxis (Z.col c) r' false true (m c)) := by
    intro c
    cases h : cs c with
    | none =>
      left; refine ⟨by simp [ext, h], ?_⟩
      change sta S i j c (imgCol (lev S i j c) Q cs zeroFill c) = sta S i j c (imgCol (lev S i j c) Q cs m c)
      rw [imgCol_none h, imgCol_none h]
    | some tt =>
      obtain ⟨r, p0, p1⟩ := tt
      by_cases top : (Q.col c).top = r + 1
      · right
        have bw := g.parkedBW c r p0 p1 h top
        have ev := evenParked c r p0 p1 h top
        have zc : Z.col c = sta S i j c (Q.col c) := by
          change sta S i j c (imgCol (lev S i j c) Q cs zeroFill c) = _
          rw [imgCol_zero_parked h top]
        refine ⟨r + 2 * stc S i j c, by omega, ?_, by simp [ext, h, top], f.le c ⟨r, p0, p1, h, top⟩, ?_, ?_⟩
        · rw [zc, sta_top]; omega
        · have := g.cap c; have := ls c; omega
        · rw [zc, img2_col, imgCol_parked h top, bw.1, bw.2]
          exact sta_ins (cutBelow_mono (sb c).1 (Nat.le_refl _)) (cutBelow_mono (sb c).2 (Nat.le_refl _)) top
            false true (m c)
      · left
        refine ⟨by simp [ext, h, top], ?_⟩
        change sta S i j c (imgCol (lev S i j c) Q cs zeroFill c) = sta S i j c (imgCol (lev S i j c) Q cs m c)
        rw [imgCol_passed h top, imgCol_passed h top]
  have colEq : ∀ c, prefixAxis (t c) (claimColor b o c) = (img2 S i j Q cs m).col c := by
    intro c
    rcases extCases c with ⟨e0, zc⟩ | ⟨r', ev, ztop, em, _, _, mc⟩
    · have : t c = b.ht c := by simp only [t, e0]; omega
      rw [this, base c, zc]
    · have bht : b.ht c = r' := by change (Z.col c).top - 1 = r'; omega
      have : t c = r' + 2 * m c := by simp only [t, em, bht]
      rw [this, mc]
      apply prefix_parked_even (zst c) ztop ev
      · intro y hy
        have hlt : y < b.ht c := by omega
        simp only [claimColor, if_pos hlt]
        change (Z.col c).read (y + 1) = .stone (!(decide ((Z.col c).read (y + 1) = .stone false)))
        exact stone_color (zst c) (by omega)
      · intro y hy
        have hlt : ¬ y < b.ht c := by omega
        have hodd : ¬ (b.ht c % 2 = 1 ∧ y = b.ht c) := by omega
        simp only [claimColor, if_neg hlt, if_neg hodd]
  have posEq : prefixPos Z.h t (claimColor b o) = img2 S i j Q cs m := by
    apply Pos.ext
    · rfl
    · funext c; exact colEq c
  have heights : PairedHeights Z.h b M t := by
    refine ⟨fun c => by simp only [t]; omega, ?_, ?_, ?_⟩
    · intro c
      rcases extCases c with ⟨e0, _⟩ | ⟨r', ev, ztop, em, mle, cap, _⟩
      · simp only [t, e0]; have := zcap c; omega
      · have bht : b.ht c = r' := by change (Z.col c).top - 1 = r'; omega
        simp only [t, em, bht]; change r' + 2 * m c ≤ Q.h + 2 * (i + j); omega
    · intro c
      rcases extCases c with ⟨e0, _⟩ | ⟨r', ev, ztop, em, _, _, _⟩
      · right; simp only [t, e0]; omega
      · left
        have bht : b.ht c = r' := by change (Z.col c).top - 1 = r'; omega
        simp only [t, em, bht]; omega
    · have untouched : ∀ d, b.ht d % 2 = 1 → t d = b.ht d := by
        intro d od
        rcases extCases d with ⟨e0, _⟩ | ⟨r', ev, ztop, em, _, _, _⟩
        · simp only [t, e0]; omega
        · have bht : b.ht d = r' := by change (Z.col d).top - 1 = r'; omega
          omega
      intro c odd
      rw [untouched c odd, untouched (M.partner c) (M.partner_odd c odd)]
      simp
  have even : Z.h % 2 = 0 := by change (Q.h + 2 * (i + j)) % 2 = 0; omega
  have win := paired_win even cert _ t o rfl valid heights (by rw [posEq]; exact nb)
  rw [posEq] at win
  exact win

end PairLeaf180.MidCut2

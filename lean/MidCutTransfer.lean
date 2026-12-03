import MidCutPos

/-!
# Middle-cut transfer, part 4: Theorem M at a fixed level `j`

A level-0 certificate of the game G′ consists of
* `BN Q cs` — Black-to-move internal nodes, `LF Q cs` — leaves,
* `rep Q cs c` — White's answer after Black plays `c` at `(Q, cs)`: `some e` (a move) or `none` (FREEZE).

Structural (level-0, `j`-independent) closure conditions are bundled in `Closed`.  The level-`j` conditions are
* `K1a` — no Black four in the completion image of any node or of any White node,
* `K1b` — every level-0 terminal White four survives in the image,
* `K4`  — every leaf image is a White win.
`transfer_sound` derives `WWin false` for every image of a node, in particular the root, via Layer 0's
`finite_table_sound`.  Block entries and FREEZE answers are handled through `img_block` / `img_freeze`.
-/

namespace PairLeaf180.MidCut

open SW

/-- top-freeze: a move that fills an undeclared column declares its cut at the top (pair (B,W)). -/
def afterMove (cs : CutState) (N : Pos) (c : Col) : CutState :=
  if (N.col c).top = N.h + 1 ∧ cs c = none then upd cs c (some (N.h, false, true)) else cs

/-- level-0 invariant of a certificate state -/
structure Good (Q : Pos) (cs : CutState) : Prop where
  stack : ∀ c, Stack (Q.col c)
  cap : ∀ c, (Q.col c).top ≤ Q.h + 1
  below : CutsBelow Q cs
  parkedBW : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false ∧ p1 = true
  fullDeclared : ∀ c, (Q.col c).top = Q.h + 1 → cs c ≠ none

/-- admissible fills at level `j` -/
structure FillOK (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) : Prop where
  le : ∀ c, Parked Q cs c → m c ≤ j
  undeclared : ∀ c, cs c = none → m c = 0

/-! ## Elementary facts about stones and fours under one move -/

theorem read_put_ne {s : Axis} {x : Bool} {y : Nat} (h : y ≠ s.top) : (putAxis s x).read y = s.read y := by
  simp [putAxis, h]

theorem read_put_top (s : Axis) (x : Bool) : (putAxis s x).read s.top = .stone x := by
  simp [putAxis]

/-- A move of colour `x` creates no four of the other colour. -/
theorem four_other_before {p : Pos} {c : Col} {x w : Bool} (hw : w ≠ x) :
    Four (play p c x) w → Four p w := by
  rintro ⟨cs, off, base, pat, pos, cells⟩
  refine ⟨cs, off, base, pat, pos, fun i => ⟨(cells i).1, ?_⟩⟩
  have hc := (cells i).2
  by_cases e : cs i = c
  · rw [e, play_col_self] at hc
    rw [e]
    by_cases t : base + off i = (p.col c).top
    · rw [t, read_put_top] at hc
      exact absurd (Cell.stone.inj hc).symm hw
    · rwa [read_put_ne t] at hc
  · rwa [play_col_other _ e] at hc

/-! ## Freeness on the image -/

theorem imgCol_top (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) (c : Col) :
    (imgCol j Q cs m c).top = (Q.col c).top + 2 * fillOf j Q cs m c := by
  unfold imgCol fillOf
  cases cs c with
  | none => simp
  | some t => obtain ⟨r, p0, p1⟩ := t; simp [imgAxis]

theorem fillOf_le {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (f : FillOK j Q cs m) (c : Col) :
    fillOf j Q cs m c ≤ j := by
  unfold fillOf
  cases h : cs c with
  | none => simp
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only
    by_cases pk : (Q.col c).top = r + 1
    · rw [if_pos pk]; exact f.le c ⟨r, p0, p1, h, pk⟩
    · rw [if_neg pk]; exact Nat.le_refl _

/-- A column free at level 0 is free in every image. -/
theorem free_img {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (f : FillOK j Q cs m) {c : Col}
    (hc : Free Q c) : Free (img j Q cs m) c := by
  have := fillOf_le f c
  change (imgCol j Q cs m c).top ≤ Q.h + 2 * j
  rw [imgCol_top]; unfold Free at hc; omega

/-! ## Block entries keep the Black stones inside the completion -/

theorem block_black_mono {s : Axis} {r : Nat} (park : r + 1 = s.top) (hs : Stack s) (p1 : Bool)
    {m k : Nat} (hmk : m < k) (y : Nat) :
    (putAxis (imgAxis s r false p1 m) false).read y = .stone false →
      (imgAxis s r false p1 k).read y = .stone false := by
  by_cases t : y = (imgAxis s r false p1 m).top
  · intro _
    have ty : y = s.top + 2 * m := by simpa [imgAxis] using t
    simp only [imgAxis, pairCell]
    have a : ¬ y ≤ r := by omega
    have b : y ≤ r + 2 * k := by omega
    have o : (y - r) % 2 = 1 := by omega
    rw [if_neg a, if_pos b, if_pos o]
  · rw [read_put_ne t]
    exact black_stone_prefix park hs p1 (Nat.le_of_lt hmk) y

/-! ## Bookkeeping lemmas for one level-0 move -/

theorem upd_eq_self {α : Type} (f : Col → α) (c : Col) : upd f c (f c) = f := by
  funext d; by_cases e : d = c
  · subst e; simp
  · rw [upd_ne _ e]

theorem play_h (p : Pos) (c : Col) (x : Bool) : (play p c x).h = p.h := rfl

theorem img_h (j : Nat) (Q : Pos) (cs : CutState) (m : Col → Nat) : (img j Q cs m).h = Q.h + 2 * j := rfl

theorem stack_put {s : Axis} (hs : Stack s) (x : Bool) : Stack (putAxis s x) := by
  have pos := hs.positive
  refine ⟨by simp [putAxis], ?_, ?_, ?_⟩
  · have : (0 : Nat) ≠ s.top := by omega
    simp [putAxis, this, hs.floor]
  · intro y y0 yt
    by_cases e : y = s.top
    · exact ⟨x, by simp [putAxis, e]⟩
    · rw [read_put_ne e]; exact hs.material y y0 (by simp [putAxis] at yt; omega)
  · intro y yt
    have e : y ≠ s.top := by simp [putAxis] at yt; omega
    rw [read_put_ne e]; exact hs.air y (by simp [putAxis] at yt; omega)

/-- top-freeze with only positivity of the column top -/
theorem img_topfreeze' {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : cs c = none) (pos : 0 < (Q.col c).top) (p0 p1 : Bool) :
    img j Q (upd cs c (some ((Q.col c).top - 1, p0, p1))) (upd m c 0) = img j Q cs m := by
  apply Pos.ext
  · rfl
  · funext d
    rw [img_col, img_col]
    by_cases e : d = c
    · subst e
      have t : (Q.col d).top = (Q.col d).top - 1 + 1 := by omega
      unfold imgCol fillOf
      rw [hc, upd_self]
      simp only
      rw [if_pos t, upd_self, imgAxis_zero]
    · unfold imgCol fillOf
      rw [upd_ne _ e, upd_ne _ e]

/-- A regular move (not a block entry) commutes with the image, including a top-freeze. -/
theorem img_regular {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (g : Good Q cs) (f : FillOK j Q cs m) (nb : ¬ (Parked Q cs c ∧ m c < j)) :
    play (img j Q cs m) c x = img j (play Q c x) (afterMove cs (play Q c x) c) m := by
  have full : Parked Q cs c → m c = j := fun pk => by
    have := f.le c pk
    by_cases lt : m c < j
    · exact absurd ⟨pk, lt⟩ nb
    · omega
  rw [img_play x g.below full]
  unfold afterMove
  by_cases cond : ((play Q c x).col c).top = (play Q c x).h + 1 ∧ cs c = none
  · rw [if_pos cond]
    have pos : 0 < ((play Q c x).col c).top := by rw [play_col_self]; simp [putAxis]
    have m0 : m c = 0 := f.undeclared c cond.2
    have h1 : (play Q c x).h = ((play Q c x).col c).top - 1 := by omega
    rw [h1]
    have hm : upd m c 0 = m := by rw [← m0]; exact upd_eq_self m c
    have := img_topfreeze' (j := j) (m := m) cond.2 pos false true
    rw [hm] at this
    exact this.symm
  · rw [if_neg cond]

/-! ## Invariants along one move -/

theorem afterMove_cases (cs : CutState) (N : Pos) (c d : Col) :
    (afterMove cs N c d = cs d) ∨
      (d = c ∧ cs c = none ∧ (N.col c).top = N.h + 1 ∧ afterMove cs N c d = some (N.h, false, true)) := by
  unfold afterMove
  by_cases cond : (N.col c).top = N.h + 1 ∧ cs c = none
  · rw [if_pos cond]
    by_cases e : d = c
    · subst e; exact .inr ⟨rfl, cond.2, cond.1, upd_self _ _ _⟩
    · exact .inl (upd_ne _ e _)
  · rw [if_neg cond]; exact .inl rfl

theorem good_after {Q : Pos} {cs : CutState} {c : Col} (x : Bool) (g : Good Q cs) (hc : Free Q c) :
    Good (play Q c x) (afterMove cs (play Q c x) c) := by
  have colc := play_col_self Q c x
  have colo : ∀ d, d ≠ c → (play Q c x).col d = Q.col d := fun d h => play_col_other Q h x
  unfold Free at hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d; by_cases e : d = c
    · subst e; rw [colc]; exact stack_put (g.stack d) x
    · rw [colo d e]; exact g.stack d
  · intro d; by_cases e : d = c
    · subst e; rw [colc]; simp [putAxis, play_h]; omega
    · rw [colo d e]; exact g.cap d
  · intro d r p0 p1 h
    rcases afterMove_cases cs (play Q c x) c d with same | ⟨e, _, full, nw⟩
    · rw [same] at h
      have := g.below d r p0 p1 h
      by_cases e : d = c
      · subst e; rw [colc]; simp [putAxis]; omega
      · rw [colo d e]; exact this
    · rw [nw] at h; cases h; subst e; rw [full]; simp [play_h]
  · intro d r p0 p1 h top
    rcases afterMove_cases cs (play Q c x) c d with same | ⟨e, _, _, nw⟩
    · rw [same] at h
      by_cases e : d = c
      · subst e
        have := g.below d r p0 p1 h
        rw [colc] at top; simp [putAxis] at top; omega
      · rw [colo d e] at top; exact g.parkedBW d r p0 p1 h top
    · rw [nw] at h; cases h; exact ⟨rfl, rfl⟩
  · intro d top
    rcases afterMove_cases cs (play Q c x) c d with same | ⟨_, _, _, nw⟩
    · rw [same]
      by_cases e : d = c
      · subst e
        by_cases hn : cs d = none
        · exfalso
          have : afterMove cs (play Q d x) d d = some ((play Q d x).h, false, true) := by
            unfold afterMove; rw [if_pos ⟨top, hn⟩, upd_self]
          rw [same] at this; rw [hn] at this; cases this
        · exact hn
      · rw [colo d e] at top; exact g.fullDeclared d top
    · rw [nw]; intro h; cases h

theorem fill_after {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (x : Bool)
    (g : Good Q cs) (f : FillOK j Q cs m) :
    FillOK j (play Q c x) (afterMove cs (play Q c x) c) m := by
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

theorem good_freeze {Q : Pos} {cs : CutState} {c : Col} (g : Good Q cs) (hc : cs c = none) :
    Good Q (upd cs c (some ((Q.col c).top - 1, false, true))) := by
  have pos := (g.stack c).positive
  refine ⟨g.stack, g.cap, ?_, ?_, ?_⟩
  · intro d r p0 p1 h
    by_cases e : d = c
    · subst e; rw [upd_self] at h; cases h; omega
    · rw [upd_ne _ e] at h; exact g.below d r p0 p1 h
  · intro d r p0 p1 h top
    by_cases e : d = c
    · subst e; rw [upd_self] at h; cases h; exact ⟨rfl, rfl⟩
    · rw [upd_ne _ e] at h; exact g.parkedBW d r p0 p1 h top
  · intro d top
    by_cases e : d = c
    · subst e; rw [upd_self]; intro h; cases h
    · rw [upd_ne _ e]; exact g.fullDeclared d top

theorem fill_freeze {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (hj : 0 < j)
    (f : FillOK j Q cs m) :
    FillOK j Q (upd cs c (some ((Q.col c).top - 1, false, true))) (upd m c 1) := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨r, p0, p1, h, top⟩
    by_cases e : d = c
    · subst e; rw [upd_self]; omega
    · rw [upd_ne _ e] at h ⊢; exact f.le d ⟨r, p0, p1, h, top⟩
  · intro d h
    by_cases e : d = c
    · subst e; rw [upd_self] at h; cases h
    · rw [upd_ne _ e] at h ⊢; exact f.undeclared d h

theorem fill_block {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (f : FillOK j Q cs m) (pk : Parked Q cs c) (lt : m c < j) :
    FillOK j Q cs (upd m c (m c + 1)) := by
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

/-! ## Freeness bookkeeping -/

theorem fillOf_parked {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (pk : Parked Q cs c) : fillOf j Q cs m c = m c := by
  obtain ⟨r, p0, p1, h, top⟩ := pk
  unfold fillOf; rw [h]; simp only; rw [if_pos top]

theorem free_of_img {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (f : FillOK j Q cs m) (hfree : Free (img j Q cs m) c)
    (nb : ¬ (Parked Q cs c ∧ m c < j)) : Free Q c := by
  change (imgCol j Q cs m c).top ≤ Q.h + 2 * j at hfree
  rw [imgCol_top] at hfree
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
      have : ¬ m c < j := fun lt => nb ⟨pk, lt⟩
      omega
    · unfold fillOf at hfree; rw [h] at hfree; simp only at hfree; rw [if_neg top] at hfree; omega

theorem free_block {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (pk : Parked Q cs c) (lt : m c < j) : Free (play (img j Q cs m) c false) c := by
  unfold Free
  rw [play_col_self, play_h, img_h, img_col]
  have t1 : (putAxis (imgCol j Q cs m c) false).top = (imgCol j Q cs m c).top + 1 := rfl
  rw [t1, imgCol_top, fillOf_parked pk]
  have := g.cap c
  omega

theorem free_freeze {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (hc : Free Q c) (hcs : cs c = none) (hnf : ((play Q c false).col c).top ≠ Q.h + 1) :
    Free (play (img j Q cs m) c false) c := by
  unfold Free at hc ⊢
  rw [play_col_self, play_h, img_h, img_col]
  rw [play_col_self] at hnf
  have t1 : (putAxis (imgCol j Q cs m c) false).top = (imgCol j Q cs m c).top + 1 := rfl
  have t2 : imgCol j Q cs m c = Q.col c := by unfold imgCol; rw [hcs]
  have t3 : (putAxis (Q.col c) false).top = (Q.col c).top + 1 := rfl
  rw [t1, t2]; rw [t3] at hnf; omega

/-- Black stones after a block entry are inside the completion. -/
theorem block_four_black {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col}
    (g : Good Q cs) (f : FillOK j Q cs m) (pk : Parked Q cs c) (lt : m c < j) :
    Four (play (img j Q cs m) c false) false → Four (img j Q cs (fullFill j)) false := by
  apply four_black_mono (p := play (img j Q cs m) c false) (q := img j Q cs (fullFill j)) (Nat.le_refl _)
  intro d y h
  by_cases e : d = c
  · subst e
    obtain ⟨r, p0, p1, hcs, top⟩ := pk
    have bw := g.parkedBW d r p0 p1 hcs top
    rw [play_col_self, img_col] at h
    rw [img_col]
    unfold imgCol at h ⊢
    rw [hcs] at h ⊢
    simp only at h ⊢
    have fm : fillOf j Q cs m d = m d := fillOf_parked ⟨r, p0, p1, hcs, top⟩
    have ff : fillOf j Q cs (fullFill j) d = j := fillOf_parked (m := fullFill j) ⟨r, p0, p1, hcs, top⟩
    rw [fm] at h; rw [ff, bw.1]; rw [bw.1] at h
    exact block_black_mono top.symm (g.stack d) p1 lt y h
  · rw [play_col_other _ e] at h
    exact img_black_mono g.below g.stack (fun c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1) f.le d y h

/-! ## Theorem M at level `j` -/

/-- Structural (level-0, `j`-independent) closure of a certificate of the game G′. -/
structure Closed (BN LF : Pos → CutState → Prop) (rep : Pos → CutState → Col → Option Col) : Prop where
  good : ∀ Q cs, BN Q cs ∨ LF Q cs → Good Q cs
  room : ∀ Q cs, BN Q cs ∨ LF Q cs → ∃ c, Free Q c
  move : ∀ Q cs c, BN Q cs → Free Q c →
    (∃ e, rep Q cs c = some e ∧ Free (play Q c false) e ∧
        ¬ Parked (play Q c false) (afterMove cs (play Q c false) c) e ∧
        (Four (play (play Q c false) e true) true ∨
          BN (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) ∨
          LF (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e))) ∨
    (rep Q cs c = none ∧ cs c = none ∧ ((play Q c false).col c).top ≠ Q.h + 1 ∧
        (BN Q (upd cs c (some ((Q.col c).top - 1, false, true))) ∨
          LF Q (upd cs c (some ((Q.col c).top - 1, false, true)))))

/-- **Theorem M, general form.** At a level `j ≥ 1`, or at level `0` for a certificate that never answers FREEZE
    (then the level-0 game is the real game at the base height and the same certificate is a fixed-height proof). -/
theorem transfer_sound_gen {j : Nat} {BN LF : Pos → CutState → Prop}
    {rep : Pos → CutState → Col → Option Col} (cl : Closed BN LF rep)
    (hj : 0 < j ∨ ∀ Q cs c, BN Q cs → Free Q c → rep Q cs c ≠ none)
    (K1a : ∀ Q cs, BN Q cs ∨ LF Q cs → ¬ Four (img j Q cs (fullFill j)) false)
    (K1aW : ∀ Q cs c, BN Q cs → Free Q c →
      ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false)
    (K1b : ∀ Q cs c e m, BN Q cs → Free Q c → rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      FillOK j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m →
      Four (img j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m) true)
    (K4 : ∀ Q cs m, LF Q cs → FillOK j Q cs m → Live (img j Q cs m) → WWin false (img j Q cs m)) :
    ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK j Q cs m → WWin false (img j Q cs m) := by
  have low : ∀ Q cs, Good Q cs → ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → p0 = false :=
    fun Q cs g c r p0 p1 h t => (g.parkedBW c r p0 p1 h t).1
  have noBlack : ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK j Q cs m → ¬ Four (img j Q cs m) false := by
    intro Q cs m h f bad
    have g := cl.good Q cs h
    exact K1a Q cs h (img_four_black g.below g.stack (low Q cs g) f.le bad)
  let B : Pos → Prop := fun p => ∃ Q cs m, (BN Q cs ∨ LF Q cs) ∧ FillOK j Q cs m ∧ p = img j Q cs m ∧ Live p
  let W : Pos → Prop := fun p => ∃ Q cs m c, BN Q cs ∧ FillOK j Q cs m ∧ Free (img j Q cs m) c ∧
    p = play (img j Q cs m) c false ∧ Live p
  have outcome : ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK j Q cs m →
      (Four (img j Q cs m) true ∧ ¬ Four (img j Q cs m) false) ∨ B (img j Q cs m) := by
    intro Q cs m h f
    have nb := noBlack Q cs m h f
    by_cases w : Four (img j Q cs m) true
    · exact .inl ⟨w, nb⟩
    · obtain ⟨c, hc⟩ := cl.room Q cs h
      exact .inr ⟨Q, cs, m, h, f, rfl, nb, w, c, free_img f hc⟩
  have sound := finite_table_sound B W
    (fun p ⟨_, _, _, _, _, _, live⟩ => live)
    (fun p ⟨_, _, _, _, _, _, _, _, live⟩ => live)
    (by
      rintro p ⟨Q, cs, m, hq, f, rfl, live⟩
      rcases hq with bn | lf
      · right
        intro c hfree
        have g := cl.good Q cs (.inl bn)
        refine ⟨Q, cs, m, c, bn, f, hfree, rfl, ?_, ?_, ?_⟩
        · by_cases blk : Parked Q cs c ∧ m c < j
          · exact fun h => K1a Q cs (.inl bn) (block_four_black g f blk.1 blk.2 h)
          · have hc : Free Q c := free_of_img g f hfree blk
            rw [img_regular false g f blk]
            intro h
            have g1 := good_after false g hc
            exact K1aW Q cs c bn hc (img_four_black g1.below g1.stack (low _ _ g1) (fill_after false g f).le h)
        · exact fun h => live.2.1 (four_other_before (by decide) h)
        · by_cases blk : Parked Q cs c ∧ m c < j
          · exact ⟨c, free_block g blk.1 blk.2⟩
          · have hc : Free Q c := free_of_img g f hfree blk
            rcases cl.move Q cs c bn hc with ⟨e, _, hfe, _, _⟩ | ⟨_, hnone, hnf, _⟩
            · refine ⟨e, ?_⟩
              rw [img_regular false g f blk]
              exact free_img (fill_after false g f) hfe
            · exact ⟨c, free_freeze hc hnone hnf⟩
      · exact .inl (K4 Q cs m lf f live))
    (by
      rintro p ⟨Q, cs, m, c, bn, f, hfree, rfl, live⟩
      have g := cl.good Q cs (.inl bn)
      by_cases blk : Parked Q cs c ∧ m c < j
      · obtain ⟨r, p0, p1, hcs, top⟩ := blk.1
        have bw := g.parkedBW c r p0 p1 hcs top
        refine ⟨c, free_block g blk.1 blk.2, ?_⟩
        have eq : play (play (img j Q cs m) c false) c true = img j Q cs (upd m c (m c + 1)) := by
          have := img_block (j := j) (m := m) hcs top (g.stack c)
          rw [bw.1, bw.2] at this; exact this
        rw [eq]
        exact outcome Q cs _ (.inl bn) (fill_block f blk.1 blk.2)
      · have hc : Free Q c := free_of_img g f hfree blk
        have e1 := img_regular false g f blk
        have g1 := good_after false g hc
        have f1 := fill_after (c := c) false g f
        rcases cl.move Q cs c bn hc with ⟨e, hrep, hfe, hnp, out⟩ | ⟨hrn, hnone, hnf, nxt⟩
        · refine ⟨e, by rw [e1]; exact free_img f1 hfe, ?_⟩
          have e2 := img_regular true g1 f1 (fun h => hnp h.1)
          have eq : play (play (img j Q cs m) c false) e true =
              img j (play (play Q c false) e true)
                (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m := by
            rw [e1, e2]
          rcases out with term | nd
          · left
            refine ⟨?_, fun h => live.1 (four_other_before (by decide) h)⟩
            rw [eq]
            exact K1b Q cs c e m bn hc hrep term (fill_after true g1 f1)
          · rw [eq]
            exact outcome _ _ m nd (fill_after true g1 f1)
        · refine ⟨c, free_freeze hc hnone hnf, ?_⟩
          rw [img_freeze hnone (g.stack c) false true]
          have hj' : 0 < j := hj.elim id (fun nf => absurd hrn (nf Q cs c bn hc))
          exact outcome Q _ _ nxt (fill_freeze hj' f))
  intro Q cs m hq f
  rcases outcome Q cs m hq f with ⟨w, nb⟩ | b
  · exact .terminal w nb
  · exact sound.1 _ b

/-- Theorem M at a fixed level `j ≥ 1` (the original statement). -/
theorem transfer_sound {j : Nat} (hj : 0 < j) {BN LF : Pos → CutState → Prop}
    {rep : Pos → CutState → Col → Option Col} (cl : Closed BN LF rep)
    (K1a : ∀ Q cs, BN Q cs ∨ LF Q cs → ¬ Four (img j Q cs (fullFill j)) false)
    (K1aW : ∀ Q cs c, BN Q cs → Free Q c →
      ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false)
    (K1b : ∀ Q cs c e m, BN Q cs → Free Q c → rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      FillOK j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m →
      Four (img j (play (play Q c false) e true)
        (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) m) true)
    (K4 : ∀ Q cs m, LF Q cs → FillOK j Q cs m → Live (img j Q cs m) → WWin false (img j Q cs m)) :
    ∀ Q cs m, (BN Q cs ∨ LF Q cs) → FillOK j Q cs m → WWin false (img j Q cs m) :=
  transfer_sound_gen cl (.inl hj) K1a K1aW K1b K4

end PairLeaf180.MidCut

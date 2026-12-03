import TheoremSWComplete

/-!
# Middle-cut transfer, part 10: official column-cut tables with externally certified leaves

`TableSpecExt` is Layer 0's `TableSpec` with one more kind of Black representative: `B_ext` rows, whose whole
official cone is won by an external argument (for example a middle-cut certificate through `leaf_cone_win`).
`table_ext_sound` is the corresponding copy of `representative_table_sw_sound`; the small private helper lemmas of
`TheoremSWComplete.lean` are re-proved here from its public interface.  Nothing in Layer 0 is modified.
-/

namespace PairLeaf180.MidCut.TableExt

open SW
open Complete

/-- the representative conditions with an extra class of externally certified Black leaves -/
structure TableSpecExt (B_leaf B_ext B_node W_rep : Pos → Prop) : Prop where
  representatives : ∀ p, (B_leaf p ∨ B_node p ∨ W_rep p) →
    p.h % 2 = 0 ∧ (∀ c, Stack (p.col c)) ∧ Live p
  blackNode : ∀ p, B_node p → ∀ c, Free p c → ∀ v, Variant p c false v →
    ¬ Four v false ∧ (∃ j, Free v j) ∧ Represented W_rep v
  whiteReply : ∀ p, W_rep p → ∃ e, Free p e ∧ ∀ v, Variant p e true v →
    Four v true ∨ ((∃ j, Free v j) ∧ Represented (fun b => B_leaf b ∨ B_ext b ∨ B_node b) v)
  leaf : ∀ p, B_leaf p → ∀ r, Cone p r →
    ∃ M : CrossPairing (posToBoard6 r), PairLeafProp r.h (posToBoard6 r) M
  ext : ∀ p, B_ext p → ∀ r, Cone p r → WWin false r

theorem cone_live' {p r : Pos} (path : Cone p r) (live : Live p) : Live r := by
  obtain ⟨noB, noW, c, free⟩ := live
  exact ⟨fun win => noB ((four_cone path _).mp win), fun win => noW ((four_cone path _).mp win),
    c, (free_cone path c).mpr free⟩

theorem cone_stacks' {p r : Pos} (path : Cone p r) : (∀ c, Stack (p.col c)) → ∀ c, Stack (r.col c) := by
  induction path with
  | base => exact id
  | step _ ok _ ih => exact fun stacks => ih (stack_stretch ok stacks)

theorem cone_even' {p r : Pos} (path : Cone p r) : p.h % 2 = 0 → r.h % 2 = 0 := by
  induction path with
  | base => exact id
  | step k _ _ ih =>
    intro even
    apply ih
    simp only [stretch]
    omega

theorem reflect_cone' {p r : Pos} (path : Cone p r) : Cone (mirrorPos p) (mirrorPos r) :=
  (mirror_cone p r).mpr path

theorem represented_cone' {S : Pos → Prop} {v r : Pos} (rep : Represented S v) (tail : Cone v r) :
    Represented S r := by
  obtain ⟨p, hp, path | path⟩ := rep
  · exact ⟨p, hp, .inl (cone_trans path tail)⟩
  · exact ⟨p, hp, .inr (cone_trans path tail)⟩

theorem reflect_represented' {S : Pos → Prop} {r : Pos} (rep : Represented S r) :
    Represented S (mirrorPos r) := by
  obtain ⟨p, hp, path | path⟩ := rep
  · exact ⟨p, hp, .inr (reflect_cone' path)⟩
  · exact ⟨p, hp, .inl (by simpa only [mirror_invol] using reflect_cone' path)⟩

theorem represented_elim' {S P : Pos → Prop}
    (direct : ∀ p, S p → ∀ r, Cone p r → P r)
    (reflect : ∀ r, P r → P (mirrorPos r)) : ∀ r, Represented S r → P r := by
  rintro r ⟨p, hp, path | path⟩
  · exact direct p hp r path
  · have reversePath : Cone p (mirrorPos r) := by simpa only [mirror_invol] using reflect_cone' path
    simpa only [mirror_invol] using reflect _ (direct p hp _ reversePath)

theorem reflect_live' {p : Pos} (live : Live p) : Live (mirrorPos p) := by
  obtain ⟨noB, noW, c, free⟩ := live
  refine ⟨fun h => noB ((mirror_four p false).mp h), fun h => noW ((mirror_four p true).mp h),
    mirrorCol c, ?_⟩
  have := (mirror_free p c).mpr free
  exact this

/-- A White stone creates no Black four, also after a stretch (variants of a White move). -/
theorem white_variant_safe' {p v : Pos} {c : Col} (safe : ¬ Four p false) (hv : Variant p c true v) :
    ¬ Four v false := by
  have before (q : Pos) : Four (play q c true) false → Four q false := by
    rintro ⟨cs, off, base, pat, pos, cells⟩
    refine ⟨cs, off, base, pat, pos, fun i => ⟨(cells i).1, ?_⟩⟩
    have stone := (cells i).2
    by_cases col : cs i = c
    · by_cases row : base + off i = (q.col (cs i)).top
      · simp only [play, col, ↓reduceIte, putAxis] at stone
        simp only [col] at row
        simp [row] at stone
      · simpa only [play, ite_eq_left col, putAxis, ite_eq_right row] using stone
    · simpa only [play, ite_eq_right col] using stone
  rcases hv with rfl | ⟨k, ok, _, rfl, _⟩
  · exact fun win => safe (before _ win)
  · exact fun win => safe ((four_stretch ok false).mp (before _ win))

/-- **Soundness with external leaves.** -/
theorem table_ext_sound (B_leaf B_ext B_node W_rep : Pos → Prop)
    (spec : TableSpecExt B_leaf B_ext B_node W_rep) :
    (∀ p r, (B_leaf p ∨ B_ext p ∨ B_node p) → Cone p r → WWin false r) ∧
    (∀ p r, W_rep p → Cone p r → WWin true r) := by
  let S : Pos → Prop := fun b => B_leaf b ∨ B_ext b ∨ B_node b
  -- Black positions: represented, and live (a non-live externally certified position is handled directly)
  let B (r : Pos) := Represented S r ∧ Live r
  let W (r : Pos) := Represented W_rep r
  have whiteRep {p : Pos} (hp : W_rep p) := spec.representatives p (.inr (.inr hp))
  have wlive : ∀ r, W r → Live r := represented_elim'
    (fun _ hp _ path => cone_live' path (whiteRep hp).2.2) (fun _ => reflect_live')
  -- every represented Black position is won or has all Black moves into W
  have bedge0 : ∀ r, Represented S r → WWin false r ∨ ∀ c, Free r c → W (play r c false) := by
    refine represented_elim' (S := S) ?_ ?_
    · intro p hp r path
      rcases hp with leaf | ext | node
      · obtain ⟨even, stacks, live⟩ := spec.representatives p (.inl leaf)
        exact .inl (pairleaf_implies_wwin (cone_live' path live) (cone_even' path even)
          (cone_stacks' path stacks) (spec.leaf p leaf r path))
      · exact .inl (spec.ext p ext r path)
      · right
        intro c free
        obtain ⟨_, stacks, _⟩ := spec.representatives p (.inr (.inl node))
        obtain ⟨v, variant, tail⟩ := move_transfer_bprime false stacks path free
        have edge := spec.blackNode p node c ((free_cone path c).mp free) v variant
        exact represented_cone' edge.2.2 tail
    · rintro r (win | edges)
      · exact .inl ((mirror_wwin false r).mpr win)
      · right
        intro c free
        have child := reflect_represented' (edges (mirrorCol c) free)
        simpa only [mirror_play, mirrorCol_invol] using child
  have wedge : ∀ r, W r → ∃ e, Free r e ∧
      ((Four (play r e true) true ∧ ¬ Four (play r e true) false) ∨ B (play r e true)) := by
    -- first the version with `Represented S` in place of `B`
    have pre : ∀ r, W r → ∃ e, Free r e ∧ ¬ Four (play r e true) false ∧
        (Four (play r e true) true ∨ ((∃ j, Free (play r e true) j) ∧ Represented S (play r e true))) := by
      refine represented_elim' (S := W_rep) ?_ ?_
      · intro p hp r path
        obtain ⟨e, free, replies⟩ := spec.whiteReply p hp
        have legal := (free_cone path e).mpr free
        refine ⟨e, legal, ?_⟩
        obtain ⟨v, variant, tail⟩ := move_transfer_bprime true (whiteRep hp).2.1 path legal
        have safe : ¬ Four (play r e true) false := fun bad =>
          white_variant_safe' (whiteRep hp).2.2.1 variant ((four_cone tail false).mp bad)
        refine ⟨safe, ?_⟩
        rcases replies v variant with win | ⟨⟨j, fj⟩, next⟩
        · exact .inl ((four_cone tail true).mpr win)
        · exact .inr ⟨⟨j, (free_cone tail j).mpr fj⟩, represented_cone' next tail⟩
      · rintro r ⟨e, free, safe, child⟩
        refine ⟨mirrorCol e, (mirror_free r e).mpr free, ?_⟩
        rw [← mirror_play]
        refine ⟨fun bad => safe ((mirror_four _ _).mp bad), ?_⟩
        rcases child with win | ⟨⟨j, fj⟩, next⟩
        · exact .inl ((mirror_four _ _).mpr win)
        · refine .inr ⟨⟨mirrorCol j, (mirror_free _ j).mpr fj⟩, reflect_represented' next⟩
    intro r hr
    obtain ⟨e, free, safe, out⟩ := pre r hr
    refine ⟨e, free, ?_⟩
    by_cases win : Four (play r e true) true
    · exact .inl ⟨win, safe⟩
    · rcases out with w | ⟨room, rep⟩
      · exact absurd w win
      · exact .inr ⟨rep, safe, win, room⟩
  have bedge : ∀ r, B r → WWin false r ∨ ∀ c, Free r c → W (play r c false) :=
    fun r hr => bedge0 r hr.1
  obtain ⟨black, white⟩ := finite_table_sound B W (fun r hr => hr.2) wlive bedge wedge
  refine ⟨?_, fun p r hp path => white r ⟨p, hp, .inl path⟩⟩
  intro p r hp path
  -- either `r` is live (then it is in `B`) or it is already decided
  by_cases live : Live r
  · exact black r ⟨⟨p, hp, .inl path⟩, live⟩
  · rcases bedge0 r ⟨p, hp, .inl path⟩ with win | edges
    · exact win
    · -- a represented Black node or leaf representative is live along its cone; only `B_ext` rows can fail
      -- to be live, and those are won by `spec.ext`
      rcases hp with leaf | ext | node
      · exact absurd (cone_live' path (spec.representatives p (.inl leaf)).2.2) live
      · exact spec.ext p ext r path
      · exact absurd (cone_live' path (spec.representatives p (.inr (.inl node))).2.2) live

end PairLeaf180.MidCut.TableExt

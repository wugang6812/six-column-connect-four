import GapTransport

namespace PairLeaf180.SW

abbrev Slot := Fin 4

def Pattern (cs : Slot → Col) (off : Slot → Nat) : Prop :=
  ((∀ i, cs i = cs 0) ∧ (∀ i, off i = i.val)) ∨
  ((∀ i, (cs i).val = (cs 0).val + i.val) ∧
    ((∀ i, off i = 0) ∨
     (∀ i, off i = i.val) ∨
     (∀ i, off i = 3 - i.val)))

def Four (p : Pos) (white : Bool) : Prop :=
  ∃ (cs : Slot → Col) (off : Slot → Nat) (base : Nat),
    Pattern cs off ∧ 0 < base ∧
    ∀ i, base + off i ≤ p.h ∧
      (p.col (cs i)).read (base + off i) = .stone white

theorem offset_bound {cs off} (pat : Pattern cs off) (i : Slot) :
    off i ≤ 3 := by
  have hi := i.isLt
  rcases pat with ⟨_, f⟩ | ⟨_, f | f | f⟩ <;> rw [f i] <;> omega

theorem pattern_pair {cs off} (pat : Pattern cs off) (i j : Slot) :
    dist (cs i) (cs j) ≤ 3 ∧
    off j < off i + need (cs i) (cs j) := by
  have hi := i.isLt
  have hj := j.isLt
  rcases pat with ⟨c, f⟩ | ⟨c, f | f | f⟩
  · rw [c i, c j, f i, f j]
    simp [dist, need] <;> omega
  all_goals
    have ei := c i
    have ej := c j
    rw [f i, f j]
    unfold need dist
    (repeat' split) <;> omega

theorem window_sides {p : Pos} {l u : Rank} (b : Bounds p l u)
    {cs off} (pat : Pattern cs off) (z : Nat) :
    (∀ i, z + off i < u (cs i)) ∨
    ((∃ j, u (cs j) ≤ z + off j) ∧ ∀ i, l (cs i) < z + off i) := by
  classical
  by_cases high : ∃ j, u (cs j) ≤ z + off j
  · refine .inr ⟨high, ?_⟩
    obtain ⟨j, hj⟩ := high
    intro i
    obtain ⟨d, dy⟩ := pattern_pair pat i j
    have sep := b.sep (cs i) (cs j) d
    omega
  · left
    intro i
    by_cases e : z + off i < u (cs i)
    · exact e
    · exact False.elim (high ⟨i, by omega⟩)

theorem four_stretch {p : Pos} {l : Rank}
    (ok : Allowed p l) (x : Bool) :
    Four (stretch p l) x ↔ Four p x := by
  obtain ⟨u, b⟩ := ok
  constructor
  · rintro ⟨cs, off, z, pat, pos, h⟩
    rcases window_sides b pat z with low | ⟨⟨j, hj⟩, high⟩
    · refine ⟨cs, off, z, pat, pos, ?_⟩
      intro i
      have bound := (b.band (cs i)).2.2.1
      have lt := low i
      have e := same_below_upper (b.band (cs i)) lt
      exact ⟨by omega, e.symm.trans (h i).2⟩
    · have w := width b (cs j)
      have two := (b.band (cs j)).2.1
      have oj := offset_bound pat j
      have base : 3 ≤ z := by omega
      refine ⟨cs, off, z - 2, pat, by omega, ?_⟩
      intro i
      obtain ⟨cap, stone⟩ := h i
      change z + off i ≤ p.h + 2 at cap
      have row : z - 2 + off i = z + off i - 2 := by omega
      have gt : ¬ z + off i ≤ l (cs i) := by have := high i; omega
      refine ⟨by omega, ?_⟩
      simpa only [stretch, cutAxis, down, ite_eq_right gt, row] using stone
  · rintro ⟨cs, off, z, pat, pos, h⟩
    rcases window_sides b pat z with low | ⟨_, high⟩
    · refine ⟨cs, off, z, pat, pos, ?_⟩
      intro i
      have cap := (h i).1
      exact ⟨by change z + off i ≤ p.h + 2; omega,
        (same_below_upper (b.band (cs i)) (low i)).trans (h i).2⟩
    · refine ⟨cs, off, z + 2, pat, by omega, ?_⟩
      intro i
      obtain ⟨cap, stone⟩ := h i
      have gt : ¬ z + 2 + off i ≤ l (cs i) := by have := high i; omega
      have row : z + 2 + off i - 2 = z + off i := by omega
      refine ⟨by change z + 2 + off i ≤ p.h + 2; omega, ?_⟩
      simpa only [stretch, cutAxis, down, ite_eq_right gt, row] using stone

theorem four_cone {p r : Pos} (path : Cone p r) (x : Bool) :
    Four r x ↔ Four p x := by
  induction path with
  | base => exact Iff.rfl
  | step k hk _ ih => exact ih.trans (four_stretch hk x)

structure Stack (s : Axis) : Prop where
  positive : 0 < s.top
  floor : s.read 0 = .floor
  material : ∀ y, 0 < y → y < s.top → ∃ x, s.read y = .stone x
  air : ∀ y, s.top ≤ y → s.read y = .air

def putAxis (s : Axis) (x : Bool) : Axis :=
  ⟨s.top + 1, fun y => if y = s.top then .stone x else s.read y⟩

def play (p : Pos) (c : Col) (x : Bool) : Pos :=
  ⟨p.h, fun j => if j = c then putAxis (p.col j) x else p.col j⟩

theorem not_air_below {s : Axis} (hs : Stack s)
    {y : Nat} (hy : y < s.top) : s.read y ≠ .air := by
  by_cases e : y = 0
  · subst y
    simp [hs.floor]
  · obtain ⟨x, hx⟩ := hs.material y (by omega) hy
    simp [hx]

theorem landing_mark {h : Nat} {s : Axis} (hs : Stack s)
    (cap : s.top ≤ h) :
    Mark h s.read s.top := by
  have pos := hs.positive
  refine Or.inr (Or.inr ⟨pos, cap, ?_⟩)
  rw [hs.air _ (Nat.le_refl _)]
  exact Ne.symm (not_air_below hs (by omega))

theorem move_mark_other {h : Nat} {s : Axis} (hs : Stack s) (x : Bool)
    (y : Nat) (a : y ≠ s.top) (b : y ≠ s.top + 2) :
    Mark h (putAxis s x).read y ↔ Mark h s.read y := by
  have t := hs.positive
  have c : y - 2 ≠ s.top := by omega
  simp [Mark, putAxis, a, c]

theorem move_mark_at_top {h : Nat} {s : Axis} (hs : Stack s)
    (cap : s.top ≤ h) (x : Bool) :
    Mark h (putAxis s x).read s.top ↔
      Cell.stone x ≠ s.read (s.top - 2) := by
  have pos := hs.positive
  have a : s.top ≠ h + 1 := by omega
  have b : s.top ≠ h + 2 := by omega
  have c : s.top - 2 ≠ s.top := by omega
  simp [Mark, putAxis, a, b, c, pos, cap]

theorem move_mark_top_plus_one {h : Nat} {s : Axis} (hs : Stack s)
    (cap : s.top ≤ h) (x : Bool) :
    Mark h (putAxis s x).read (s.top + 1) := by
  by_cases ceiling : s.top + 1 = h + 1
  · exact Or.inl ceiling
  · have pos := hs.positive
    have old : s.top + 1 - 2 < s.top := by omega
    have ne₁ : s.top + 1 ≠ s.top := by omega
    have ne₂ : s.top + 1 - 2 ≠ s.top := by omega
    refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    simpa only [putAxis, ite_eq_right ne₁, ite_eq_right ne₂,
      hs.air (s.top + 1) (by omega)] using Ne.symm (not_air_below hs old)

theorem move_mark_top_plus_two {h : Nat} {s : Axis} (hs : Stack s)
    (cap : s.top ≤ h) (x : Bool) :
    Mark h (putAxis s x).read (s.top + 2) := by
  by_cases room : s.top + 2 ≤ h
  · refine Or.inr (Or.inr ⟨by omega, room, ?_⟩)
    have e : s.top + 2 - 2 = s.top := by omega
    simp [putAxis, e, hs.air (s.top + 2) (by omega)]
  · by_cases one : s.top + 2 = h + 1
    · exact Or.inl one
    · exact Or.inr (Or.inl (by omega))

theorem short_column_keeps_mark {h : Nat} {s : Axis} (hs : Stack s)
    (cap : s.top ≤ h) (short : s.top ≤ 2) (x : Bool) :
    Mark h (putAxis s x).read s.top := by
  apply (move_mark_at_top hs cap x).mpr
  have e : s.top - 2 = 0 := by omega
  simp [e, hs.floor]

def postAnchor (t a : Nat) : Nat := if a < t then a else a + 1

def Supported (t a : Nat) : Prop := a < t ∨ a = t + 1

def AirAbove (s : Axis) : Prop := ∀ y, s.top ≤ y → s.read y = .air

theorem supported_of_band {h : Nat} {s : Axis} {l u : Nat}
    (g : Band h s l u) : Supported s.top l := by
  rcases g.2.2.2 with ⟨e, _⟩ | ⟨e, _⟩
  · exact .inl e
  · exact .inr e

theorem supported_shift {t a b : Nat}
    (ha : Supported t a) (hb : Supported t b) :
    Supported (up a t) (up a b) := by
  unfold Supported at *
  unfold up
  (repeat' split) <;> omega

theorem post_square (t a b : Nat) :
    postAnchor (up a t) (up a b) =
      up (postAnchor t a) (postAnchor t b) := by
  unfold postAnchor up
  (repeat' split) <;> omega

theorem above_cut {s : Axis} (hs : AirAbove s) {a : Nat}
    (ha : Supported s.top a) : AirAbove (cutAxis s a) := by
  intro y hy
  apply hs
  change up a s.top ≤ y at hy
  unfold Supported at ha
  unfold up at hy
  unfold down
  split at hy <;> split <;> omega

theorem air_cut_eq {s : Axis} (hs : AirAbove s) :
    cutAxis s (s.top + 1) = s := by
  apply Axis.ext
  · simp [cutAxis, up]
  · funext y
    by_cases le : y ≤ s.top + 1
    · simp [cutAxis, down, le]
    · change s.read (down (s.top + 1) y) = s.read y
      rw [show down (s.top + 1) y = y - 2 from ite_eq_right le,
        hs _ (by omega), hs y (by omega)]

theorem above_put {s : Axis} (hs : AirAbove s) (x : Bool) :
    AirAbove (putAxis s x) := by
  intro y hy
  change s.top + 1 ≤ y at hy
  have ne : y ≠ s.top := by omega
  simpa [putAxis, ne] using hs y (by omega)

theorem put_cut {s : Axis} (hs : AirAbove s) (x : Bool)
    {a : Nat} (ha : Supported s.top a) :
    cutAxis (putAxis s x) (postAnchor s.top a) =
      putAxis (cutAxis s a) x := by
  rcases ha with stone | air
  · have t : up a s.top = s.top + 2 := by
      unfold up
      split <;> omega
    have t' : up a (s.top + 1) = s.top + 1 + 2 := by
      unfold up
      split <;> omega
    apply Axis.ext
    · simp [cutAxis, putAxis, postAnchor, stone, t, t']
    · funext y
      have atRow : down a y = s.top ↔ y = s.top + 2 := by
        unfold down
        split <;> omega
      simp only [cutAxis, putAxis, postAnchor, ite_eq_left stone, t, atRow]
  · subst a
    have e : postAnchor s.top (s.top + 1) = (putAxis s x).top + 1 := by
      simp [postAnchor, putAxis]
    rw [e, air_cut_eq (above_put hs x), air_cut_eq hs]

theorem put_series_axis {s : Axis} (hs : AirAbove s) (x : Bool)
    (as : List Nat) (ha : ∀ a ∈ as, Supported s.top a) :
    evalAxis (putAxis s x) (as.map (postAnchor s.top)) =
      putAxis (evalAxis s as) x := by
  have aux (n : Nat) : ∀ (v : Axis) (ks : List Nat),
      ks.length ≤ n → AirAbove v →
      (∀ k ∈ ks, Supported v.top k) →
      evalAxis (putAxis v x) (ks.map (postAnchor v.top)) =
        putAxis (evalAxis v ks) x := by
    induction n with
    | zero =>
      intro v ks hn _ _
      cases ks with
      | nil => rfl
      | cons a as => simp at hn
    | succ n ih =>
      intro v ks hn hv hks
      cases ks with
      | nil => rfl
      | cons a ks =>
        have va := hks a (by simp)
        have maps :
            (ks.map (postAnchor v.top)).map (up (postAnchor v.top a)) =
            (ks.map (up a)).map (postAnchor (cutAxis v a).top) := by
          simp only [List.map_map, Function.comp_def, cutAxis, post_square]
        change evalAxis (putAxis v x)
          (postAnchor v.top a :: ks.map (postAnchor v.top)) = _
        rw [eval_cons, put_cut hv x va, maps,
          eval_cons v a ks]
        apply ih
        · simp at hn ⊢
          omega
        · exact above_cut hv va
        · intro z hz
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
          exact supported_shift va (hks b (by simp [hb]))
  exact aux as.length s as (Nat.le_refl _) hs ha

def postRank (p : Pos) (c : Col) (k : Rank) : Rank :=
  fun j => if j = c then postAnchor (p.col c).top (k j) else k j

theorem physical_move_series {p : Pos} (c : Col) (x : Bool)
    (hs : AirAbove (p.col c)) (ks : List Rank)
    (ok : ∀ k ∈ ks, Allowed p k) :
    series (play p c x) (ks.map (postRank p c)) =
      play (series p ks) c x := by
  apply Pos.ext
  · simp [series, play]
  · funext j
    by_cases e : j = c
    · subst j
      have h : ∀ a ∈ profile c ks, Supported (p.col c).top a := by
        intro a mem
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
        obtain ⟨u, hu⟩ := ok k hk
        exact supported_of_band (hu.band c)
      simpa [series, play, profile, postRank, List.map_map, Function.comp_def]
        using put_series_axis hs x (profile c ks) h
    · simp [series, play, profile, postRank, List.map_map, Function.comp_def, e]

-- Including j = c makes the width check part of the same predicate.
def Slack (p : Pos) (c : Col) (l u : Rank) : Prop :=
  l c < (p.col c).top ∨
    ∀ j, dist c j ≤ 3 → l c + need c j + 1 ≤ u j

theorem fails_only_air {p : Pos} {l u : Rank} {c : Col}
    (b : Bounds p l u) (bad : ¬ Slack p c l u) :
    l c = (p.col c).top + 1 := by
  rcases supported_of_band (b.band c) with h | h
  · exact False.elim (bad (.inl h))
  · exact h

theorem tight_of_failure {p : Pos} {l u : Rank} {c : Col}
    (b : Bounds p l u) (bad : ¬ Slack p c l u) :
    ∃ j, dist c j ≤ 3 ∧ u j = l c + need c j := by
  apply Classical.byContradiction
  intro no
  apply bad
  right
  intro j near
  have le := b.sep c j near
  have ne : u j ≠ l c + need c j := fun eq => no ⟨j, near, eq⟩
  omega

theorem repaired_slack {p : Pos} {c : Col} {k l u : Rank}
    (air : k c = (p.col c).top + 1)
    (b : Bounds p l u)
    (early_or_late : Slack p c l u ∨ Below k l) :
    Slack (stretch p k) c (imageRank k l) (imageRank k u) := by
  have top : up (k c) (p.col c).top = (p.col c).top := by
    unfold up
    split <;> omega
  rcases supported_of_band (b.band c) with mat | lair
  · left
    exact (up_lt _ _ _).mpr mat
  · right
    intro j near
    have same : up (k c) (l c) = l c := by
      unfold up
      split <;> omega
    change up (k c) (l c) + need c j + 1 ≤ up (k j) (u j)
    rw [same]
    rcases early_or_late with old | late
    · rcases old with impossible | h
      · omega
      · have margin := h j near
        unfold up
        split <;> omega
    · have ord := late j
      have pos := (b.band j).1.2.2.1
      have margin := b.sep c j near
      unfold up
      split <;> omega

def OneStep (a b : Pos) : Prop :=
  ∃ k, Allowed a k ∧ stretch a k = b

def Variant (a : Pos) (c : Col) (x : Bool) (v : Pos) : Prop :=
  v = play a c x ∨
    (∃ k, Allowed a k ∧ Free (stretch a k) c ∧
      v = play (stretch a k) c x ∧ ¬ OneStep (play a c x) v)

theorem one_in_cone {a b : Pos} (h : OneStep a b) : Cone a b := by
  obtain ⟨k, hk, rfl⟩ := h
  exact .step k hk (.base _)

theorem retain_or_discard {a r : Pos} {c : Col} {x : Bool} {k : Rank}
    (free : Free a c) (ok : Allowed a k)
    (path : Cone (play (stretch a k) c x) r) :
    ∃ v, Variant a c x v ∧ Cone v r := by
  classical
  by_cases covered : OneStep (play a c x) (play (stretch a k) c x)
  · exact ⟨play a c x, .inl rfl, cone_trans (one_in_cone covered) path⟩
  · exact ⟨play (stretch a k) c x,
      .inr ⟨k, ok, (free_stretch ok c).mpr free, rfl, covered⟩, path⟩

theorem variant_observations {v r : Pos} (path : Cone v r) :
    (∀ x, Four r x ↔ Four v x) ∧ (∀ c, Free r c ↔ Free v c) :=
  ⟨four_cone path, free_cone path⟩

def holes (p : Pos) : Nat :=
  (p.h + 1 - (p.col 0).top) + (p.h + 1 - (p.col 1).top) +
  (p.h + 1 - (p.col 2).top) + (p.h + 1 - (p.col 3).top) +
  (p.h + 1 - (p.col 4).top) + (p.h + 1 - (p.col 5).top)

theorem holes_play {p : Pos} {c : Col} (legal : Free p c) (x : Bool) :
    holes (play p c x) + 1 = holes p := by
  have choices : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
    have hc := c.isLt
    have v : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨
        c.val = 3 ∨ c.val = 4 ∨ c.val = 5 := by omega
    rcases v with v | v | v | v | v | v
    · exact .inl (Fin.ext v)
    · exact .inr (.inl (Fin.ext v))
    · exact .inr (.inr (.inl (Fin.ext v)))
    · exact .inr (.inr (.inr (.inl (Fin.ext v))))
    · exact .inr (.inr (.inr (.inr (.inl (Fin.ext v)))))
    · exact .inr (.inr (.inr (.inr (.inr (Fin.ext v)))))
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Free, holes, play, putAxis] at * <;> omega

def Live (p : Pos) : Prop :=
  ¬ Four p false ∧ ¬ Four p true ∧ ∃ c, Free p c

-- false denotes Black to play, true denotes White to play.
inductive WWin : Bool → Pos → Prop where
  | terminal {p : Pos} {turn : Bool}
      (white : Four p true) (black : ¬ Four p false) : WWin turn p
  | black {p : Pos} (live : Live p)
      (reply : ∀ c, Free p c → WWin true (play p c false)) :
      WWin false p
  | white {p : Pos} (live : Live p) (c : Col) (free : Free p c)
      (child : WWin false (play p c true)) : WWin true p

-- B and W denote sets of physical positions, including all represented
-- stretches and both accepted orientations of a representative.
theorem finite_table_sound
    (B W : Pos → Prop)
    (blive : ∀ p, B p → Live p)
    (wlive : ∀ p, W p → Live p)
    (bedge : ∀ p, B p →
      WWin false p ∨ ∀ c, Free p c → W (play p c false))
    (wedge : ∀ p, W p → ∃ c, Free p c ∧
      ((Four (play p c true) true ∧ ¬ Four (play p c true) false) ∨
        B (play p c true))) :
    (∀ p, B p → WWin false p) ∧ (∀ p, W p → WWin true p) := by
  let M (n : Nat) := ∀ p : Pos, holes p = n →
    (B p → WWin false p) ∧ (W p → WWin true p)
  have step : ∀ n, (∀ m, m < n → M m) → M n := by
    intro n ih p hn
    constructor
    · intro bp
      rcases bedge p bp with leaf | edge
      · exact leaf
      · apply WWin.black (blive p bp)
        intro c hc
        have dec := holes_play hc false
        exact (ih _ (by omega) (play p c false) rfl).2 (edge c hc)
    · intro wp
      obtain ⟨c, hc, win | next⟩ := wedge p wp
      · exact .white (wlive p wp) c hc (.terminal win.1 win.2)
      · have dec := holes_play hc true
        exact .white (wlive p wp) c hc
          ((ih _ (by omega) (play p c true) rfl).1 next)
  have all (n : Nat) : M n := Nat.strongRecOn n step
  exact ⟨fun p => (all (holes p) p rfl).1,
    fun p => (all (holes p) p rfl).2⟩

-- ============================================================================
-- Completion: Live-board distinct-color theorem (repairs Finding 1) &
-- Unconditional Lemma M / Theorem B′ (`variantsCol` coverage)
-- ============================================================================

theorem live_wide_gap_distinct_colors {p : Pos} {c : Col} {l u : Nat}
    (hs : Stack (p.col c)) (noB : ¬ Four p false) (noW : ¬ Four p true)
    (adj : Adj p.h (p.col c).read l u) (l2 : 2 ≤ l) (lt : l < (p.col c).top)
    (ucap : u ≤ p.h + 1) (wide : l + 4 ≤ u) :
    (p.col c).read l ≠ (p.col c).read (l - 1) := by
  intro heq
  obtain ⟨w, hw⟩ := hs.material (l - 1) (by omega) (by omega)
  have h1 : (p.col c).read l = .stone w := heq.trans hw
  have h2 : (p.col c).read (l + 1) = .stone w := by
    have hn : ¬ Mark p.h (p.col c).read (l + 1) := adj.2.2.2 (l + 1) (by omega) (by omega)
    have hper : (p.col c).read (l + 1) = (p.col c).read (l + 1 - 2) :=
      Classical.byContradiction fun hne =>
        hn (Or.inr (Or.inr ⟨by omega, by omega, hne⟩))
    simpa [show l + 1 - 2 = l - 1 by omega] using hper.trans hw
  have h3 : (p.col c).read (l + 2) = .stone w := by
    have hn : ¬ Mark p.h (p.col c).read (l + 2) := adj.2.2.2 (l + 2) (by omega) (by omega)
    have hper : (p.col c).read (l + 2) = (p.col c).read (l + 2 - 2) :=
      Classical.byContradiction fun hne =>
        hn (Or.inr (Or.inr ⟨by omega, by omega, hne⟩))
    simpa [show l + 2 - 2 = l by omega] using hper.trans h1
  have hfour : Four p w := by
    refine ⟨fun _ => c, fun i => i.val, l - 1, Or.inl ⟨fun _ => rfl, fun _ => rfl⟩, by omega, ?_⟩
    intro i
    have hiLt : i.val ≤ 3 := by omega
    change l - 1 + i.val ≤ p.h ∧ (p.col c).read (l - 1 + i.val) = .stone w
    refine ⟨by omega, ?_⟩
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hi with e | e | e | e <;> simp [e]
    · exact hw
    · simpa [show l - 1 + 1 = l by omega] using h1
    · simpa [show l - 1 + 2 = l + 1 by omega] using h2
    · simpa [show l - 1 + 3 = l + 2 by omega] using h3
  cases w
  · exact noB hfour
  · exact noW hfour

theorem stack_cut {h l u : Nat} {s : Axis}
    (hs : Stack s) (g : Band h s l u) : Stack (cutAxis s l) := by
  rcases supported_of_band g with hmat | hair
  · have l2 : 2 ≤ l := g.2.1
    refine ⟨by change 0 < up l s.top; unfold up; split <;> omega, ?_, ?_, ?_⟩
    · change s.read (down l 0) = .floor
      have h0 : down l 0 = 0 := ite_eq_left (Nat.zero_le l)
      rw [h0, hs.floor]
    · intro y hy1 hy2
      change y < up l s.top at hy2
      have htop : up l s.top = s.top + 2 := ite_eq_right (by omega)
      rw [htop] at hy2
      have hd1 : 0 < down l y := by unfold down; split <;> omega
      have hd2 : down l y < s.top := by unfold down; split <;> omega
      exact hs.material (down l y) hd1 hd2
    · exact above_cut hs.air (supported_of_band g)
  · rw [hair, air_cut_eq hs.air]
    exact hs

theorem stack_stretch {p : Pos} {x : Rank} (hx : Allowed p x)
    (stacks : ∀ j, Stack (p.col j)) (j : Col) :
    Stack ((stretch p x).col j) := by
  obtain ⟨u, hu⟩ := hx
  exact stack_cut (stacks j) (hu.band j)

theorem slack_lift {p : Pos} {c : Col} {x v l u : Rank}
    (stacks : ∀ j, Stack (p.col j)) (freeC : Free p c)
    (px : Bounds p x v) (bl : Bounds p l u) (sl : Slack p c l u) :
    Slack (stretch p x) c (imageRank x l) (imageRank x u) := by
  let t := (p.col c).top
  rcases supported_of_band (bl.band c) with hmat | hair
  · left
    exact (up_lt _ _ _).mpr hmat
  · rcases supported_of_band (px.band c) with hxmat | hxair
    · have htMark : Mark p.h (p.col c).read t := landing_mark (stacks c) freeC
      have hvle : v c ≤ t := by
        rcases endpoint_outside (px.band c).1 htMark with hle | hge
        · omega
        · exact hge
      right
      intro j near
      have hlup : imageRank x l c = l c + 2 := by
        change up (x c) (l c) = l c + 2
        unfold up
        split <;> omega
      have hjdist : dist j c ≤ 3 := by simpa only [dist_symm c j] using near
      have hjsep : x j + need j c ≤ v c := px.sep j c hjdist
      have hneed : need j c = need c j := need_symm c j
      have hneedPos : 1 ≤ need c j := by unfold need; split <;> omega
      have hsl : l c + need c j + 1 ≤ u j := by
        rcases sl with hm | hr
        · omega
        · exact hr j near
      have hxlt : x j < u j := by omega
      have huup : imageRank x u j = u j + 2 := by
        change up (x j) (u j) = u j + 2
        unfold up
        split <;> omega
      rw [hlup, huup]
      omega
    · exact repaired_slack hxair bl (.inl sl)

private theorem adj_put_band {h l u : Nat} {s : Axis} (hs : Stack s) (cap : s.top ≤ h)
    (col : Bool) (g : Band h s l u) (hmat : l < s.top) :
    ∃ u1 ≥ u, Band h (putAxis s col) l u1 := by
  have htMark : Mark h s.read s.top := landing_mark hs cap
  have hu_le_top : u ≤ s.top := by
    rcases endpoint_outside g.1 htMark with hle | hge
    · omega
    · exact hge
  have hl2 : 2 ≤ l := g.2.1
  have hl_ne_top : l ≠ s.top := by omega
  have hl_ne_top2 : l ≠ s.top + 2 := by omega
  have hm_l : Mark h (putAxis s col).read l :=
    (move_mark_other hs col l hl_ne_top hl_ne_top2).mpr g.1.1
  have hmat' : (putAxis s col).read l ≠ (putAxis s col).read (l - 1) := by
    have hlt1 : l ≠ s.top := by omega
    have hlt2 : l - 1 ≠ s.top := by omega
    have hmb := g.2.2.2
    rcases hmb with ⟨_, hne⟩ | ⟨heq, _⟩
    · simp [putAxis, hlt1, hlt2, hne]
    · omega
  by_cases hut : u = s.top
  · subst hut
    by_cases hdiff : Cell.stone col ≠ s.read (s.top - 2)
    · refine ⟨s.top, Nat.le_refl _, ⟨hm_l, (move_mark_at_top hs cap col).mpr hdiff, g.1.2.2.1, ?_⟩, hl2, ?_, Or.inl ⟨by simp [putAxis]; omega, hmat'⟩⟩
      · intro y hy1 hy2
        have yne1 : y ≠ s.top := by omega
        have yne2 : y ≠ s.top + 2 := by omega
        rw [move_mark_other hs col y yne1 yne2]
        exact g.1.2.2.2 y hy1 hy2
      · omega
    · refine ⟨s.top + 1, by omega, ⟨hm_l, move_mark_top_plus_one hs cap col, by omega, ?_⟩, hl2, by omega, Or.inl ⟨by simp [putAxis]; omega, hmat'⟩⟩
      intro y hy1 hy2
      by_cases ylt : y < s.top
      · have yne1 : y ≠ s.top := by omega
        have yne2 : y ≠ s.top + 2 := by omega
        rw [move_mark_other hs col y yne1 yne2]
        exact g.1.2.2.2 y hy1 ylt
      · have hytop : y = s.top := by omega
        subst hytop
        intro hm
        exact hdiff ((move_mark_at_top hs cap col).mp hm)
  · have hult : u < s.top := by omega
    have hu_ne1 : u ≠ s.top := by omega
    have hu_ne2 : u ≠ s.top + 2 := by omega
    refine ⟨u, Nat.le_refl _, ⟨hm_l, (move_mark_other hs col u hu_ne1 hu_ne2).mpr g.1.2.1, g.1.2.2.1, ?_⟩, hl2, g.2.2.1, Or.inl ⟨by simp [putAxis]; omega, hmat'⟩⟩
    intro y hy1 hy2
    have yne1 : y ≠ s.top := by omega
    have yne2 : y ≠ s.top + 2 := by omega
    rw [move_mark_other hs col y yne1 yne2]
    exact g.1.2.2.2 y hy1 hy2

theorem slack_post_allowed {p : Pos} {c : Col} {l u : Rank} (col : Bool)
    (stacks : ∀ j, Stack (p.col j)) (freeC : Free p c)
    (b : Bounds p l u) (sl : Slack p c l u) :
    Allowed (play p c col) (postRank p c l) := by
  classical
  rcases supported_of_band (b.band c) with hmat | hair
  · obtain ⟨uc1, huc1_ge, hbandC⟩ := adj_put_band (stacks c) freeC col (b.band c) hmat
    let u1 : Rank := fun j => if j = c then uc1 else u j
    refine ⟨u1, ⟨?_, ?_⟩⟩
    · intro j
      by_cases hj : j = c
      · subst hj
        simpa [play, postRank, postAnchor, hmat, u1] using hbandC
      · simpa [play, postRank, hj, u1] using b.band j
    · intro i j near
      have hsep := b.sep i j near
      have hle : u j ≤ u1 j := by
        by_cases hj : j = c
        · subst hj; simpa [u1] using huc1_ge
        · simp [u1, hj]
      by_cases hi : i = c
      · have hpi : postRank p c l i = l i := by subst hi; simp [postRank, postAnchor, hmat]
        rw [hpi]
        omega
      · have hpi : postRank p c l i = l i := by simp [postRank, hi]
        rw [hpi]
        omega
  · have hsl : ∀ j, dist c j ≤ 3 → l c + need c j + 1 ≤ u j := by
      rcases sl with hm | hr
      · omega
      · exact hr
    have hslSelf := hsl c (by simp [dist])
    have hdistSelf : need c c = 4 := by simp [need]
    have hcapC : u c ≤ p.h + 1 := (b.band c).2.2.1
    have hucEq : u c = p.h + 1 := by
      rcases (b.band c).2.2.2 with ⟨hlt, _⟩ | ⟨_, hue⟩
      · omega
      · exact hue
    have htopRoom : (p.col c).top + 5 ≤ p.h + 1 := by omega
    have hair' : AirAbove (putAxis (p.col c) col) := above_put (stacks c).air col
    have hbandC : Band p.h (putAxis (p.col c) col) ((p.col c).top + 2) (p.h + 1) := by
      refine ⟨⟨move_mark_top_plus_two (stacks c) freeC col, Or.inl rfl, by omega, ?_⟩, ?_, Nat.le_refl _, Or.inr ⟨rfl, rfl⟩⟩
      · intro y hy1 hy2 hm
        rcases hm with rfl | rfl | ⟨_, _, hneq⟩
        · omega
        · omega
        · have hyA1 : (putAxis (p.col c) col).read y = .air := hair' y (by simp [putAxis]; omega)
          have hyA2 : (putAxis (p.col c) col).read (y - 2) = .air := hair' (y - 2) (by simp [putAxis]; omega)
          exact hneq (hyA1.trans hyA2.symm)
      · have := (stacks c).positive
        omega
    refine ⟨u, ⟨?_, ?_⟩⟩
    · intro j
      by_cases hj : j = c
      · subst hj
        have hpost : postRank p j l j = (p.col j).top + 2 := by
          simp [postRank, postAnchor, hair]
        rw [hpost]
        simpa [play, hucEq] using hbandC
      · simpa [play, postRank, hj] using b.band j
    · intro i j near
      by_cases hi : i = c
      · subst hi
        have hnotlt : ¬ (l i < (p.col i).top) := by omega
        have hpost : postRank p i l i = l i + 1 := by
          simp [postRank, postAnchor, hnotlt]
        rw [hpost]
        have := hsl j near
        omega
      · simpa [postRank, hi] using b.sep i j near

theorem all_slack_series_cone {c : Col} (col : Bool) :
    ∀ (n : Nat) (p : Pos) (ks : List Rank),
      ks.length ≤ n →
      (∀ j, Stack (p.col j)) →
      Free p c →
      (∀ k ∈ ks, ∃ u, Bounds p k u ∧ Slack p c k u) →
      Cone (play p c col) (play (series p ks) c col) := by
  intro n
  induction n with
  | zero =>
    intro p ks hn _ _ _
    cases ks with
    | nil => rw [series_nil]; exact .base _
    | cons _ _ => simp at hn
  | succ n ih =>
    intro p ks hn stacks freeC ok
    cases ks with
    | nil => rw [series_nil]; exact .base _
    | cons k ks =>
      obtain ⟨u, bk, slk⟩ := ok k (by simp)
      have hkAll : Allowed p k := ⟨u, bk⟩
      have hpostAll : Allowed (play p c col) (postRank p c k) :=
        slack_post_allowed col stacks freeC bk slk
      have hcomm : stretch (play p c col) (postRank p c k) = play (stretch p k) c col := by
        apply Pos.ext
        · simp [stretch, play]
        · funext j
          by_cases hj : j = c
          · subst hj
            simpa [stretch, play, postRank] using
              put_cut (stacks j).air col (supported_of_band (bk.band j))
          · simp [stretch, play, postRank, hj]
      have hsub := ih (stretch p k) (ks.map (imageRank k)) (by simp at hn ⊢; omega)
        (stack_stretch hkAll stacks) ((free_stretch hkAll c).mpr freeC)
        (fun z hz => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          obtain ⟨uw, buw, slw⟩ := ok w (by simp [hw])
          exact ⟨imageRank k uw, (bounds_transport bk w uw).mpr buw,
            slack_lift stacks freeC bk buw slw⟩)
      have hstep : Cone (play p c col) (play (stretch p k) c col) := by
        apply Cone.step (postRank p c k) hpostAll
        rw [hcomm]
        exact .base _
      rw [series_cons p k ks]
      exact cone_trans hstep hsub

private theorem perm_move_to_front {α : Type} (xs : List α) (a : α) (ys : List α) :
    (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    have h1 : (x :: (xs ++ a :: ys)).Perm (x :: (a :: (xs ++ ys))) := List.Perm.cons x ih
    exact h1.trans (List.Perm.swap a x (xs ++ ys))

private theorem chain_split_ge {pre : List Rank} {k : Rank} {suf : List Rank}
    (hc : Chain (pre ++ k :: suf)) : ∀ y ∈ suf, Below k y := by
  induction pre with
  | nil =>
    intro y hy
    exact hc.1 y hy
  | cons x xs ih =>
    exact ih hc.2

private theorem exists_bad_or_all_good {α : Type} (P : α → Prop) :
    ∀ xs : List α,
      (∀ x ∈ xs, P x) ∨
      ∃ pre x suf, xs = pre ++ x :: suf ∧ (∀ y ∈ pre, P y) ∧ ¬ P x := by
  classical
  intro xs
  induction xs with
  | nil => exact .inl (fun _ h => by cases h)
  | cons x xs ih =>
    by_cases px : P x
    · rcases ih with hall | ⟨pre, y, suf, heq, hpre, hnot⟩
      · exact .inl fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact px
          · exact hall z hz
      · refine .inr ⟨x :: pre, y, suf, by simp [heq], ?_, hnot⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact px
        · exact hpre z hz
    · exact .inr ⟨[], x, xs, rfl, (fun _ h => by cases h), px⟩

/-- Unconditional Constructive Lemma M / Theorem B′ (`variantsCol` completeness):
    For every `r ∈ Cone(a)` and legal move `c` at `r`, there exists a variant `v ∈ Variants(a, c, col)`
    whose C-cone contains `play r c col`. -/
theorem move_transfer_bprime {a r : Pos} {c : Col} (col : Bool)
    (stacks : ∀ j, Stack (a.col j))
    (path : Cone a r) (freeR : Free r c) :
    ∃ v, Variant a c col v ∧ Cone v (play r c col) := by
  classical
  obtain ⟨xs, hchain, hok, hr⟩ := sorted_cone path
  have freeA : Free a c := (free_cone path c).mp freeR
  let Good (k : Rank) : Prop := ∃ u, Bounds a k u ∧ Slack a c k u
  rcases exists_bad_or_all_good Good xs with allGood | ⟨pre, k, suf, heq, hpre, hbad⟩
  · refine ⟨play a c col, .inl rfl, ?_⟩
    rw [← hr]
    exact all_slack_series_cone col xs.length a xs (Nat.le_refl _) stacks freeA allGood
  · subst heq
    have hkAllowed : Allowed a k := hok k (by simp)
    obtain ⟨uk, buk⟩ := hkAllowed
    have hkAllowed' : Allowed a k := ⟨uk, buk⟩
    have hkNotSlack : ¬ Slack a c k uk := fun h => hbad ⟨uk, buk, h⟩
    have hkAir : k c = (a.col c).top + 1 := fails_only_air buk hkNotSlack
    have hsufGe : ∀ y ∈ suf, Below k y := chain_split_ge hchain
    let rest := pre ++ suf
    have hperm : ∀ j, (profile j (pre ++ k :: suf)).Perm (profile j (k :: rest)) := by
      intro j
      change ((pre ++ k :: suf).map (fun r => r j)).Perm ((k :: (pre ++ suf)).map (fun r => r j))
      simpa only [List.map_append, List.map_cons] using
        perm_move_to_front (pre.map (fun r => r j)) (k j) (suf.map (fun r => r j))
    have hser : series (stretch a k) (rest.map (imageRank k)) = r := by
      rw [← series_cons a k rest]
      exact (series_profiles a hperm).symm.trans hr
    have hrestGood : ∀ z ∈ rest.map (imageRank k),
        ∃ u, Bounds (stretch a k) z u ∧ Slack (stretch a k) c z u := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_append.mp hw with hwp | hws
      · obtain ⟨uw, buw, slw⟩ := hpre w hwp
        exact ⟨imageRank k uw, (bounds_transport buk w uw).mpr buw,
          repaired_slack hkAir buw (.inl slw)⟩
      · obtain ⟨uw, buw⟩ := hok w (by simp [hws])
        exact ⟨imageRank k uw, (bounds_transport buk w uw).mpr buw,
          repaired_slack hkAir buw (.inr (hsufGe w hws))⟩
    have hcone : Cone (play (stretch a k) c col) (play r c col) := by
      rw [← hser]
      exact all_slack_series_cone col (rest.map (imageRank k)).length (stretch a k)
        (rest.map (imageRank k)) (Nat.le_refl _)
        (stack_stretch hkAllowed' stacks) ((free_stretch hkAllowed' c).mpr freeA) hrestGood
    exact retain_or_discard freeA hkAllowed' hcone

end PairLeaf180.SW

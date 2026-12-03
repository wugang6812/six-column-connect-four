import OpeningGlue
import SWTableChecker

namespace PairLeaf180.AllEven

open SW

abbrev Rep.Fits (p : Rep) := ∀ c, (p.cols c).len ≤ p.h

theorem Rep.cap (p : Rep) (h : p.Fits) (c : Col) : (p.pos.col c).top ≤ p.pos.h + 1 :=
  Nat.succ_le_succ (h c)

abbrev Rep.gBoard (p : Rep) (h : p.Fits) := posToGBoard p.pos (p.cap h)

theorem Rep.gBoard_pos (p : Rep) (h : p.Fits) : gBoardToPos (p.gBoard h) = p.pos :=
  gBoardToPos_posToGBoard _ _ (Complete.board6ToPos_stacks _ _)

theorem gBoardToPos_inj {a b : GBoard} (h : gBoardToPos a = gBoardToPos b) : a = b := by
  rw [← posToGBoard_gBoardToPos a, ← posToGBoard_gBoardToPos b]
  congr

theorem gFree_iff (b : GBoard) (c : Col) : Free (gBoardToPos b) c ↔ (b.cols c).length < b.h := by
  simp [Free, gBoardToPos, colAxis, Nat.lt_iff_add_one_le]

theorem gBoardToPos_play (b : GBoard) (c : Col) (who : Bool) (h) :
    gBoardToPos (playColG b c who h) = play (gBoardToPos b) c (!who) := by
  refine Pos.ext rfl (funext fun i => ?_)
  by_cases e : i = c <;> simp [gBoardToPos, playColG, play, e, put_colAxis]

private def toCell : Option Bool → Cell
  | some x => .stone (!x)
  | none => .air

private theorem toCell_inj {x y} (eq : toCell x = toCell y) : x = y := by
  cases x with
  | none => cases y <;> simp_all [toCell]
  | some x => cases y <;> simp_all [toCell]

private theorem gRead (b : GBoard) (c : Col) (y : Nat) :
    ((gBoardToPos b).col c).read (y+1) = toCell (cellAt (b.cols c) y) := by
  by_cases h : y < (b.cols c).length
  · simp [gBoardToPos, colAxis, cellAt, h, toCell]
  · simp [gBoardToPos, colAxis, cellAt, h, toCell]

private theorem len_stretch {b : GBoard} {r} (clear : IsClearG b r) (c : Col) :
    ((stretchBoardG b r clear).cols c).length = up r (b.cols c).length := by
  change (stretchColG r _).length = _
  rcases clearG_col_dichotomy clear c with h | h
  · rw [stretchColG_length_short (by omega), up, ite_eq_left (by omega)]
  · have := clearG_bounds clear
    rw [stretchColG_length_tall (by omega) (by omega), up, ite_eq_right (by omega)]

/-- The physical constant boundary is generally different from the lower marked rank. -/
theorem gBoardToPos_stretch {b : GBoard} {r} (clear : IsClearG b r) :
    gBoardToPos (stretchBoardG b r clear) = stretch (gBoardToPos b) (fun _ => r) := by
  have rb := clearG_bounds clear
  refine Pos.ext rfl (funext fun c => Axis.ext ?_ (funext fun y => ?_))
  · change (((stretchBoardG b r clear).cols c).map Bool.not).length+1 =
        up r (((b.cols c).map Bool.not).length+1)
    rw [List.length_map, List.length_map, len_stretch clear]
    rcases clearG_col_dichotomy clear c with h | h <;> unfold up <;> (repeat' split) <;> omega
  · change _ = ((gBoardToPos b).col c).read (down r y)
    cases y with
    | zero => rfl
    | succ y =>
      by_cases h : y+1 ≤ r
      · rw [down, ite_eq_left h, gRead, gRead]
        exact congrArg toCell (stretchColG_low_eq clear c (by omega))
      · rw [down, ite_eq_right h, show y+1-2 = (y-2)+1 by omega, gRead, gRead]
        exact congrArg toCell (stretchColG_high_eq clear c (by omega))

private theorem last_mark {P : Nat → Prop} {a b} (pa : P a) (le : a ≤ b) :
    ∃ l, a ≤ l ∧ l ≤ b ∧ P l ∧ ∀ y, l < y → y ≤ b → ¬ P y := by
  induction b with
  | zero => exact ⟨a, by omega, le, pa, by intros; omega⟩
  | succ b ih =>
    by_cases h : P (b+1)
    · exact ⟨_, le, Nat.le_refl _, h, by intros; omega⟩
    · have ne : a ≠ b+1 := fun e => h (e ▸ pa)
      obtain ⟨l, al, lb, pl, last⟩ := ih (by omega)
      exact ⟨l, al, by omega, pl, fun y ly yb => by
        by_cases e : y = b+1
        · simpa only [e] using h
        · exact last y ly (by omega)⟩

private theorem first_mark {P : Nat → Prop} {a b} (pb : P b) (le : a ≤ b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ P u ∧ ∀ y, a ≤ y → y < u → ¬ P y := by
  obtain ⟨l, _, hl, pl, last⟩ := last_mark (P := fun j => P (b-j)) (a := 0)
    (by simpa using pb) (Nat.zero_le (b-a))
  refine ⟨b-l, by omega, by omega, pl, fun y ay yu => ?_⟩
  simpa only [show b-(b-y) = y by omega] using last (b-y) (by omega) (by omega)

private theorem gEnvelope {b : GBoard} {r} (clear : IsClearG b r) (c : Col) :
    ∃ l u, Band b.h ((gBoardToPos b).col c) l u ∧ l+1 ≤ r ∧ r+4 ≤ u := by
  let s := (gBoardToPos b).col c
  have rb := clearG_bounds clear
  change ∃ l u, Band b.h s l u ∧ l+1 ≤ r ∧ r+4 ≤ u
  have top : s.top = (b.cols c).length+1 := by simp [s, gBoardToPos, colAxis]
  have st : Stack s := colAxis_stack _
  rcases clearG_col_dichotomy clear c with short | tall
  · exact ⟨s.top+1, b.h+1, air_band st (by omega), by omega, by omega⟩
  have period (y : Nat) (lo : r ≤ y) (hi : y ≤ r+3) : s.read y = s.read (y-2) := by
    obtain ⟨z, rfl⟩ : ∃ z, y = z+3 := ⟨y-3, by omega⟩
    have e := clearG_tall_period2 clear c tall (i := z+2) (by omega) (by omega)
    change ((gBoardToPos b).col c).read ((z+2)+1) = ((gBoardToPos b).col c).read (z+1)
    rw [gRead, gRead]
    exact congrArg toCell e.symm
  have noMark (y : Nat) (lo : r ≤ y) (hi : y ≤ r+3) : ¬ Mark b.h s.read y := by
    rintro (h | h | ⟨_, _, ne⟩)
    · omega
    · omega
    · exact ne (period y lo hi)
  have two : Mark b.h s.read 2 := by
    obtain ⟨x, e⟩ := st.material 2 (by omega) (by omega)
    exact .inr (.inr ⟨by omega, by omega, by simp [e, st.floor]⟩)
  obtain ⟨l, l2, lr, ml, last⟩ := last_mark two (show 2 ≤ r-1 by omega)
  obtain ⟨u, ru, uh, mu, first⟩ := first_mark (P := Mark b.h s.read)
    (Or.inl rfl : Mark b.h s.read (b.h+1)) (show r+4 ≤ b.h+1 by omega)
  have interior (y : Nat) (ly : l < y) (yu : y < u) : ¬ Mark b.h s.read y := by
    if h : y < r then exact last y ly (by omega)
    else if h' : y ≤ r+3 then exact noMark y (by omega) h'
    else exact first y (by omega) yu
  refine ⟨l, u, ⟨⟨ml, mu, by omega, interior⟩, l2, uh, .inl ⟨by omega, ?_⟩⟩, by omega, ru⟩
  intro same
  have flat (y : Nat) (ly : l ≤ y) (yr : y ≤ r) : s.read y = s.read (y-1) := by
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases e : l = y+1
      · exact e ▸ same
      have e' : s.read (y+1) = s.read (y+1-2) := by
        apply Classical.byContradiction
        exact fun ne => interior (y+1) (by omega) (by omega) (.inr (.inr ⟨by omega, by omega, ne⟩))
      exact e'.trans (ih (by omega) (by omega)).symm
  obtain ⟨z, rz⟩ : ∃ z, r = z+2 := ⟨r-2, by omega⟩
  have same' := flat r (by omega) (by omega)
  change ((gBoardToPos b).col c).read r = ((gBoardToPos b).col c).read (r-1) at same'
  rw [rz, show z+2-1 = z+1 by omega, gRead, gRead] at same'
  exact clearG_tall_alt clear c tall (i := z+1) (by omega) (by omega) (toCell_inj same').symm

private theorem gTopMark (b : GBoard) (c : Col) :
    Mark b.h ((gBoardToPos b).col c).read ((gBoardToPos b).col c).top := by
  have cap := gBoardToPos_cap b c
  change _ ≤ b.h + 1 at cap
  by_cases free : ((gBoardToPos b).col c).top ≤ b.h
  · exact landing_mark (colAxis_stack _) free
  · exact .inl (by omega)

theorem gStretch_oneStep {b : GBoard} {r} (clear : IsClearG b r) :
    OneStep (gBoardToPos b) (gBoardToPos (stretchBoardG b r clear)) := by
  classical
  let l := fun c => (gEnvelope clear c).choose
  let u := fun c => (gEnvelope clear c).choose_spec.choose
  have env := fun c => (gEnvelope clear c).choose_spec.choose_spec
  have bands : ∀ c, Band (gBoardToPos b).h ((gBoardToPos b).col c) (l c) (u c) := fun c => (env c).1
  refine ⟨l, ⟨u, clear_bounds bands (fun c => (env c).2.1) (fun c => (env c).2.2)⟩, ?_⟩
  rw [gBoardToPos_stretch]
  exact (common_cut_eq bands (gTopMark b) (fun c => by have := (env c).2; dsimp [l]; omega)
    (fun c => by have := (env c).2; dsimp [u]; omega)).symm

theorem gCone_to_swCone {b b' : GBoard} (path : GCone b b') : Cone (gBoardToPos b) (gBoardToPos b') := by
  induction path with
  | refl => exact .base _
  | step _ clear ih => exact cone_trans ih (one_in_cone (gStretch_oneStep clear))

theorem gCone_trans {a b d : GBoard} (ab : GCone a b) (bd : GCone b d) : GCone a d := by
  induction bd with
  | refl => exact ab
  | step _ clear ih => exact .step ih clear

def mirrorGBoard (b : GBoard) : GBoard :=
  ⟨b.h, fun c => b.cols (Complete.mirrorCol c), fun c => b.hLe (Complete.mirrorCol c)⟩

@[simp] theorem mirrorGBoard_pos (b : GBoard) :
    gBoardToPos (mirrorGBoard b) = Complete.mirrorPos (gBoardToPos b) := rfl

@[simp] theorem mirrorGBoard_invol (b : GBoard) : mirrorGBoard (mirrorGBoard b) = b := by
  apply gBoardToPos_inj
  simp

private theorem mirror_clear {b : GBoard} {r} (clear : IsClearG b r) : IsClearG (mirrorGBoard b) r := by
  refine ⟨clear.1, fun y mark => clear.2 y ?_⟩
  rcases mark with h | h | ⟨c,h⟩ | ⟨c,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨_,h⟩))
  · exact .inr (.inr (.inr ⟨_,h⟩))

theorem mirror_gCone {a b : GBoard} (path : GCone a b) : GCone (mirrorGBoard a) (mirrorGBoard b) := by
  induction path with
  | refl => exact .refl _
  | step _ clear ih => exact .step ih (mirror_clear clear)

private instance (b : GBoard) (y : Nat) : Decidable (IsLandmarkG b y) := by
  unfold IsLandmarkG IsDefect
  infer_instance

/-- Only the five possible nearby landmarks need testing. -/
instance instDecidableClearG (b : GBoard) (r : Nat) : Decidable (IsClearG b r) :=
  decidable_of_iff (r ≤ b.h ∧ 3 ≤ r ∧ ∀ d : Fin 5, ¬ IsLandmarkG b (r+d.val-2)) (by
    constructor
    · rintro ⟨le,lo,test⟩
      refine ⟨le, fun y m => ?_⟩
      by_cases sep : r+2 < y ∨ y+2 < r
      · exact sep
      · let d : Fin 5 := ⟨y+2-r, by omega⟩
        have e : r+d.val-2 = y := by dsimp [d]; omega
        exact False.elim (test d (e ▸ m))
    · intro clear
      refine ⟨clear.1, (clearG_bounds clear).1, fun d m => ?_⟩
      have h := clear.2 _ m
      have := clearG_bounds clear
      have := d.isLt
      omega)

def isClearGBool (b : GBoard) (r : Nat) := decide (IsClearG b r)

private theorem gDefect_up {b : GBoard} {r} (clear : IsClearG b r) (c : Col) (l : Nat) :
    IsDefect ((stretchBoardG b r clear).cols c) (up r l) ↔ IsDefect (b.cols c) l := by
  unfold IsDefect
  rw [len_stretch clear, up_lt]
  change (_ ∧ _ ∧ cellAt (stretchColG r (b.cols c)) _ = cellAt (stretchColG r (b.cols c)) _) ↔ _
  by_cases h : l ≤ r
  · rw [up, ite_eq_left h, stretchColG_low_eq clear c (by omega), stretchColG_low_eq clear c (by omega)]
  · rw [up, ite_eq_right h, stretchColG_high_eq clear c (by omega), stretchColG_high_eq clear c (by omega)]
    have := clearG_bounds clear
    simp only [show l+2-1-2 = l-1 by omega, show l+2-2 = l by omega,
      show 1 ≤ l+2 by omega, show 1 ≤ l by omega]

private theorem landmark_image {b : GBoard} {r} (clear : IsClearG b r) (y : Nat) :
    IsLandmarkG (stretchBoardG b r clear) y ↔ ∃ l, IsLandmarkG b l ∧ up r l = y := by
  have rb := clearG_bounds clear
  have eh : up r b.h = b.h+2 := ite_eq_right (by omega)
  constructor
  · rintro (rfl | rfl | ⟨c,rfl⟩ | ⟨c,d⟩)
    · exact ⟨0, .inl rfl, rfl⟩
    · exact ⟨b.h, .inr (.inl rfl), eh⟩
    · exact ⟨_, .inr (.inr (.inl ⟨c,rfl⟩)), (len_stretch clear c).symm⟩
    · have back (l) (e : up r l = y) := (gDefect_up clear c l).mp (e ▸ d)
      by_cases low : y ≤ r
      · have e : up r y = y := ite_eq_left low
        exact ⟨y, .inr (.inr (.inr ⟨c,back _ e⟩)), e⟩
      by_cases high : r+2 < y
      · have e : up r (y-2) = y := by rw [up, ite_eq_right (by omega)]; omega
        exact ⟨_, .inr (.inr (.inr ⟨c,back _ e⟩)), e⟩
      rcases d with ⟨_, hy, eq⟩
      rw [len_stretch clear, up] at hy
      rcases clearG_col_dichotomy clear c with short | tall
      · rw [ite_eq_left (by omega)] at hy
        omega
      · change cellAt (stretchColG r _) _ = cellAt (stretchColG r _) _ at eq
        rw [stretchColG_low_eq clear c (by omega), stretchColG_low_eq clear c (by omega)] at eq
        exact False.elim (clearG_tall_alt clear c tall (by omega) (by omega) eq)
  · rintro ⟨l, (rfl | rfl | ⟨c,rfl⟩ | ⟨c,d⟩), rfl⟩
    · exact .inl rfl
    · exact .inr (.inl eh)
    · exact .inr (.inr (.inl ⟨c,(len_stretch clear c).symm⟩))
    · exact .inr (.inr (.inr ⟨c,(gDefect_up clear c l).mpr d⟩))

private theorem clear_up {b : GBoard} {r} (clear : IsClearG b r) (s : Nat) :
    IsClearG (stretchBoardG b r clear) (up r s) ↔ IsClearG b s := by
  have rb := clearG_bounds clear
  have sep (l) (mark : IsLandmarkG b l) :
      (up r s+2 < up r l ∨ up r l+2 < up r s) ↔ (s+2 < l ∨ l+2 < s) := by
    have := clear.2 l mark
    unfold up
    (repeat' split) <;> omega
  have height : (stretchBoardG b r clear).h = up r b.h := (ite_eq_right (by omega)).symm
  constructor
  · intro h
    refine ⟨(up_le ..).mp (height ▸ h.1), fun l m => (sep l m).mp ?_⟩
    exact h.2 _ ((landmark_image clear _).mpr ⟨l,m,rfl⟩)
  · intro h
    refine ⟨height ▸ (up_le ..).mpr h.1, fun y m => ?_⟩
    obtain ⟨l,mark,rfl⟩ := (landmark_image clear y).mp m
    exact (sep l mark).mpr (h.2 l mark)

private theorem clear_center {b : GBoard} {s} (hs : IsClearG b s) :
    IsClearG (stretchBoardG b s hs) (s+1) := by
  have := clearG_bounds hs
  refine ⟨show s+1 ≤ b.h+2 by omega, fun y m => ?_⟩
  obtain ⟨l,mark,rfl⟩ := (landmark_image hs y).mp m
  have := hs.2 l mark
  unfold up
  split <;> omega

private theorem stretch_adjacent {b : GBoard} {r} (a : IsClearG b r) (a' : IsClearG b (r+1)) :
    stretchBoardG b r a = stretchBoardG b (r+1) a' := by
  apply gBoardToPos_inj
  rw [gBoardToPos_stretch, gBoardToPos_stretch]
  classical
  let l := fun c => (gEnvelope a c).choose
  let u := fun c => (gEnvelope a c).choose_spec.choose
  have env := fun c => (gEnvelope a c).choose_spec.choose_spec
  have bands : ∀ c, Band (gBoardToPos b).h ((gBoardToPos b).col c) (l c) (u c) := fun c => (env c).1
  have same (q : Nat) (lo : r ≤ q) (hi : q ≤ r+1) := common_cut_eq (q := q) bands (gTopMark b)
    (fun c => by have := (env c).2; dsimp [l]; omega)
    (fun c => by have := (env c).2; dsimp [u]; omega)
  exact (same r (by omega) (by omega)).trans (same (r+1) (by omega) (by omega)).symm

private theorem stretch_diamond {b : GBoard} {r s} (hr : IsClearG b r) (hs : IsClearG b s) :
    stretchBoardG (stretchBoardG b r hr) (up r s) ((clear_up hr s).mpr hs) =
    stretchBoardG (stretchBoardG b s hs) (up s r) ((clear_up hs r).mpr hr) := by
  apply gBoardToPos_inj
  simp only [gBoardToPos_stretch]
  exact Pos.ext rfl (funext fun c => Axis.ext (push_diamond ..) (funext fun y =>
    congrArg ((gBoardToPos b).col c).read (pull_diamond r s y)))

private theorem free_gCone {b b' : GBoard} (path : GCone b b') (c : Col) :
    (b'.cols c).length < b'.h ↔ (b.cols c).length < b.h := by
  simpa only [← gFree_iff] using free_cone (gCone_to_swCone path) c

private theorem free_cut {b : GBoard} {r} (clear : IsClearG b r) {c : Col} (h : (b.cols c).length < b.h) :
    ((stretchBoardG b r clear).cols c).length < (stretchBoardG b r clear).h :=
  (free_gCone (.step (.refl _) clear) c).mpr h

/-- Variant zero is the direct move. Variant one repairs the unique obstructed cut. -/
def variantsG (b : GBoard) (c : Col) (who : Bool) : List GBoard :=
  if h : (b.cols c).length < b.h then
    let s := (b.cols c).length+3
    playColG b c who h :: (if hs : IsClearG b s then
      if IsClearG b (s+1) then [] else [playColG (stretchBoardG b s hs) c who (free_cut hs h)]
      else [])
  else []

private theorem variantG_cases {b : GBoard} {c : Col} {who : Bool} {q : GBoard}
    (h : (b.cols c).length < b.h) :
    q ∈ variantsG b c who ↔ q = playColG b c who h ∨
      ∃ hs : IsClearG b ((b.cols c).length+3), ¬ IsClearG b ((b.cols c).length+3+1) ∧
        q = playColG (stretchBoardG b _ hs) c who (free_cut hs h) := by
  unfold variantsG
  rw [dite_eq_left h]
  dsimp only
  split <;> (try split) <;> simp_all

private theorem play_congr_board {a b : GBoard} {c who h} (e : a = b) :
    playColG a c who h = playColG b c who (e ▸ h) := by cases e; rfl

private theorem stretch_congr_cut {a : GBoard} {r s} (hr : IsClearG a r) (e : r = s) :
    stretchBoardG a r hr = stretchBoardG a s (e ▸ hr) := by cases e; rfl

private theorem direct_transfer {b : GBoard} {r} (hr : IsClearG b r) {c : Col} (who : Bool)
    (h : (b.cols c).length < b.h) :
    ∃ q ∈ variantsG b c who, GCone q (playColG (stretchBoardG b r hr) c who (free_cut hr h)) := by
  have direct := (variantG_cases (who := who) h).mpr (.inl rfl)
  by_cases tight : r = (b.cols c).length+3
  · subst r
    by_cases next : IsClearG b ((b.cols c).length+3+1)
    · refine ⟨_,direct,?_⟩
      have e := stretch_adjacent hr next
      rw [play_congr_board e, play_stretch_commute next h who (by omega)]
      exact .step (.refl _) _
    · exact ⟨_, (variantG_cases h).mpr (.inr ⟨hr,next,rfl⟩), .refl _⟩
  · refine ⟨_,direct,?_⟩
    rw [play_stretch_commute hr h who tight]
    exact .step (.refl _) _

/-- Every variant after one cut is covered by a variant before it. -/
private theorem variants_cut {b : GBoard} {r} (hr : IsClearG b r) {c : Col} (who : Bool)
    (h : (b.cols c).length < b.h) {v} (hv : v ∈ variantsG (stretchBoardG b r hr) c who) :
    ∃ q ∈ variantsG b c who, GCone q v := by
  let s := (b.cols c).length+3
  have h' := free_cut hr h
  rcases (variantG_cases h').mp hv with rfl | ⟨ht, noNext, rfl⟩
  · exact direct_transfer hr who h
  by_cases e : r = s
  · have len : ((stretchBoardG b r hr).cols c).length = (b.cols c).length := by
      rw [len_stretch, up, ite_eq_left (by dsimp [s] at e; omega)]
    have tight : ((stretchBoardG b r hr).cols c).length+3 = r := by rw [len]; exact e.symm
    have hc := clear_center hr
    have adj := stretch_adjacent ht (by rw [tight]; exact hc)
    obtain ⟨q, mem, path⟩ := direct_transfer hr who h
    refine ⟨q, mem, ?_⟩
    rw [play_congr_board adj, play_stretch_commute _ h' who (by omega)]
    have repaired : IsClearG (playColG (stretchBoardG b r hr) c who h')
        (((stretchBoardG b r hr).cols c).length+3+1) := by
      rw [tight]
      subst r
      exact clearG_after_prestretch_play h who hr
    exact .step path repaired
  · have tt : ((stretchBoardG b r hr).cols c).length+3 = up r s := by
      rw [len_stretch]; dsimp [s]; unfold up
      rcases clearG_col_dichotomy hr c with h | h <;> (repeat' split) <;> omega
    have tn : ((stretchBoardG b r hr).cols c).length+3+1 = up r (s+1) := by
      rw [tt]; unfold up; (repeat' split) <;> omega
    have hs := (clear_up hr s).mp (by rw [← tt]; exact ht)
    have hn : ¬ IsClearG b (s+1) := fun h => noNext (by rw [tn]; exact (clear_up hr (s+1)).mpr h)
    have source := (variantG_cases (who := who) h).mpr (.inr ⟨hs, hn, rfl⟩)
    refine ⟨_, source, ?_⟩
    have ne : up s r ≠ ((stretchBoardG b s hs).cols c).length+3 := by
      rw [len_stretch]; dsimp [s] at *; unfold up; (repeat' split) <;> omega
    have swap := (stretch_congr_cut ht tt).trans (stretch_diamond hr hs)
    rw [play_congr_board swap, play_stretch_commute _ (free_cut hs h) who ne]
    exact .step (.refl _) _

theorem global_move_transfer {b b' : GBoard} (path : GCone b b') (c : Col) (who : Bool)
    (legal : (b'.cols c).length < b'.h) :
    (b.cols c).length < b.h ∧ ∃ q ∈ variantsG b c who, GCone q (playColG b' c who legal) := by
  refine ⟨(free_gCone path c).mp legal, ?_⟩
  have cover {a z : GBoard} (steps : GCone a z) (hz : (z.cols c).length < z.h) :
      ∀ v ∈ variantsG z c who, ∃ q ∈ variantsG a c who, GCone q v := by
    induction steps with
    | refl => exact fun v hv => ⟨v,hv,.refl _⟩
    | step _ clear ih =>
      intro v hv
      have f := (free_gCone (.step (.refl _) clear) c).mp hz
      obtain ⟨w, hw, wv⟩ := variants_cut clear who f hv
      obtain ⟨q, hq, qw⟩ := ih f w hw
      exact ⟨q,hq,gCone_trans qw wv⟩
  exact cover path legal _ ((variantG_cases legal).mpr (.inl rfl))

instance instDecidableEqGBoard : DecidableEq GBoard := fun a b =>
  decidable_of_iff (a.h = b.h ∧ ∀ c, a.cols c = b.cols c)
    ⟨fun h => GBoard.ext_cols h.1 h.2, by rintro rfl; exact ⟨rfl,fun _ => rfl⟩⟩

def applyGCuts (b : GBoard) : List Nat → Option GBoard
  | [] => some b
  | r :: rs => if h : IsClearG b r then applyGCuts (stretchBoardG b r h) rs else none

theorem applyGCuts_sound {b d : GBoard} {rs : List Nat} (ok : applyGCuts b rs = some d) : GCone b d := by
  induction rs generalizing b with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact .refl _
  | cons r rs ih =>
    unfold applyGCuts at ok
    split at ok
    next clear => exact gCone_trans (.step (.refl _) clear) (ih ok)
    next => contradiction

private def airLower (p : Pos) : Rank := fun c => (p.col c).top+1

theorem cone_of_no_ranks {p v : Pos} (empty : (allowedRanks p).isEmpty = true) (path : Cone p v) : v = p := by
  cases path with
  | base => rfl
  | step k hk _ =>
    have mem := mem_allowedRanks.mpr hk
    rw [List.isEmpty_iff.mp empty] at mem
    contradiction

private theorem cone_only_air {p v : Pos} (path : Cone p v) (st : ∀ c, Stack (p.col c))
    (onlyAir : ∀ k, Allowed p k → k = airLower p) : ∃ n, v = airExtendPos p n := by
  induction path with
  | base => exact ⟨0, rfl⟩
  | @step a v k hk _ ih =>
    have ek := onlyAir k hk
    subst k
    have cut : stretch a (airLower a) = airExtendPos a 1 :=
      Pos.ext rfl (funext fun c => air_cut_eq (st c).air)
    obtain ⟨n, eq⟩ := ih (stack_stretch hk st) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := unlift_allowed hk hz
      rw [onlyAir x hx, cut]
      funext c
      exact ite_eq_left (Nat.le_refl _))
    refine ⟨n+1, eq.trans ?_⟩
    rw [cut]
    exact Pos.ext (by change a.h+2*1+2*n = a.h+2*(n+1); omega) rfl

theorem cone_pure_air_of_allowedRanks {p v : Pos} (st : ∀ c, Stack (p.col c))
    (air : ∀ k ∈ allowedRanks p, ∀ c, k c = (p.col c).top+1) (path : Cone p v) :
    ∃ n, v = airExtendPos p n :=
  cone_only_air path st (fun k hk => funext (air k (mem_allowedRanks.mpr hk)))

theorem gCone_pure_air {b : GBoard} {r} (clear : IsClearG b r)
    (above : ∀ c, (b.cols c).length ≤ r) (n : Nat) :
    ∃ d, GCone b d ∧ gBoardToPos d = airExtendPos (gBoardToPos b) n := by
  induction n generalizing b with
  | zero => exact ⟨_, .refl _, rfl⟩
  | succ n ih =>
    have next : IsClearG (stretchBoardG b r clear) r := by
      simpa only [up, Nat.le_refl, ↓reduceIte] using (clear_up clear r).mpr clear
    have low (c : Col) : ((stretchBoardG b r clear).cols c).length ≤ r := by
      rw [len_stretch, up, ite_eq_left (above c)]
      exact above c
    obtain ⟨d, path, e⟩ := ih next low
    refine ⟨d, gCone_trans (.step (.refl _) clear) path, e.trans ?_⟩
    rw [gBoardToPos_pure_air_stretch b r clear above]
    exact Pos.ext (by change b.h+2*1+2*n = b.h+2*(n+1); omega) rfl

/-- The rank test is at the starting board. Unlifting rules out new material ranks at any depth. -/
def strictGateAt (p : Pos) (cap : ∀ c, (p.col c).top ≤ p.h+1) : Bool :=
  let ranks := allowedRanks p
  ranks.isEmpty || (ranks.all (fun k => decide (∀ c, k c = (p.col c).top+1)) &&
    (List.range (p.h+1)).any fun r =>
      let b := posToGBoard p cap
      decide (∀ c, (b.cols c).length ≤ r) && isClearGBool b r)

def strictCToGGateCheck (p : Rep) : Bool :=
  if h : p.Fits then strictGateAt p.pos (p.cap h) else false

theorem strictGateAt_sound {p v : Pos} {cap} (st : ∀ c, Stack (p.col c))
    (ok : strictGateAt p cap = true) (path : Cone p v) :
    ∃ d, GCone (posToGBoard p cap) d ∧ gBoardToPos d = v := by
  rcases Bool.or_eq_true_iff.mp ok with empty | air
  · exact ⟨_, .refl _, (gBoardToPos_posToGBoard p cap st).trans (cone_of_no_ranks empty path).symm⟩
  · obtain ⟨ranks, test⟩ := Bool.and_eq_true_iff.mp air
    obtain ⟨r, _, both⟩ := List.any_eq_true.mp test
    obtain ⟨low, clear⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨n, eq⟩ := cone_pure_air_of_allowedRanks st
      (fun k hk => of_decide_eq_true (List.all_eq_true.mp ranks k hk)) path
    obtain ⟨d, g, e⟩ := gCone_pure_air (of_decide_eq_true clear) (of_decide_eq_true low) n
    exact ⟨d,g,by simpa only [gBoardToPos_posToGBoard p cap st, eq] using e⟩

theorem strictCToGGate_sound {p : Rep} (fit : p.Fits) {v}
    (ok : strictCToGGateCheck p = true) (path : Cone p.pos v) :
    ∃ d, GCone (p.gBoard fit) d ∧ gBoardToPos d = v :=
  strictGateAt_sound (Complete.board6ToPos_stacks _ _)
    (by simpa only [strictCToGGateCheck, dite_eq_left fit] using ok) path

def hasWhiteFourBool (p : Rep) := repFour p true

theorem hasWhiteFourBool_spec (p : Rep) : hasWhiteFourBool p = true ↔ Four p.pos true := repFour_spec p true

def hybridLiveCheck (p : Rep) : Bool :=
  !repFour p false && !hasWhiteFourBool p && decide (∃ c, Free p.pos c)

theorem hybridLiveCheck_sound {p : Rep} (ok : hybridLiveCheck p = true) : Live p.pos := by
  obtain ⟨⟨b,w⟩,free⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  exact ⟨fun h => by simp [(repFour_spec p false).mpr h] at b,
    fun h => by simp [(hasWhiteFourBool_spec p).mpr h] at w, of_decide_eq_true free⟩

theorem hybrid_cone_live {p r : Pos} (path : Cone p r) (live : Live p) : Live r := by
  obtain ⟨c,h⟩ := live.2.2
  exact ⟨fun b => live.1 ((four_cone path false).mp b),
    fun w => live.2.1 ((four_cone path true).mp w), c, (free_cone path c).mpr h⟩

theorem hybridPairLeaf {p : Rep} {cert} (ok : leafCheck p cert = true) {r}
    (path : Cone p.pos r) : WWin false r := by
  have stacks {a z : Pos} (s : Cone a z) (st : ∀ c, Stack (a.col c)) : ∀ c, Stack (z.col c) := by
    induction s with
    | base => exact st
    | step _ hk _ ih => exact ih (stack_stretch hk st)
  exact Complete.pairleaf_cert_wwin (stacks path (Complete.board6ToPos_stacks _ _)) (leafCheck_sound ok path)

end PairLeaf180.AllEven

import SpecSanity
import TightClipping
import Lean.Elab.Deriving.ToExpr


namespace PairLeaf180.WindowCone

open SW
open Complete (posToBoard6)

/-- In physical (one-based) coordinates a guaranteed white cell is a white
stone, or an even row of air strictly above the first empty row. Using the
preceding cell makes comparison below a band upper endpoint local. -/
def whiteAt (s : Axis) (y : Nat) : Bool :=
  s.read y == .stone true ||
    (s.read y == .air && s.read (y-1) == .air && y % 2 == 0)

def FourIn (p : Pos) (x : Bool) : Prop :=
  hasFourProp fun c y => y < p.h ∧ whiteAt (p.col c) (y+1) = x

private theorem below {s : Axis} {h l u y} (b : Band h s l u) (hy : y < u) :
    whiteAt (cutAxis s l) y = whiteAt s y := by
  simp only [whiteAt, same_below_upper b hy, same_below_upper b (show y-1 < u by omega)]

private theorem above {s : Axis} {l y : Nat} (st : Stack s) (two : 2 ≤ l) (hy : l < y)
    (w : whiteAt s (y-2) = true) : whiteAt (cutAxis s l) y = true := by
  have cur : (cutAxis s l).read y = s.read (y-2) := by
    simp [cutAxis, down, Nat.not_le.mpr hy]
  simp only [whiteAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at w ⊢
  rcases w with stone | ⟨⟨air,prev⟩,even⟩
  · exact .inl (cur.trans stone)
  · refine .inr ⟨⟨cur.trans air,?_⟩,by omega⟩
    by_cases hprev : y-1 ≤ l
    · have top : s.top ≤ y-2 := Nat.le_of_not_gt fun h => not_air_below st h air
      simpa only [cutAxis, down, ite_eq_left hprev] using st.air (y-1) (by omega)
    · simpa only [cutAxis, down, ite_eq_right hprev, Nat.sub_sub] using
        (show s.read (y-(1+2)) = .air from by simpa [Nat.sub_sub] using prev)

private theorem linePattern (a : Encoding.Line) : Pattern a.col a.dy := by
  cases a with
  | v c => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
  | hz c => exact .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩
  | up c => exact .inr ⟨fun _ => rfl, .inr (.inl fun _ => rfl)⟩
  | dn c => exact .inr ⟨fun _ => rfl, .inr (.inr fun _ => rfl)⟩

private theorem step {p : Pos} {k : Rank} (ok : Allowed p k) (st : ∀ c, Stack (p.col c)) :
    (FourIn p true → FourIn (stretch p k) true) ∧
    (FourIn (stretch p k) false → FourIn p false) := by
  obtain ⟨u,b⟩ := ok
  simp only [FourIn, Encoding.four_iff, Encoding.FourAt]
  constructor
  · rintro ⟨z,a,slots⟩
    rcases window_sides b (linePattern a) (z+1) with low | ⟨_,high⟩
    · refine ⟨z,a,fun i => ?_⟩
      obtain ⟨cap,w⟩ := slots i
      exact ⟨by change _ < p.h + 2; omega,
        (below (b.band _) (by have := low i; omega)).trans w⟩
    · refine ⟨z+2,a,fun i => ?_⟩
      obtain ⟨cap,w⟩ := slots i
      refine ⟨by change _ < p.h + 2; omega,?_⟩
      apply above (st _) (b.band _).2.1 (by have := high i; omega)
      simpa only [show z+2+a.dy i+1-2 = z+a.dy i+1 by omega] using w
  · rintro ⟨z,a,slots⟩
    rcases window_sides b (linePattern a) (z+1) with low | ⟨⟨j,hj⟩,high⟩
    · refine ⟨z,a,fun i => ?_⟩
      have cap := (b.band (a.col i)).2.2.1
      have bound := low i
      exact ⟨by omega,(below (b.band _) (by omega)).symm.trans (slots i).2⟩
    · have z2 : 2 ≤ z := by
        have := width b (a.col j)
        have := (b.band (a.col j)).2.1
        have := Encoding.dy_le a j
        omega
      refine ⟨z-2,a,fun i => ?_⟩
      obtain ⟨cap,black⟩ := slots i
      change _ < p.h + 2 at cap
      refine ⟨by omega,Bool.eq_false_iff.mpr fun w => ?_⟩
      have w' := above (st (a.col i)) (b.band _).2.1
        (show k (a.col i) < z+a.dy i+1 by have := high i; omega)
        (by rwa [show z+a.dy i+1-2 = z-2+a.dy i+1 by omega])
      exact Bool.noConfusion (w'.symm.trans black)

private theorem air_iff {s : Axis} (st : Stack s) (y : Nat) :
    s.read y = .air ↔ s.top ≤ y :=
  ⟨fun e => Nat.le_of_not_gt (fun h => not_air_below st h e),st.air y⟩

private theorem colors {p : Pos} (st : ∀ c, Stack (p.col c))
    (even : p.h % 2 = 0) (cap : ∀ c, (posToBoard6 p).ht c ≤ p.h) (c : Col) (y : Nat) :
    (y < p.h ∧ whiteAt (p.col c) (y+1) = true ↔
      isWhiteStone (posToBoard6 p) c y ∨ isUpperVert p.h (posToBoard6 p) c y) ∧
    (candB p.h (posToBoard6 p) (fun _ => false) c y →
      y < p.h ∧ whiteAt (p.col c) (y+1) = false) := by
  have positive := (st c).positive
  have fits := cap c
  change (p.col c).top-1 ≤ p.h at fits
  simp only [isWhiteStone, isUpperVert, candB, isBlackStone, isLowerVert,
    isCrossCell, posToBoard6, decide_eq_true_eq, decide_eq_false_iff_not, and_true]
  by_cases occ : y+1 < (p.col c).top
  · obtain ⟨x,hx⟩ := (st c).material (y+1) (by omega) occ
    cases x <;> simp [whiteAt,hx] <;> omega
  · have air := (st c).air _ (Nat.le_of_not_gt occ)
    simp [whiteAt, air, air_iff (st c)] <;> omega

/-- Transport a white-four/no-black-four certificate over the entire cone.
The matching only has to be legal on the representative. Column heights keep
their parities through each insertion. -/
theorem sound {p r : Pos} {m : Col → Col} (path : Cone p r)
    (st : ∀ c, Stack (p.col c)) (even : p.h % 2 = 0)
    (cap : ∀ c, (posToBoard6 p).ht c ≤ p.h)
    (legal : Encoding.legalMap (posToBoard6 p) m)
    (white : FourIn p true) (black : ¬ FourIn p false) :
    ∃ M : CrossPairing (posToBoard6 r), PairLeafProp r.h (posToBoard6 r) M := by
  induction path with
  | base p =>
    refine ⟨⟨m,legal.1,legal.2.1,legal.2.2⟩,even,cap,fun o _ => ⟨?_,?_⟩⟩
    · apply hasFour_mono _ white
      intro c y hw
      rcases (colors st even cap c y).1.mp hw with stone | upper
      · exact .inl stone
      · exact .inr (.inl upper)
    · intro w cand
      exfalso
      apply black
      obtain ⟨a,z,rfl⟩ := Encoding.covers_window w
      simp only [Encoding.win_col, Encoding.win_row] at cand
      apply (Encoding.four_iff _).mpr
      refine ⟨z,a,fun i => (colors st even cap _ _).2 ?_⟩
      rcases cand i with stone | lower | ⟨cross,_⟩
      · exact .inl stone
      · exact .inr (.inl lower)
      · exact .inr (.inr ⟨cross,rfl⟩)
  | @step p _ k ok _ ih =>
    have par (c : Col) : (posToBoard6 (stretch p k)).ht c % 2 = (posToBoard6 p).ht c % 2 := by
      change (up (k c) (p.col c).top - 1) % 2 = ((p.col c).top - 1) % 2
      have := (st c).positive
      unfold up; split <;> omega
    have pass := step ok st
    apply ih (stack_stretch ok st) (by change (p.h+2)%2=0; omega) _ _
      (pass.1 white) (fun h => black (pass.2 h))
    · intro c
      have bound := cap c
      change (p.col c).top - 1 ≤ p.h at bound
      change up (k c) (p.col c).top - 1 ≤ p.h+2
      unfold up; split <;> omega
    · simpa only [Encoding.legalMap, par] using legal

end PairLeaf180.WindowCone


/-! Kernel checker for six-column S–W closure tables.

* `Rep` stores height and six (length, Black-mask) columns, bottom bit first.
* A black node stores one list of links per column. A white row stores its
  reply column and a list of wins or links. The direct move comes first in each
  list, followed by the irreducible variants. A link identifies the target row,
  reflection and successive cuts in that orientation.
* A singleton or pure-air leaf needs one matching. Each material chart covers
  every multiplicity from zero through h/2+16. Incomparable ranks can split
  the cover into smaller charts. Concrete boxed boards and matchings can be
  supplied so the kernel only has to replay them.
* `sw_table%` reads CCLOSURE_TABLE_V1 and embeds an enriched `TableFile`.
  `SWTable.tableSpec` proves the four representative obligations.
  `TableFile.sound` proves the winning result at the stated root. For large
  files, `sw_certify myWin from "path.table" blocks_of 8` creates a root
  theorem using a balanced index and one kernel decision per block.

File replies count from one. All certificate indices count from zero. -/
namespace PairLeaf180.AllEven

open SW
open Complete (posToBoard6 board6ToPos)

structure PackedCol where
  len : Nat
  black : Nat
  deriving DecidableEq, Repr

structure Rep where
  h : Nat
  cols : Col → PackedCol

def Rep.board (p : Rep) : Board6 :=
  ⟨fun c => (p.cols c).len, fun c y => (p.cols c).black.testBit y⟩

def Rep.pos (p : Rep) : Pos := board6ToPos p.h p.board

private def maskRows (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let low := maskRows f n
    if f n then low ||| 2^n else low

private theorem mask_bit (f : Nat → Bool) (n y : Nat) :
    (maskRows f n).testBit y = (decide (y < n) && f y) := by
  induction n with
  | zero => simp [maskRows]
  | succ n ih =>
    simp only [maskRows]
    by_cases eq : n=y
    · subst n
      cases e : f y <;> simp [e,Nat.testBit_or,ih]
    · have lt : y<n+1 ↔ y<n := by omega
      cases f n <;> simp [eq,Nat.testBit_or,ih,lt]

private def lineMask (m : Col → Nat) (a : Encoding.Line) : Nat :=
  let atSlot := fun i => m (a.col i) >>> a.dy i
  atSlot 0 &&& atSlot 1 &&& atSlot 2 &&& atSlot 3

private theorem line_bit (m : Col → Nat) (a : Encoding.Line) (y : Nat) :
    (lineMask m a).testBit y = true ↔
      ∀ i, (m (a.col i)).testBit (y + a.dy i) = true := by
  simp only [lineMask, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
    Nat.add_comm _ y]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    exact (Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
      Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3, fun i => i.elim0⟩⟩⟩⟩)
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

private theorem ne_zero_bits (n : Nat) : n ≠ 0 ↔ ∃ i, n.testBit i = true := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : n.testBit i with
    | false => simp
    | true => exact False.elim (h ⟨i,e⟩)
  · rintro ⟨i,hi⟩ rfl
    simp at hi

@[simp] private theorem vector_val {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn _

private def verticalFour (a : Nat) : Bool :=
  (a &&& (a >>> 1) &&& (a >>> 2) &&& (a >>> 3)) != 0

private def spanFour (a b c d : Nat) : Bool :=
  ((a &&& b &&& c &&& d) != 0) ||
  ((a &&& (b >>> 1) &&& (c >>> 2) &&& (d >>> 3)) != 0) ||
  (((a >>> 3) &&& (b >>> 2) &&& (c >>> 1) &&& d) != 0)

private def maskFour (m : Col → Nat) : Bool :=
  let a := m 0
  let b := m 1
  let c := m 2
  let d := m 3
  let e := m 4
  let f := m 5
  verticalFour a || verticalFour b || verticalFour c || verticalFour d || verticalFour e ||
    verticalFour f || spanFour a b c d || spanFour b c d e || spanFour c d e f

private theorem maskFour_lines (m : Col → Nat) :
    maskFour m = (Encoding.lines.xs.any fun a => lineMask m a != 0) := by
  let line (a : Encoding.Line) := lineMask m a != 0
  change _ = ([.v 0,.v 1,.v 2,.v 3,.v 4,.v 5,.hz 0,.hz 1,.hz 2,
    .up 0,.up 1,.up 2,.dn 0,.dn 1,.dn 2] : List Encoding.Line).any line
  change (line (.v 0) || line (.v 1) || line (.v 2) || line (.v 3) || line (.v 4) || line (.v 5) ||
    (line (.hz 0) || line (.up 0) || line (.dn 0)) || (line (.hz 1) || line (.up 1) || line (.dn 1)) ||
    (line (.hz 2) || line (.up 2) || line (.dn 2))) = _
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  ac_rfl

private theorem maskFour_spec (m : Col → Nat) :
    maskFour m = true ↔ hasFourProp (fun c y => (m c).testBit y = true) := by
  rw [Encoding.four_iff,maskFour_lines]
  simp only [List.any_eq_true, bne_iff_ne, ne_zero_bits]
  constructor
  · rintro ⟨a,_,y,hy⟩
    exact ⟨y,a,(line_bit ..).mp hy⟩
  · rintro ⟨y,a,hy⟩
    exact ⟨a,Encoding.lines.mem a,y,(line_bit ..).mpr hy⟩

private def fourCheck (p : Pos) (x : Bool) : Bool :=
  maskFour fun c => maskRows (fun y => (p.col c).read (y + 1) == .stone x) p.h

private theorem fourCheck_spec (p : Pos) (x : Bool) :
    fourCheck p x = true ↔ Four p x := by
  rw [fourCheck, maskFour_spec, Encoding.four_iff]
  simp only [mask_bit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨y,a,cells⟩
    have pat : Pattern a.col a.dy := by
      cases a with
      | v c => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
      | hz c => exact .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩
      | up c => exact .inr ⟨fun _ => rfl, .inr (.inl fun _ => rfl)⟩
      | dn c => exact .inr ⟨fun _ => rfl, .inr (.inr fun _ => rfl)⟩
    refine ⟨a.col,a.dy,y+1,pat,by omega,fun i => ?_⟩
    obtain ⟨cap,eq⟩ := cells i
    exact ⟨by omega, by simpa only [Nat.add_right_comm y 1] using eq⟩
  · rintro ⟨cs,dy,b,pat,pos,cells⟩
    have line : ∃ a : Encoding.Line, cs = a.col ∧ dy = a.dy := by
      rcases pat with ⟨hc,hd⟩ | ⟨hc,hd⟩
      · exact ⟨.v (cs 0), funext hc, funext hd⟩
      · have near := hc 3
        change (cs 3).val = (cs 0).val + 3 at near
        let c : Fin 3 := ⟨(cs 0).val, by have := (cs 3).isLt; omega⟩
        rcases hd with hd | hd | hd
        · exact ⟨.hz c, funext fun i => Fin.ext (hc i), funext hd⟩
        · exact ⟨.up c, funext fun i => Fin.ext (hc i), funext hd⟩
        · exact ⟨.dn c, funext fun i => Fin.ext (hc i), funext hd⟩
    obtain ⟨a,rfl,rfl⟩ := line
    refine ⟨b-1,a,fun i => ?_⟩
    obtain ⟨cap,eq⟩ := cells i
    exact ⟨by omega, by rwa [show b-1+a.dy i+1 = b+a.dy i by omega]⟩

private instance (p : Pos) (c : Col) : Decidable (Free p c) :=
  inferInstanceAs (Decidable ((p.col c).top ≤ p.h))

private def lowBits (n : Nat) := 2^n-1

def repFour (p : Rep) (x : Bool) : Bool :=
  maskFour fun c =>
    let occupied := lowBits (min p.h (p.cols c).len)
    let black := occupied &&& (p.cols c).black
    if x then occupied ^^^ black else black

private theorem repFour_eq (p : Rep) (x : Bool) : repFour p x = fourCheck p.pos x := by
  apply congrArg maskFour
  funext c
  apply Nat.eq_of_testBit_eq
  intro y
  change _ = (maskRows (fun i => (p.pos.col c).read (i+1) == .stone x) p.h).testBit y
  rw [mask_bit]
  change _ = (decide (y<p.h) && ((if y < (p.cols c).len then Cell.stone (!((p.cols c).black.testBit y))
    else Cell.air) == Cell.stone x))
  cases x <;> by_cases h : y<p.h <;> by_cases l : y<(p.cols c).len <;>
    cases e : (p.cols c).black.testBit y <;>
    simp [h,l,e,lowBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.lt_min]

theorem repFour_spec (p : Rep) (x : Bool) : repFour p x = true ↔ Four p.pos x := by
  rw [repFour_eq, fourCheck_spec]

def repCheck (p : Rep) : Bool :=
  decide (p.h % 2 = 0 ∧ ∀ c, (p.cols c).len ≤ p.h ∧ (p.cols c).black < 2^(p.cols c).len) &&
  !repFour p false && !repFour p true && decide (∃ c, Free p.pos c)

private theorem rep_ok {p : Rep} (ok : repCheck p = true) :
    (p.h % 2 = 0 ∧ ∀ c, (p.cols c).len ≤ p.h) ∧
    (p.pos.h % 2 = 0 ∧ (∀ c, Stack (p.pos.col c)) ∧ Live p.pos) := by
  simp only [repCheck, repFour_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨he,hc⟩,hb⟩,hw⟩,hf⟩ := ok
  exact ⟨⟨he,fun c => (hc c).1⟩,he,Complete.board6ToPos_stacks _ _,
    fun h => Bool.noConfusion (hb.symm.trans ((fourCheck_spec ..).mpr h)),
    fun h => Bool.noConfusion (hw.symm.trans ((fourCheck_spec ..).mpr h)),hf⟩

/- Enumerate only wide, adjacent mark bands per column before taking their
   product. The upper endpoint is unique. Thus no search over pairs of ranks
   in [0,h+2]^12 occurs. -/
private instance (h : Nat) (f : Nat → Cell) (y : Nat) : Decidable (Mark h f y) := by
  unfold Mark; infer_instance

private def bandCheck (h : Nat) (s : Axis) (l u : Nat) : Bool :=
  decide (2 ≤ l ∧ l+4 ≤ u ∧ u ≤ h+1 ∧
    ((l < s.top ∧ s.read l ≠ s.read (l-1)) ∨ (l = s.top+1 ∧ u = h+1)) ∧
    Mark h s.read l ∧ Mark h s.read u ∧ ∀ y : Fin u, l < y.val → ¬ Mark h s.read y.val)

private theorem bandCheck_spec {h s l u} :
    bandCheck h s l u = true ↔ Band h s l u ∧ l+4 ≤ u := by
  simp only [bandCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨two,wide,cap,kind,ml,mu,adj⟩
    exact ⟨⟨⟨ml,mu,by omega,fun y lo hi => adj ⟨y,hi⟩ lo⟩,two,cap,kind⟩,wide⟩
  · rintro ⟨⟨⟨ml,mu,_,adj⟩,two,cap,kind⟩,wide⟩
    exact ⟨two,wide,cap,kind,ml,mu,fun y lo => adj y.val lo y.isLt⟩

/-- The first mark at or above `y`, looking at most `fuel` rows up. -/
private def markFrom (h : Nat) (f : Nat → Cell) : Nat → Nat → Nat
  | 0, y => y
  | fuel+1, y => if Mark h f y then y else markFrom h f fuel (y+1)

/-- If `u` is a mark within reach and no mark lies in `[y, u)`, the scan stops at `u`. -/
private theorem markFrom_eq {h : Nat} {f : Nat → Cell} {u : Nat} (mu : Mark h f u) :
    ∀ fuel y, y ≤ u → u < y + fuel → (∀ z, y ≤ z → z < u → ¬ Mark h f z) →
      markFrom h f fuel y = u := by
  intro fuel
  induction fuel with
  | zero => intro y le lt _; omega
  | succ fuel ih =>
    intro y le lt gap
    unfold markFrom
    by_cases my : Mark h f y
    · rw [if_pos my]
      by_cases eq : y = u
      · exact eq
      · exact absurd my (gap y (Nat.le_refl y) (by omega))
    · rw [if_neg my]
      have ne : y ≠ u := fun e => my (e ▸ mu)
      exact ih (y+1) (by omega) (by omega) (fun z lo hi => gap z (by omega) hi)

/-- A band is determined by its lower mark: the upper mark is the next mark up.
    So each `l` needs one scan and one `bandCheck`, not one `bandCheck` per `u`. -/
private def columnBands (p : Pos) (c : Col) : List (Nat × Nat) :=
  let s := p.col c
  (List.range (p.h+1)).flatMap fun l =>
    if 2 ≤ l ∧ Mark p.h s.read l ∧
        ((l < s.top ∧ s.read l ≠ s.read (l-1)) ∨ l = s.top+1) then
      if bandCheck p.h s l (markFrom p.h s.read (p.h+1) (l+1)) then
        [(l, markFrom p.h s.read (p.h+1) (l+1))]
      else []
    else []

private theorem mem_columnBands {p c l u} :
    (l,u) ∈ columnBands p c ↔ Band p.h (p.col c) l u ∧ l+4 ≤ u := by
  constructor
  · intro hm
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hm
    split at ha
    · split at ha
      · rename_i pass
        rcases List.mem_singleton.mp ha with ⟨rfl, rfl⟩
        exact bandCheck_spec.mp pass
      · contradiction
    · contradiction
  · intro h
    have ⟨band,wide⟩ := h
    have cap := band.2.2.1
    have kind := band.2.2.2
    have next : markFrom p.h (p.col c).read (p.h+1) (l+1) = u :=
      markFrom_eq band.1.2.1 (p.h+1) (l+1) (by omega) (by omega)
        (fun z lo hi => band.1.2.2.2 z (by omega) hi)
    apply List.mem_flatMap.mpr
    refine ⟨l,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left ⟨band.2.1,band.1.1,kind.imp_right And.left⟩, next,
      if_pos (bandCheck_spec.mpr h)]
    exact List.mem_singleton.mpr rfl

private def products {α : Type} : {n : Nat} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | _+1, opts =>
    let tail := products (fun i => opts i.succ)
    (opts 0).flatMap fun a => tail.map (Fin.cases a)

private theorem mem_products {α : Type} {n} (opts : Fin n → List α) (f : Fin n → α) :
    f ∈ products opts ↔ ∀ i, f i ∈ opts i := by
  induction n with
  | zero =>
    simp only [products,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun _ i => i.elim0,fun _ => funext (fun i => i.elim0)⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
      exact Fin.cases ha (fun i => (ih _ _).mp hg i)
    · intro h
      exact List.mem_flatMap.mpr ⟨f 0,h 0,List.mem_map.mpr ⟨fun i => f i.succ,
        (ih _ _).mpr (fun i => h i.succ),funext (Fin.cases rfl (fun _ => rfl))⟩⟩

private def possibleColumn (p : Pos) (c : Col) : Bool :=
  let s := p.col c
  (List.range (p.h-4)).any fun i =>
    let l := i+2
    decide (((l < s.top ∧ s.read l ≠ s.read (l-1)) ∨ l=s.top+1) ∧
      Mark p.h s.read l ∧ ¬ Mark p.h s.read (l+1) ∧
      ¬ Mark p.h s.read (l+2) ∧ ¬ Mark p.h s.read (l+3))

private theorem possible_of_allowed {p k} (h : Allowed p k) (c : Col) : possibleColumn p c = true := by
  obtain ⟨u,b⟩ := h
  obtain ⟨⟨mark,_,_,clear⟩,two,cap,kind⟩ := b.band c
  have wide := width b c
  apply List.any_eq_true.mpr
  refine ⟨k c-2,List.mem_range.mpr (by omega),?_⟩
  simp only [show k c-2+2=k c by omega,decide_eq_true_eq]
  exact ⟨kind.imp_right And.left,mark,clear _ (by omega) (by omega),
    clear _ (by omega) (by omega),clear _ (by omega) (by omega)⟩

def allowedRanks (p : Pos) : List Rank :=
  if ∀ c, possibleColumn p c = true then
    ((products (columnBands p)).filter fun z =>
      decide (∀ i j : Col, dist i j ≤ 3 → (z i).1 + need i j ≤ (z j).2)).map fun z c => (z c).1
  else []

theorem mem_allowedRanks {p : Pos} {k : Rank} : k ∈ allowedRanks p ↔ Allowed p k := by
  constructor
  · intro hm
    unfold allowedRanks at hm
    split at hm <;> try contradiction
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    obtain ⟨mem,sep⟩ := List.mem_filter.mp hz
    exact ⟨fun c => (z c).2,fun c => (mem_columnBands.mp ((mem_products ..).mp mem c)).1,
      of_decide_eq_true sep⟩
  · rintro ⟨u,b⟩
    rw [allowedRanks,ite_eq_left (possible_of_allowed (show Allowed p k from ⟨u,b⟩))]
    let z := fun c => (k c,u c)
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨(mem_products ..).mpr fun c =>
      mem_columnBands.mpr ⟨b.band c,width b c⟩,decide_eq_true b.sep⟩,rfl⟩

def allowedCheck (p : Pos) (k : Rank) : Bool :=
  (allowedRanks p).any fun a => decide (∀ c, a c = k c)

theorem allowedCheck_spec {p k} : allowedCheck p k = true ↔ Allowed p k := by
  rw [← mem_allowedRanks]
  simp only [allowedCheck,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨a,h,e⟩ => funext e ▸ h,fun h => ⟨_,h,fun _ => rfl⟩⟩

private def samePos (a b : Pos) : Bool :=
  decide (a.h = b.h ∧ ∀ c, (a.col c).top = (b.col c).top ∧
    ∀ y : Fin (a.col c).top, (a.col c).read y = (b.col c).read y)

private theorem samePos_spec {a b : Pos} (sa : ∀ c, Stack (a.col c)) (sb : ∀ c, Stack (b.col c)) :
    samePos a b = true ↔ a = b := by
  simp only [samePos,decide_eq_true_eq]
  constructor
  · rintro ⟨hh,h⟩
    refine Pos.ext hh (funext fun c => Axis.ext (h c).1 (funext fun y => ?_))
    by_cases lt : y < (a.col c).top
    · exact (h c).2 ⟨y,lt⟩
    · rw [(sa c).air y (by omega), (sb c).air y (by have := (h c).1; omega)]
  · rintro rfl
    exact ⟨rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩

private def successors (p : Pos) : List Pos := (allowedRanks p).map (stretch p)

private theorem mem_successors {p q} : q ∈ successors p ↔ OneStep p q := by
  simp only [successors,List.mem_map,mem_allowedRanks,OneStep]

private def variantsFrom (before : List Pos) (p : Pos) (c : Col) (x : Bool) : List Pos :=
  let a := play p c x
  match before with
  | [] => [a]
  | s::ss =>
    let after := successors a
    let played := ((s::ss).filter fun q => decide (Free q c)).map (fun q => play q c x)
    a :: played.filter (fun v => !(after.any (samePos · v)))

/-- The direct move comes first. A stretched move appears exactly when it is
    legal and no one-step stretch after the direct move produces that board. -/
def variantsList (p : Pos) (c : Col) (x : Bool) : List Pos := variantsFrom (successors p) p c x

private theorem variantsList_eq (p : Pos) (c : Col) (x : Bool) :
    variantsList p c x = play p c x ::
      ((((successors p).filter fun s => decide (Free s c)).map (fun s => play s c x)).filter
        fun v => !((successors (play p c x)).any (samePos · v))) := by
  unfold variantsList
  cases successors p <;> rfl



private theorem successor_stack {p q} (sp : ∀ c, Stack (p.col c)) (hq : q ∈ successors p) :
    ∀ c, Stack (q.col c) := by
  obtain ⟨k,h,rfl⟩ := mem_successors.mp hq
  exact stack_stretch h sp

theorem mem_variantsList {p c x v} (sp : ∀ j, Stack (p.col j)) :
    v ∈ variantsList p c x ↔ Variant p c x v := by
  have test {s : Pos} (hs : s ∈ successors p) :
      (successors (play p c x)).any (samePos · (play s c x)) = true ↔
        OneStep (play p c x) (play s c x) := by
    rw [List.any_eq_true, ← mem_successors]
    constructor
    · rintro ⟨q,hq,eq⟩
      exact (samePos_spec (successor_stack (play_preserves_stack sp c x) hq)
        (play_preserves_stack (successor_stack sp hs) c x)).mp eq ▸ hq
    · intro h
      exact ⟨_,h,(samePos_spec (successor_stack (play_preserves_stack sp c x) h)
        (play_preserves_stack (successor_stack sp hs) c x)).mpr rfl⟩
  simp only [variantsList_eq,List.mem_cons,List.mem_filter,List.mem_map,decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro (eq | ⟨⟨s,⟨hs,hf⟩,rfl⟩,bad⟩)
    · exact .inl eq
    obtain ⟨k,hk,rfl⟩ := mem_successors.mp hs
    exact .inr ⟨k,hk,hf,rfl,fun h => Bool.noConfusion (bad.symm.trans ((test hs).mpr h))⟩
  · rintro (eq | ⟨k,hk,hf,rfl,no⟩)
    · exact .inl eq
    have hs := mem_successors.mpr (show OneStep p (stretch p k) from ⟨k,hk,rfl⟩)
    exact .inr ⟨⟨_,⟨hs,hf⟩,rfl⟩,Bool.eq_false_iff.mpr (fun h => no ((test hs).mp h))⟩

/- Finite physical PairLeaf check. A supplied partner map is tested before any
   orientation or window is inspected. Four tests use arbitrary-width Nat masks. -/
abbrev Partners := Col → Col

private instance (b : Board6) (m : Partners) : Decidable (Encoding.legalMap b m) := by
  unfold Encoding.legalMap; infer_instance

private instance (b : Board6) (m : CrossPairing b) (o) : Decidable (ValidOrient b m o) := by
  unfold ValidOrient; infer_instance

private instance (b w i) : Decidable (ValidGravityLast b w i) := by
  unfold ValidGravityLast; infer_instance

private def unionBits {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun a m => f a ||| m) 0

private theorem union_bit {α : Type} (xs : List α) (f : α → Nat) (y) :
    (unionBits xs f).testBit y = true ↔ ∃ a ∈ xs, (f a).testBit y = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons a as ih => simp [unionBits,Nat.testBit_or,← ih]

private structure Masks where
  black : Nat
  white : Nat
  lower : Nat
  upper : Nat
  cross : Nat

private instance (h b c y) : Decidable (isUpperVert h b c y) := by unfold isUpperVert; infer_instance
private instance (h b c y) : Decidable (isLowerVert h b c y) := by unfold isLowerVert; infer_instance

private def masks (h : Nat) (b : Board6) : Vector Masks 6 := Vector.ofFn fun c =>
  let black := maskRows (b.stoneB c) (b.ht c)
  ⟨black,lowBits (b.ht c) ^^^ black,
   maskRows (fun y => decide (isLowerVert h b c y)) h,
   maskRows (fun y => decide (isUpperVert h b c y)) h,
   if b.ht c%2=1 then 2^(b.ht c) else 0⟩


private theorem mask_specs (h : Nat) (b : Board6) (c : Col) (y) :
    ( (((masks h b).get c).black.testBit y = true ↔ isBlackStone b c y) ∧
      (((masks h b).get c).white.testBit y = true ↔ isWhiteStone b c y) ∧
      (((masks h b).get c).lower.testBit y = true ↔ isLowerVert h b c y) ∧
      (((masks h b).get c).upper.testBit y = true ↔ isUpperVert h b c y) ∧
      (((masks h b).get c).cross.testBit y = true ↔ isCrossCell b c y) ) := by
  simp only [masks,vector_val,mask_bit,lowBits,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨Iff.rfl,?_,?_,?_,?_⟩
  · by_cases lt : y<b.ht c <;> cases e : b.stoneB c y <;> simp [isWhiteStone,lt,e]
  · exact ⟨And.right,fun hy => ⟨hy.2.1,hy⟩⟩
  · exact ⟨And.right,fun hy => ⟨hy.2.1,hy⟩⟩
  · by_cases odd : b.ht c%2=1 <;> simp [odd,Nat.testBit_two_pow,isCrossCell,eq_comm]

/-- Bits at even positions below `2*m`. -/
private def altBits : Nat → Nat
  | 0 => 0
  | m+1 => 4 * altBits m + 1

private theorem altBits_bit (m y : Nat) : (altBits m).testBit y = decide (y < 2*m ∧ y % 2 = 0) := by
  induction m generalizing y with
  | zero => simp [altBits]
  | succ m ih =>
    rcases y with _ | _ | y
    · simp only [altBits, Nat.testBit_zero]
      apply decide_eq_decide.mpr
      constructor <;> intro hh <;> (try simp only [and_true] at hh ⊢) <;> omega
    · simp only [altBits, Nat.testBit_succ, Nat.testBit_zero]
      apply decide_eq_decide.mpr
      constructor <;> intro hh <;> omega
    · simp only [altBits, Nat.testBit_succ]
      have e : (4 * altBits m + 1) / 2 / 2 = altBits m := by omega
      rw [e, ih]
      apply decide_eq_decide.mpr
      constructor <;> intro hh <;> omega

/-- The half-open band `[lo, hi)` as a mask. -/
private def bandBits (lo hi : Nat) : Nat := if lo ≤ hi then lowBits hi ^^^ lowBits lo else 0

private theorem bandBits_bit (lo hi y : Nat) : (bandBits lo hi).testBit y = decide (lo ≤ y ∧ y < hi) := by
  unfold bandBits
  by_cases ord : lo ≤ hi
  · simp only [ord, ↓reduceIte, Nat.testBit_xor, lowBits, Nat.testBit_two_pow_sub_one]
    by_cases a : y < lo <;> by_cases b : y < hi <;> simp [a, b] <;> omega
  · simp only [ord, ↓reduceIte, Nat.zero_testBit]
    symm
    apply decide_eq_false
    omega

/-- A six-way projection used to quote functions on columns as concrete data. -/
def six {α : Type} (a b c d e f : α) (j : Col) : α :=
  match j.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

/-! ## Packed internal rows (v12)

Black and white rows replay their variant lists on packed columns: a length and a
Black mask per column, as in `Rep`. Marks, lower marks of wide bands and the
separation test are whole-mask operations, and comparisons use `Nat.beq` and
`Nat.ble`, which the kernel evaluates on literals in one step. Each packed list is
proved equal, element by element and in order, to the list the `Pos` functions
build, so table edges and the soundness proofs carry over unchanged. -/

/-- `f 0 && … && f 5`, without a decision procedure over `Fin 6`. -/
private def allCols (f : Col → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

/-- `f 0 || … || f 5`. -/
private def anyCols (f : Col → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4 || f 5

private theorem allCols_iff {f : Col → Bool} : allCols f = true ↔ ∀ c, f c = true := by
  constructor
  · intro h c
    simp only [allCols, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
    match c with
    | ⟨0,_⟩ => exact h0
    | ⟨1,_⟩ => exact h1
    | ⟨2,_⟩ => exact h2
    | ⟨3,_⟩ => exact h3
    | ⟨4,_⟩ => exact h4
    | ⟨5,_⟩ => exact h5
  · intro h
    simp only [allCols, h, Bool.and_self]

private theorem anyCols_iff {f : Col → Bool} : anyCols f = true ↔ ∃ c, f c = true := by
  constructor
  · intro h
    simp only [anyCols, Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨c,h⟩
    simp only [anyCols, Bool.or_eq_true]
    match c with
    | ⟨0,_⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    | ⟨1,_⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    | ⟨2,_⟩ => exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    | ⟨3,_⟩ => exact Or.inl (Or.inl (Or.inr h))
    | ⟨4,_⟩ => exact Or.inl (Or.inr h)
    | ⟨5,_⟩ => exact Or.inr h

/-- A bit test the kernel evaluates with two literal operations. -/
private def bit (m y : Nat) : Bool := Nat.beq ((m >>> y) &&& 1) 1

private theorem bit_eq (m y : Nat) : bit m y = m.testBit y := by
  unfold bit
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> y) with e | e <;> rw [e] <;> rfl

/-- The axis `Rep.pos` builds from a packed column. -/
private def packedAxis (s : PackedCol) : Axis := (Rep.pos ⟨0, fun _ => s⟩).col 0

private theorem pos_col (p : Rep) (c : Col) : p.pos.col c = packedAxis (p.cols c) := rfl
private theorem pos_h (p : Rep) : p.pos.h = p.h := rfl
@[simp] private theorem packedAxis_top (s : PackedCol) : (packedAxis s).top = s.len + 1 := rfl
@[simp] private theorem packedAxis_zero (s : PackedCol) : (packedAxis s).read 0 = .floor := rfl
private theorem packedAxis_succ (s : PackedCol) (y : Nat) :
    (packedAxis s).read (y+1) = if y < s.len then .stone (!s.black.testBit y) else .air := rfl

/-- Marks of a packed column as one mask: bit `y` is one-based row `y`. -/
private def markMask (h : Nat) (s : PackedCol) : Nat :=
  let occ := lowBits s.len <<< 1
  let blk := (s.black &&& lowBits s.len) <<< 1
  (((occ ^^^ (occ <<< 2)) ||| (blk ^^^ (blk <<< 2)) ||| (2^1 ||| 2^2)) &&& lowBits (h+1)) |||
    (2^(h+1) ||| 2^(h+2))

private theorem markMask_bit (h : Nat) (s : PackedCol) (y : Nat) :
    (markMask h s).testBit y = true ↔ Mark h (packedAxis s).read y := by
  simp only [markMask, Mark, lowBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  rcases y with _ | _ | _ | y
  · simp
  · simp only [show (0+1:Nat) = 1 from rfl, packedAxis_succ]
    constructor
    · intro _
      by_cases h0 : h = 0
      · exact .inl (by omega)
      · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
        split <;> simp
    · intro _
      by_cases h0 : h = 0
      · simp [h0]
      · left; refine ⟨by simp, by omega⟩
  · have ne : (packedAxis s).read (1+1) ≠ (packedAxis s).read 0 := by
      rw [packedAxis_zero, packedAxis_succ]; split <;> simp
    simp only [show (0+1+1:Nat) = 1+1 from rfl, show (1+1:Nat) - 2 = 0 from rfl]
    constructor
    · intro _
      by_cases h0 : h ≤ 1
      · omega
      · exact .inr (.inr ⟨by omega, by omega, ne⟩)
    · intro _
      by_cases h0 : h ≤ 1
      · omega
      · left; exact ⟨.inr (.inr trivial), by omega⟩
  · have e1 : y+1+1+1-1 = y+1+1 := by omega
    have e3 : y+1+1+1-2 = y+1 := by omega
    simp only [e1, e3, show y+1+1+1 ≥ 1 by omega, show y+1+1+1 ≥ 2 by omega,
      show y+1 ≥ 1 by omega, decide_true, Bool.true_and, show y+1+1 = y+2 from rfl, packedAxis_succ]
    by_cases a : y+2 < s.len <;> by_cases b : y < s.len <;>
      cases e5 : s.black.testBit (y+2) <;> cases e4 : s.black.testBit y <;>
      simp [a, b, e4] <;> omega

/-- The first mark at or above `y`, when one lies within `fuel` rows. -/
private theorem markFrom_spec {h : Nat} {f : Nat → Cell} : ∀ fuel y,
    (∃ z, y ≤ z ∧ z < y + fuel ∧ Mark h f z) →
      y ≤ markFrom h f fuel y ∧ Mark h f (markFrom h f fuel y) ∧
        ∀ z, y ≤ z → z < markFrom h f fuel y → ¬ Mark h f z := by
  intro fuel
  induction fuel with
  | zero => rintro y ⟨z, lo, hi, _⟩; omega
  | succ fuel ih =>
    rintro y ⟨z, lo, hi, mz⟩
    unfold markFrom
    by_cases my : Mark h f y
    · rw [ite_eq_left my]
      exact ⟨Nat.le_refl y, my, fun z lo hi => absurd hi (by omega)⟩
    · rw [ite_eq_right my]
      have ne : z ≠ y := fun e => my (e ▸ mz)
      obtain ⟨le, mk, gap⟩ := ih (y+1) ⟨z, by omega, by omega, mz⟩
      refine ⟨by omega, mk, fun w lo hi => ?_⟩
      by_cases e : w = y
      · exact e ▸ my
      · exact gap w (by omega) hi

/-- Every row at most `h` has a next mark, and it is at most `h+1`. -/
private theorem next_mark {h : Nat} {f : Nat → Cell} {l : Nat} (hl : l ≤ h) :
    ∃ u, l < u ∧ u ≤ h + 1 ∧ Mark h f u ∧ ∀ y, l < y → y < u → ¬ Mark h f y := by
  obtain ⟨le, mk, gap⟩ := markFrom_spec (h := h) (f := f) (h+1) (l+1)
    ⟨h+1, by omega, by omega, .inl rfl⟩
  refine ⟨_, by omega, ?_, mk, fun y lo hi => gap y (by omega) hi⟩
  apply Nat.le_of_not_lt
  intro big
  exact gap (h+1) (by omega) big (.inl rfl)

/-- `(m >>> a) &&& lowBits n` vanishes iff rows `a, …, a+n-1` carry no bit. -/
private theorem shift_low_zero (m a n : Nat) :
    ((m >>> a) &&& lowBits n) = 0 ↔ ∀ i, i < n → m.testBit (a + i) = false := by
  constructor
  · intro z i hi
    have := congrArg (fun x => x.testBit i) z
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, lowBits, Nat.testBit_two_pow_sub_one,
      Nat.zero_testBit] at this
    simpa [hi] using this
  · intro hz
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, lowBits, Nat.testBit_two_pow_sub_one,
      Nat.zero_testBit]
    by_cases hi : i < n
    · simp [hz i hi]
    · simp [hi]

/-- Between two stones a colour change is a change of the Black bit. -/
private theorem change_iff {s : PackedCol} {l : Nat} (two : 2 ≤ l) (le : l ≤ s.len) :
    (packedAxis s).read l ≠ (packedAxis s).read (l-1) ↔
      s.black.testBit (l-1) ≠ s.black.testBit (l-2) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l-2, by omega⟩
  rw [show j+2-1 = j+1 by omega, show j+2-2 = j by omega, show j+2 = (j+1)+1 by omega,
    packedAxis_succ, packedAxis_succ, ite_eq_left (by omega), ite_eq_left (by omega)]
  constructor
  · intro ne e; exact ne (by rw [e])
  · intro ne e
    apply ne
    have := congrArg (fun c => match c with | Cell.stone x => x | _ => false) e
    simpa using this

/-- Colour changes between stones: bit `l` for `2 ≤ l ≤ len`, `l ≤ h`. -/
private def changeMask (h : Nat) (s : PackedCol) : Nat :=
  let bl := s.black &&& lowBits s.len
  ((bl ^^^ (bl <<< 1)) <<< 1) &&& bandBits 2 (s.len + 1) &&& lowBits (h + 1)

private theorem changeMask_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (changeMask h s).testBit l = true ↔
      2 ≤ l ∧ l ≤ s.len ∧ l ≤ h ∧ s.black.testBit (l-1) ≠ s.black.testBit (l-2) := by
  simp only [changeMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, bandBits_bit,
    lowBits, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  by_cases rng : 2 ≤ l ∧ l ≤ s.len ∧ l ≤ h
  · obtain ⟨two, le, lh⟩ := rng
    simp only [show l ≥ 1 by omega, show l - 1 < s.len by omega, show l - 1 ≥ 1 by omega,
      show l - 1 - 1 = l - 2 by omega, show l - 2 < s.len by omega, decide_true, Bool.and_true,
      Bool.true_and, show 2 ≤ l ∧ l < s.len + 1 by omega, show l < h + 1 by omega, and_true,
      true_and, le, lh]
    cases s.black.testBit (l-1) <;> cases s.black.testBit (l-2) <;> simp
  · constructor
    · rintro ⟨⟨_, ⟨a, b⟩⟩, c⟩; omega
    · rintro ⟨a, b, c, _⟩; omega

/-- Lower marks of stone bands: a colour change and a mark at `l`, no mark at `l+1, l+2, l+3`. -/
private def stoneLows (h : Nat) (s : PackedCol) : Nat :=
  let m := markMask h s
  let cand := m &&& changeMask h s
  cand ^^^ (cand &&& ((m >>> 1) ||| (m >>> 2) ||| (m >>> 3)))

private theorem stoneLows_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (stoneLows h s).testBit l = true ↔
      (2 ≤ l ∧ l ≤ s.len ∧ l ≤ h ∧ s.black.testBit (l-1) ≠ s.black.testBit (l-2)) ∧
      Mark h (packedAxis s).read l ∧ ¬ Mark h (packedAxis s).read (l+1) ∧
      ¬ Mark h (packedAxis s).read (l+2) ∧ ¬ Mark h (packedAxis s).read (l+3) := by
  have xorAnd (a b : Bool) : (a ^^ (a && b)) = (a && !b) := by cases a <;> cases b <;> rfl
  simp only [stoneLows, Nat.testBit_xor, Nat.testBit_and, xorAnd, Nat.testBit_or,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    markMask_bit, changeMask_bit, Nat.add_comm 1 l, Nat.add_comm 2 l, Nat.add_comm 3 l]
  have nb (y : Nat) : (markMask h s).testBit y = false ↔ ¬ Mark h (packedAxis s).read y := by
    rw [← markMask_bit]; simp
  simp only [nb]
  constructor
  · rintro ⟨⟨mk, chg⟩, ⟨n1, n2⟩, n3⟩
    exact ⟨chg, mk, n1, n2, n3⟩
  · rintro ⟨chg, mk, n1, n2, n3⟩
    exact ⟨⟨mk, chg⟩, ⟨n1, n2⟩, n3⟩

/-- The air band above the stones, when it is wide: its upper mark is the ceiling. -/
private def airLow (h : Nat) (s : PackedCol) : Nat :=
  let m := markMask h s
  bif Nat.ble (s.len + 6) (h + 1) && bit m (s.len + 2) &&
      Nat.beq ((m >>> (s.len + 3)) &&& lowBits (h - s.len - 2)) 0
    then 2^(s.len+2) else 0

private theorem airLow_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (airLow h s).testBit l = true ↔
      l = s.len + 2 ∧ s.len + 6 ≤ h + 1 ∧ Mark h (packedAxis s).read (s.len + 2) ∧
      ∀ i, i < h - s.len - 2 → ¬ Mark h (packedAxis s).read (s.len + 3 + i) := by
  have air (c : Bool) (n : Nat) : (bif c then 2^n else 0).testBit l = (c && decide (n = l)) := by
    cases c <;> simp [Nat.testBit_two_pow]
  simp only [airLow, air, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, bit_eq, markMask_bit,
    shift_low_zero, decide_eq_true_eq, ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact ⟨d.symm, a, b, c⟩
  · rintro ⟨d, a, b, c⟩
    exact ⟨⟨⟨a, b⟩, c⟩, d.symm⟩

/-- Lower marks of wide bands, as one mask. -/
private def lowerMask (h : Nat) (s : PackedCol) : Nat := stoneLows h s ||| airLow h s

private theorem lowerMask_bit (h : Nat) (s : PackedCol) (l : Nat) :
    (lowerMask h s).testBit l = true ↔ ∃ u, Band h (packedAxis s) l u ∧ l + 4 ≤ u := by
  rw [lowerMask, Nat.testBit_or, Bool.or_eq_true, stoneLows_bit, airLow_bit]
  constructor
  · rintro (⟨⟨two, le, lh, chg⟩, mk, n1, n2, n3⟩ | ⟨rfl, wide, mk, gap⟩)
    · obtain ⟨u, lt, cap, mu, between⟩ := next_mark (f := (packedAxis s).read) lh
      have wide : l + 4 ≤ u := by
        apply Nat.le_of_not_lt
        intro small
        have near : u = l+1 ∨ u = l+2 ∨ u = l+3 := by omega
        rcases near with rfl | rfl | rfl
        · exact n1 mu
        · exact n2 mu
        · exact n3 mu
      exact ⟨u, ⟨⟨mk, mu, lt, between⟩, two, cap,
        .inl ⟨by simp only [packedAxis_top]; omega, (change_iff two le).mpr chg⟩⟩, wide⟩
    · refine ⟨h+1, ⟨⟨mk, .inl rfl, by omega, fun y lo hi => ?_⟩, by omega, Nat.le_refl _,
        .inr ⟨by simp only [packedAxis_top], rfl⟩⟩, by omega⟩
      have := gap (y - (s.len+3)) (by omega)
      rwa [show s.len + 3 + (y - (s.len + 3)) = y by omega] at this
  · rintro ⟨u, ⟨⟨ml, mu, lt, between⟩, two, cap, kind⟩, wide⟩
    rcases kind with ⟨top, chg⟩ | ⟨top, ceil⟩
    · simp only [packedAxis_top] at top
      left
      exact ⟨⟨two, by omega, by omega, (change_iff two (by omega)).mp chg⟩, ml,
        between _ (by omega) (by omega), between _ (by omega) (by omega),
        between _ (by omega) (by omega)⟩
    · simp only [packedAxis_top] at top
      subst ceil
      right
      refine ⟨by omega, by omega, by rwa [show s.len + 2 = l by omega], fun i hi => ?_⟩
      exact between _ (by omega) (by omega)

/-- Set bits of `w` in increasing order, followed by `acc`; one step per set bit. -/
private def bitsDown : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, w, acc =>
    bif Nat.beq w 0 then acc else
      let t := Nat.log2 w
      bitsDown fuel (w ^^^ 2^t) (t :: acc)

/-- Above a power bound a filtered range gains nothing. -/
private theorem filter_range_bound {w n : Nat} (hw : w < 2^n) :
    ∀ N, n ≤ N → (List.range N).filter (w.testBit ·) = (List.range n).filter (w.testBit ·) := by
  intro N le
  induction N with
  | zero => rw [show n = 0 by omega]
  | succ N ih =>
    by_cases e : n = N+1
    · rw [e]
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      have : w.testBit N = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

private theorem bitsDown_eq : ∀ fuel w acc, w < 2^fuel →
    bitsDown fuel w acc = (List.range fuel).filter (w.testBit ·) ++ acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro w acc hw
    simp [bitsDown]
  | succ fuel ih =>
    intro w acc hw
    unfold bitsDown
    by_cases w0 : w = 0
    · subst w0
      simp
    · have hb : Nat.beq w 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact w0 (Nat.eq_of_beq_eq_true h)
      simp only [hb, Bool.cond_false]
      have tle : Nat.log2 w ≤ fuel := Nat.lt_succ_iff.mp ((Nat.log2_lt w0).mpr hw)
      have top : w < 2^(Nat.log2 w + 1) := Nat.lt_log2_self
      have low : 2^(Nat.log2 w) ≤ w := Nat.log2_self_le w0
      have bt : w.testBit (Nat.log2 w) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by rw [Nat.pow_succ] at top; omega)]
        rfl
      have below (i : Nat) (hi : i < Nat.log2 w) :
          (w ^^^ 2^(Nat.log2 w)).testBit i = w.testBit i := by
        simp [Nat.testBit_xor, show Nat.log2 w ≠ i by omega]
      have small : w ^^^ 2^(Nat.log2 w) < 2^(Nat.log2 w) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases e : i = Nat.log2 w
        · subst e; simp [bt]
        · have : w.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [this, show Nat.log2 w ≠ i by omega]
      rw [ih _ _ (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) tle)),
        filter_range_bound small fuel tle, filter_range_bound top (fuel+1) (by omega),
        List.range_succ, List.filter_append,
        List.filter_congr (fun i hi => below i (List.mem_range.mp hi))]
      simp [bt]

private theorem lowerMask_lt (h : Nat) (s : PackedCol) : lowerMask h s < 2^(h+1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Bool.eq_false_iff]
  intro hb
  obtain ⟨u, ⟨⟨_, _, lt, _⟩, _, cap, _⟩, _⟩ := (lowerMask_bit h s i).mp hb
  omega

/-- Lower marks of the wide bands of a packed column, in increasing order. -/
private def colLows (h : Nat) (s : PackedCol) : List Nat := bitsDown (h+1) (lowerMask h s) []

private theorem colLows_eq (h : Nat) (s : PackedCol) :
    colLows h s = (List.range (h+1)).filter ((lowerMask h s).testBit ·) := by
  rw [colLows, bitsDown_eq _ _ _ (lowerMask_lt h s), List.append_nil]

private theorem flatMap_single {α β : Type} (L : List α) (P : α → Bool) (g : α → β) :
    L.flatMap (fun a => if P a then [g a] else []) = (L.filter P).map g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases P a <;> simp

/-- The upper mark of a band is the next mark above its lower mark. -/
private theorem band_upper {h : Nat} {s : Axis} {l u : Nat} (b : Band h s l u) :
    markFrom h s.read (h+1) (l+1) = u :=
  markFrom_eq b.1.2.1 (h+1) (l+1) (by have := b.1.2.2.1; omega)
    (by have := b.2.2.1; omega) (fun z lo hi => b.1.2.2.2 z (by omega) hi)

/-- The reference band list is the packed lower marks, each with its next mark. -/
private theorem columnBands_packed (p : Rep) (c : Col) :
    columnBands p.pos c = (colLows p.h (p.cols c)).map
      (fun l => (l, markFrom p.h (packedAxis (p.cols c)).read (p.h+1) (l+1))) := by
  rw [colLows_eq, ← flatMap_single]
  unfold columnBands
  dsimp only
  rw [pos_h, pos_col]
  congr 1
  funext l
  have key : (2 ≤ l ∧ Mark p.h (packedAxis (p.cols c)).read l ∧
        ((l < (packedAxis (p.cols c)).top ∧ (packedAxis (p.cols c)).read l ≠
          (packedAxis (p.cols c)).read (l-1)) ∨ l = (packedAxis (p.cols c)).top + 1)) ∧
      bandCheck p.h (packedAxis (p.cols c)) l
        (markFrom p.h (packedAxis (p.cols c)).read (p.h+1) (l+1)) = true ↔
      (lowerMask p.h (p.cols c)).testBit l = true := by
    rw [lowerMask_bit]
    constructor
    · rintro ⟨_, pass⟩
      exact ⟨_, bandCheck_spec.mp pass⟩
    · rintro ⟨u, b, wide⟩
      rw [band_upper b]
      exact ⟨⟨b.2.1, b.1.1, b.2.2.2.imp_right And.left⟩, bandCheck_spec.mpr ⟨b, wide⟩⟩
  change (if _ then (if _ then _ else _) else _) = _
  by_cases A : 2 ≤ l ∧ Mark p.h (packedAxis (p.cols c)).read l ∧
      ((l < (packedAxis (p.cols c)).top ∧ (packedAxis (p.cols c)).read l ≠
        (packedAxis (p.cols c)).read (l-1)) ∨ l = (packedAxis (p.cols c)).top + 1)
  · rw [ite_eq_left A]
    by_cases B : bandCheck p.h (packedAxis (p.cols c)) l
        (markFrom p.h (packedAxis (p.cols c)).read (p.h+1) (l+1)) = true
    · rw [ite_eq_left B, ite_eq_left (key.mp ⟨A, B⟩)]
    · rw [ite_eq_right B, ite_eq_right (fun hb => B (key.mpr hb).2)]
  · rw [ite_eq_right A, ite_eq_right (fun hb => A (key.mpr hb).1)]

private theorem products_map {α β : Type} : ∀ {n : Nat} (opts : Fin n → List α) (g : Fin n → α → β),
    products (fun i => (opts i).map (g i)) = (products opts).map (fun f i => g i (f i))
  | 0, _, _ => by
    simp only [products, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    funext i; exact i.elim0
  | n+1, opts, g => by
    simp only [products]
    rw [products_map (fun i => opts i.succ) (fun i => g i.succ), List.flatMap_map, List.map_flatMap]
    congr 1
    funext a
    rw [List.map_map, List.map_map]
    congr 1
    funext f i
    cases i using Fin.cases <;> simp

private theorem products_nil {α : Type} {n : Nat} {opts : Fin n → List α} {i : Fin n} (e : opts i = []) :
    products opts = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun f hf => by
    have := (mem_products opts f).mp hf i
    simp [e] at this

private theorem possible_of_band {p : Pos} {c : Col} {l u : Nat} (hm : (l,u) ∈ columnBands p c) :
    possibleColumn p c = true := by
  obtain ⟨⟨⟨mark,_,_,clear⟩,two,cap,kind⟩,wide⟩ := mem_columnBands.mp hm
  apply List.any_eq_true.mpr
  refine ⟨l-2,List.mem_range.mpr (by omega),?_⟩
  simp only [show l-2+2=l by omega,decide_eq_true_eq]
  exact ⟨kind.imp_right And.left,mark,clear _ (by omega) (by omega),
    clear _ (by omega) (by omega),clear _ (by omega) (by omega)⟩

/-- Rows `[l+1, x)` of the column hold no mark exactly when `x` is at most the next mark. -/
private theorem clear_iff {h : Nat} {s : PackedCol} {l u : Nat} (adj : Adj h (packedAxis s).read l u) (x : Nat) :
    (markMask h s &&& bandBits (l+1) x) = 0 ↔ x ≤ u := by
  constructor
  · intro z
    apply Nat.le_of_not_lt
    intro lt
    have := congrArg (fun n => n.testBit u) z
    simp only [Nat.testBit_and, bandBits_bit, Nat.zero_testBit,
      (markMask_bit h s u).mpr adj.2.1, Bool.true_and, decide_eq_false_iff_not] at this
    exact this ⟨by have := adj.2.2.1; omega, lt⟩
  · intro le
    apply Nat.eq_of_testBit_eq
    intro y
    simp only [Nat.testBit_and, bandBits_bit, Nat.zero_testBit]
    by_cases r : l+1 ≤ y ∧ y < x
    · have : (markMask h s).testBit y = false := by
        rw [Bool.eq_false_iff]
        intro hm
        exact adj.2.2.2 y (by omega) (by omega) ((markMask_bit h s y).mp hm)
      simp [this]
    · simp [r]

/-- A maximum the kernel evaluates with one literal comparison. -/
private def mx (a b : Nat) : Nat := bif Nat.ble a b then b else a

private theorem mx_le {a b U : Nat} : mx a b ≤ U ↔ a ≤ U ∧ b ≤ U := by
  unfold mx
  by_cases hab : a ≤ b
  · rw [Nat.ble_eq_true_of_le hab, Bool.cond_true]; omega
  · have e : Nat.ble a b = false := by
      rw [Bool.eq_false_iff]; intro h; exact hab (Nat.le_of_ble_eq_true h)
    rw [e, Bool.cond_false]; omega

/-- The largest separation demand on column `j`: `max` of `k i + need i j` over `dist i j ≤ 3`. -/
private def hiOf (k : Rank) (j : Col) : Nat :=
  match j.val with
  | 0 => mx (k 0 + 4) (mx (k 1 + 2) (mx (k 2 + 3) (k 3 + 4)))
  | 1 => mx (k 0 + 2) (mx (k 1 + 4) (mx (k 2 + 2) (mx (k 3 + 3) (k 4 + 4))))
  | 2 => mx (k 0 + 3) (mx (k 1 + 2) (mx (k 2 + 4) (mx (k 3 + 2) (mx (k 4 + 3) (k 5 + 4)))))
  | 3 => mx (k 0 + 4) (mx (k 1 + 3) (mx (k 2 + 2) (mx (k 3 + 4) (mx (k 4 + 2) (k 5 + 3)))))
  | 4 => mx (k 1 + 4) (mx (k 2 + 3) (mx (k 3 + 2) (mx (k 4 + 4) (k 5 + 2))))
  | _ => mx (k 2 + 4) (mx (k 3 + 3) (mx (k 4 + 2) (k 5 + 4)))

private theorem forall_col {P : Col → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    match i with
    | ⟨0,_⟩ => exact h0
    | ⟨1,_⟩ => exact h1
    | ⟨2,_⟩ => exact h2
    | ⟨3,_⟩ => exact h3
    | ⟨4,_⟩ => exact h4
    | ⟨5,_⟩ => exact h5

private theorem hiOf_le {k : Rank} {j : Col} {U : Nat} :
    hiOf k j ≤ U ↔ ∀ i, dist i j ≤ 3 → k i + need i j ≤ U := by
  match j with
  | ⟨0,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i d
      match i with
      | ⟨0,_⟩ => exact h0
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact absurd d (by simp [dist])
      | ⟨5,_⟩ => exact absurd d (by simp [dist])
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist])⟩
  | ⟨1,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ i d
      match i with
      | ⟨0,_⟩ => exact h0
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact h4
      | ⟨5,_⟩ => exact absurd d (by simp [dist])
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist])⟩
  | ⟨2,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0,_⟩ => exact h0
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact h4
      | ⟨5,_⟩ => exact h5
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨3,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0,_⟩ => exact h0
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact h4
      | ⟨5,_⟩ => exact h5
    · intro H
      exact ⟨H ⟨0, by decide⟩ (by simp [dist]), H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨4,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0,_⟩ => exact absurd d (by simp [dist])
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact h4
      | ⟨5,_⟩ => exact h5
    · intro H
      exact ⟨H ⟨1, by decide⟩ (by simp [dist]), H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩
  | ⟨5,_⟩ =>
    simp only [hiOf, mx_le]
    constructor
    · rintro ⟨h2, h3, h4, h5⟩ i d
      match i with
      | ⟨0,_⟩ => exact absurd d (by simp [dist])
      | ⟨1,_⟩ => exact absurd d (by simp [dist])
      | ⟨2,_⟩ => exact h2
      | ⟨3,_⟩ => exact h3
      | ⟨4,_⟩ => exact h4
      | ⟨5,_⟩ => exact h5
    · intro H
      exact ⟨H ⟨2, by decide⟩ (by simp [dist]), H ⟨3, by decide⟩ (by simp [dist]), H ⟨4, by decide⟩ (by simp [dist]), H ⟨5, by decide⟩ (by simp [dist])⟩

/-- The six-fold product in `products` order, with `six` as the result functions. -/
private def prod6 {α : Type} (L : Col → List α) : List (Col → α) :=
  (L 0).flatMap fun a => (L 1).flatMap fun b => (L 2).flatMap fun c =>
    (L 3).flatMap fun d => (L 4).flatMap fun e => (L 5).map fun f => six a b c d e f

private theorem prod6_eq {α : Type} (L : Col → List α) : prod6 L = products L := by
  simp only [prod6, products, List.map_flatMap, List.map_map, List.map_cons, List.map_nil,
    ← List.map_eq_flatMap]
  congr 1; funext a
  congr 1; funext b
  congr 1; funext c
  congr 1; funext d
  congr 1; funext e
  congr 1; funext f
  funext i
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl

/-- The separation constraints of a rank: one mask test per column. -/
private def sepP (p : Rep) (k : Rank) : Bool :=
  allCols fun j => Nat.beq (markMask p.h (p.cols j) &&& bandBits (k j + 1) (hiOf k j)) 0

private theorem sepP_iff {p : Rep} {k u : Rank} (adj : ∀ c, Adj p.h (packedAxis (p.cols c)).read (k c) (u c)) :
    sepP p k = true ↔ ∀ i j, dist i j ≤ 3 → k i + need i j ≤ u j := by
  simp only [sepP, allCols_iff, Nat.beq_eq, clear_iff (adj _), hiOf_le]
  exact ⟨fun h i j d => h j i d, fun h j i d => h i j d⟩

/-- Allowed ranks of a packed position, in the order `allowedRanks` lists them. -/
private def allowedRanksP (p : Rep) : List Rank :=
  (prod6 fun c => colLows p.h (p.cols c)).filter (sepP p)

private theorem band_of_low {h : Nat} {s : PackedCol} {l : Nat} (hl : l ∈ colLows h s) :
    Band h (packedAxis s) l (markFrom h (packedAxis s).read (h+1) (l+1)) ∧
      l + 4 ≤ markFrom h (packedAxis s).read (h+1) (l+1) := by
  rw [colLows_eq] at hl
  obtain ⟨u, b, wide⟩ := (lowerMask_bit h s l).mp (List.mem_filter.mp hl).2
  rw [band_upper b]
  exact ⟨b, wide⟩

private theorem allowedRanksP_eq (p : Rep) : allowedRanksP p = allowedRanks p.pos := by
  let U : Col → Nat → Nat := fun c l => markFrom p.h (packedAxis (p.cols c)).read (p.h+1) (l+1)
  have bands : columnBands p.pos = fun c => (colLows p.h (p.cols c)).map (fun l => (l, U c l)) :=
    funext (columnBands_packed p)
  unfold allowedRanks allowedRanksP
  rw [prod6_eq]
  split
  · rw [bands, products_map, List.filter_map, List.map_map]
    rw [show ((fun (z : Col → Nat × Nat) c => (z c).1) ∘ fun (f : Col → Nat) (i : Col) =>
      (f i, U i (f i))) = id from rfl, List.map_id]
    apply List.filter_congr
    intro k hk
    have mem := (mem_products _ k).mp hk
    have bs := fun c => band_of_low (mem c)
    apply Bool.eq_iff_iff.mpr
    rw [sepP_iff (u := fun c => U c (k c)) (fun c => (bs c).1.1)]
    simp only [Function.comp, decide_eq_true_eq]
  · rename_i np
    obtain ⟨c, hc⟩ := Classical.not_forall.mp np
    have empty : colLows p.h (p.cols c) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      apply hc
      apply possible_of_band (u := U c l)
      rw [columnBands_packed]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    rw [products_nil (i := c) empty]
    rfl

/-- Direct test of one rank, as needed by a walk: no enumeration of the others. -/
private def allowedCheckP (p : Rep) (k : Rank) : Bool :=
  allCols (fun c => bit (lowerMask p.h (p.cols c)) (k c)) && sepP p k

private theorem allowedCheckP_iff {p : Rep} {k : Rank} : allowedCheckP p k = true ↔ Allowed p.pos k := by
  simp only [allowedCheckP, Bool.and_eq_true, allCols_iff, bit_eq, lowerMask_bit]
  constructor
  · rintro ⟨bs, sep⟩
    let u : Rank := fun c => markFrom p.h (packedAxis (p.cols c)).read (p.h+1) (k c + 1)
    have band (c : Col) : Band p.h (packedAxis (p.cols c)) (k c) (u c) := by
      obtain ⟨v, b, _⟩ := bs c
      change Band _ _ _ (markFrom _ _ _ _)
      rw [band_upper b]
      exact b
    exact ⟨u, ⟨band, (sepP_iff (fun c => (band c).1)).mp sep⟩⟩
  · rintro ⟨u, b⟩
    exact ⟨fun c => ⟨u c, b.band c, width b c⟩, (sepP_iff (fun c => (b.band c).1)).mpr b.sep⟩


/-! ### Stretching, playing and comparing packed positions -/

/-- Cut a packed column at `a`: rows `a-1, a` are repeated above `a` when `a` is a stone row. -/
private def stretchCol (s : PackedCol) (a : Nat) : PackedCol :=
  bif Nat.ble a s.len then ⟨s.len+2, (s.black &&& lowBits a) ||| ((s.black >>> (a-2)) <<< a)⟩ else s

private theorem cut_packedAxis {s : PackedCol} {a : Nat} (two : 2 ≤ a) (ne : a ≠ s.len + 1) :
    cutAxis (packedAxis s) a = packedAxis (stretchCol s a) := by
  show (⟨up a (s.len + 1), fun y => (packedAxis s).read (down a y)⟩ : Axis) = _
  unfold stretchCol
  by_cases le : a ≤ s.len
  · rw [Nat.ble_eq_true_of_le le, Bool.cond_true]
    apply Axis.ext
    · show up a (s.len+1) = s.len + 2 + 1
      unfold up
      split <;> omega
    · funext y
      show (packedAxis s).read (down a y) = _
      unfold down
      rcases y with _ | y
      · rw [ite_eq_left (Nat.zero_le a)]; rfl
      · by_cases ya : y + 1 ≤ a
        · rw [ite_eq_left ya, packedAxis_succ, packedAxis_succ, ite_eq_left (by omega : y < s.len),
            ite_eq_left (by omega : y < s.len + 2)]
          have : ((s.black &&& lowBits a) ||| ((s.black >>> (a-2)) <<< a)).testBit y =
              s.black.testBit y := by
            simp [Nat.testBit_or, Nat.testBit_shiftLeft, lowBits, show y < a by omega,
              show ¬ a ≤ y by omega]
          rw [this]
        · rw [ite_eq_right ya]
          obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y-2, by omega⟩
          rw [show z+2+1-2 = z+1 by omega, packedAxis_succ, packedAxis_succ]
          by_cases zl : z < s.len
          · rw [ite_eq_left zl, ite_eq_left (by omega : z + 2 < s.len + 2)]
            have : ((s.black &&& lowBits a) ||| ((s.black >>> (a-2)) <<< a)).testBit (z+2) =
                s.black.testBit z := by
              simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
                lowBits, show ¬ (z + 2 < a) by omega,
                show a ≤ z + 2 by omega, show a - 2 + (z + 2 - a) = z by omega]
            rw [this]
          · rw [ite_eq_right zl, ite_eq_right (by omega : ¬ (z + 2 < s.len + 2))]
  · have e : Nat.ble a s.len = false := by
      rw [Bool.eq_false_iff]; intro h; exact le (Nat.le_of_ble_eq_true h)
    rw [e, Bool.cond_false]
    apply Axis.ext
    · show up a (s.len+1) = s.len + 1
      unfold up
      split <;> omega
    · funext y
      show (packedAxis s).read (down a y) = _
      unfold down
      by_cases ya : y ≤ a
      · rw [ite_eq_left ya]
      · rw [ite_eq_right ya]
        obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y-3, by omega⟩
        rw [show z+3-2 = z+1 by omega, show z+3 = (z+2)+1 by omega, packedAxis_succ, packedAxis_succ,
          ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Put a stone of colour `x` (`true` is White) on a packed column. -/
private def playCol (s : PackedCol) (x : Bool) : PackedCol :=
  ⟨s.len+1, (s.black &&& lowBits s.len) ||| (bif x then 0 else 2^s.len)⟩

private theorem put_packedAxis (s : PackedCol) (x : Bool) : putAxis (packedAxis s) x = packedAxis (playCol s x) := by
  show (⟨s.len + 1 + 1, fun y => if y = s.len + 1 then Cell.stone x else (packedAxis s).read y⟩ : Axis) = _
  apply Axis.ext
  · rfl
  · funext y
    show (if y = s.len + 1 then Cell.stone x else (packedAxis s).read y) = (packedAxis (playCol s x)).read y
    rcases y with _ | y
    · rw [ite_eq_right (by omega)]; rfl
    · rw [packedAxis_succ, packedAxis_succ]
      show _ = if y < s.len + 1 then
        Cell.stone (!((s.black &&& lowBits s.len) ||| (bif x then 0 else 2^s.len)).testBit y)
        else Cell.air
      by_cases e : y = s.len
      · subst e
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        cases x <;> simp [Nat.testBit_or, lowBits]
      · rw [ite_eq_right (by omega)]
        by_cases yl : y < s.len
        · rw [ite_eq_left yl, ite_eq_left (by omega)]
          cases x <;> simp [Nat.testBit_or, lowBits, yl, Ne.symm e]
        · rw [ite_eq_right yl, ite_eq_right (by omega)]

private def stretchRep (p : Rep) (k : Rank) : Rep := ⟨p.h + 2, fun c => stretchCol (p.cols c) (k c)⟩

private theorem stretch_pos {p : Rep} {k : Rank} (hk : Allowed p.pos k) : stretch p.pos k = (stretchRep p k).pos := by
  obtain ⟨u, b⟩ := hk
  refine Pos.ext rfl (funext fun c => ?_)
  obtain ⟨_, two, _, kind⟩ := b.band c
  change cutAxis (p.pos.col c) (k c) = (stretchRep p k).pos.col c
  rw [pos_col, pos_col]
  apply cut_packedAxis two
  rw [pos_col, packedAxis_top] at kind
  rcases kind with ⟨lt, _⟩ | ⟨e, _⟩ <;> omega

private def playRep (p : Rep) (c : Col) (x : Bool) : Rep :=
  ⟨p.h, fun j => bif Nat.beq j.val c.val then playCol (p.cols j) x else p.cols j⟩

private theorem beq_col {j c : Col} : Nat.beq j.val c.val = decide (j = c) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq, decide_eq_true_eq, Fin.ext_iff]

private theorem play_pos (p : Rep) (c : Col) (x : Bool) : play p.pos c x = (playRep p c x).pos := by
  refine Pos.ext rfl (funext fun j => ?_)
  change (if j = c then putAxis (p.pos.col j) x else p.pos.col j) = (playRep p c x).pos.col j
  rw [pos_col, pos_col]
  simp only [playRep, beq_col]
  by_cases e : j = c
  · rw [ite_eq_left e, decide_eq_true e, Bool.cond_true, put_packedAxis]
  · rw [ite_eq_right e, decide_eq_false e, Bool.cond_false]

/-- Packed columns with the same stones. -/
private def colSame (a b : PackedCol) : Bool :=
  Nat.beq a.len b.len && Nat.beq (a.black &&& lowBits a.len) (b.black &&& lowBits b.len)

private theorem colSame_iff {s t : PackedCol} : colSame s t = true ↔ packedAxis s = packedAxis t := by
  simp only [colSame, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨len, mask⟩
    apply Axis.ext
    · simp [len]
    · funext y
      rcases y with _ | y
      · rfl
      · rw [packedAxis_succ, packedAxis_succ, len]
        by_cases yl : y < t.len
        · rw [ite_eq_left yl, ite_eq_left yl]
          have := congrArg (fun n => n.testBit y) mask
          simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, len, yl, decide_true,
            Bool.and_true] at this
          rw [this]
        · rw [ite_eq_right yl, ite_eq_right yl]
  · intro e
    have len : s.len = t.len := by
      have := congrArg Axis.top e
      simp only [packedAxis_top] at this
      omega
    refine ⟨len, Nat.eq_of_testBit_eq fun y => ?_⟩
    simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, len]
    by_cases yl : y < t.len
    · have := congrArg (fun a => a.read (y+1)) e
      simp only [packedAxis_succ, len, yl, ↓reduceIte, Cell.stone.injEq, Bool.not_inj_iff] at this
      simp [this, yl]
    · simp [yl]

private def samePosP (a b : Rep) : Bool := Nat.beq a.h b.h && allCols fun c => colSame (a.cols c) (b.cols c)

private theorem samePosP_iff {a b : Rep} : samePosP a b = true ↔ a.pos = b.pos := by
  simp only [samePosP, Bool.and_eq_true, Nat.beq_eq, allCols_iff, colSame_iff]
  constructor
  · rintro ⟨h, cols⟩
    exact Pos.ext h (funext fun c => by rw [pos_col, pos_col, cols c])
  · intro e
    refine ⟨congrArg Pos.h e, fun c => ?_⟩
    have := congrArg (fun q => q.col c) e
    simpa only [pos_col] using this

private theorem samePosP_eq (a b : Rep) : samePosP a b = samePos a.pos b.pos := by
  apply Bool.eq_iff_iff.mpr
  exact samePosP_iff.trans (samePos_spec (a := a.pos) (b := b.pos)
    (Complete.board6ToPos_stacks _ _) (Complete.board6ToPos_stacks _ _)).symm

/-! ### Successors, variants, walks and rows on packed positions -/

private def successorsP (p : Rep) : List Rep := (allowedRanksP p).map (stretchRep p)

private theorem successorsP_eq (p : Rep) : (successorsP p).map Rep.pos = successors p.pos := by
  unfold successorsP successors
  rw [List.map_map, allowedRanksP_eq]
  apply List.map_congr_left
  intro k hk
  exact (stretch_pos (mem_allowedRanks.mp hk)).symm

private def freeP (q : Rep) (c : Col) : Bool := Nat.ble ((q.cols c).len + 1) q.h

private theorem freeP_eq (q : Rep) (c : Col) : freeP q c = decide (Free q.pos c) := by
  unfold freeP
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  exact Iff.rfl

private def variantsFromP (before : List Rep) (p : Rep) (c : Col) (x : Bool) : List Rep :=
  let a := playRep p c x
  match before with
  | [] => [a]
  | s::ss =>
    let after := successorsP a
    let played := ((s::ss).filter fun q => freeP q c).map (fun q => playRep q c x)
    a :: played.filter (fun v => !(after.any (samePosP · v)))

private theorem played_eq (after : List Rep) (c : Col) (x : Bool) (L : List Rep) :
    (((L.filter fun q => freeP q c).map fun q => playRep q c x).filter
      fun v => !(after.any (samePosP · v))).map Rep.pos =
    (((L.map Rep.pos).filter fun q => decide (Free q c)).map fun q => play q c x).filter
      fun v => !((after.map Rep.pos).any (samePos · v)) := by
  have hg (v : Rep) : (after.map Rep.pos).any (samePos · v.pos) = after.any (samePosP · v) := by
    rw [List.any_map]
    congr 1
    funext w
    simp only [Function.comp, samePosP_eq]
  induction L with
  | nil => rfl
  | cons q L ih =>
    have hq : freeP q c = decide (Free q.pos c) := freeP_eq q c
    rw [List.filter_cons, List.map_cons, List.filter_cons]
    by_cases hf : Free q.pos c
    · rw [ite_eq_left (by rw [hq]; exact decide_eq_true hf), ite_eq_left (decide_eq_true hf), List.map_cons,
        List.map_cons, List.filter_cons, List.filter_cons, play_pos, hg]
      by_cases hk : after.any (samePosP · (playRep q c x)) = true
      · rw [ite_eq_right (by simp [hk]), ite_eq_right (by simp [hk]), ih]
      · simp only [Bool.not_eq_true] at hk
        rw [ite_eq_left (by simp [hk]), ite_eq_left (by simp [hk]), List.map_cons, ih]
    · rw [ite_eq_right (by rw [hq]; simp [hf]), ite_eq_right (by simp [hf]), ih]

private theorem variantsFromP_eq (before : List Rep) (p : Rep) (c : Col) (x : Bool) :
    (variantsFromP before p c x).map Rep.pos = variantsFrom (before.map Rep.pos) p.pos c x := by
  cases before with
  | nil => simp [variantsFromP, variantsFrom, play_pos]
  | cons s ss =>
    simp only [variantsFromP, variantsFrom]
    rw [List.map_cons, play_pos, ← successorsP_eq]
    congr 1
    rw [← List.map_cons, played_eq]

/-- Masks of a packed board in closed form: no per-row recursion. -/
private def masksP (h : Nat) (ht ink : Col → Nat) : Vector Masks 6 := Vector.ofFn fun c =>
  let black := ink c &&& lowBits (ht c)
  let band := bandBits (ht c + ht c % 2) h
  ⟨black, lowBits (ht c) ^^^ black, band &&& altBits (h/2+1), band &&& (altBits (h/2+1) <<< 1),
   if ht c % 2 = 1 then 2^(ht c) else 0⟩

private theorem masksP_eq (h : Nat) (ht ink : Col → Nat) :
    masksP h ht ink = masks h ⟨ht, fun c y => (ink c).testBit y⟩ := by
  unfold masksP masks
  congr 1
  funext c
  have black : (ink c &&& lowBits (ht c)) = maskRows (fun y => (ink c).testBit y) (ht c) := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_and, mask_bit]
    simp only [lowBits, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  have lower : (bandBits (ht c + ht c % 2) h &&& altBits (h/2+1)) =
      maskRows (fun y => decide (isLowerVert h ⟨ht, fun c y => (ink c).testBit y⟩ c y)) h := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_and, mask_bit, bandBits_bit, altBits_bit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [isLowerVert]
    constructor <;> intro hh <;> omega
  have upper : (bandBits (ht c + ht c % 2) h &&& (altBits (h/2+1) <<< 1)) =
      maskRows (fun y => decide (isUpperVert h ⟨ht, fun c y => (ink c).testBit y⟩ c y)) h := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_and, mask_bit, bandBits_bit, Nat.testBit_shiftLeft, altBits_bit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [isUpperVert]
    constructor <;> intro hh <;> omega
  simp only [black, lower, upper]

private def fullMask (s : Masks) (o : Bool) := s.white ||| s.upper ||| (if o then s.cross else 0)
private def candidateMask (s : Masks) (o : Bool) := s.black ||| s.lower ||| (if o then 0 else s.cross)

private theorem full_bit (h b o c y) :
    (fullMask ((masks h b).get c) (o c)).testBit y = true ↔ Wfull h b o c y := by
  obtain ⟨_,w,_,u,x⟩ := mask_specs h b c y
  cases eq : o c <;> simp [fullMask,Nat.testBit_or,w,u,x,Wfull,eq,or_assoc]

private theorem candidate_bit (h b o c y) :
    (candidateMask ((masks h b).get c) (o c)).testBit y = true ↔ candB h b o c y := by
  obtain ⟨w,_,u,_,x⟩ := mask_specs h b c y
  cases eq : o c <;> simp [candidateMask,Nat.testBit_or,w,u,x,candB,eq,or_assoc]

private def verticalLimit (b : Board6) (w : Window4) (last : Fin 4) (c : Col) (i : Fin 4) : Nat :=
  if w.col i = c ∧ b.ht c ≤ w.row i then
    lowBits (if i ≠ last ∧ b.ht c + b.ht c%2 ≤ w.row i then w.row i+2 else w.row i)
  else 0

private theorem limit_bit (b w last c i y) :
    (verticalLimit b w last c i).testBit y = true ↔
    w.col i = c ∧ b.ht c ≤ w.row i ∧
      (y < w.row i ∨ (i ≠ last ∧ b.ht c + b.ht c%2 ≤ w.row i ∧ y ≤ w.row i+1)) := by
  unfold verticalLimit
  split
  · rename_i hit
    simp only [lowBits,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    split <;> omega
  · rename_i miss
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    exact fun h => miss ⟨h.1,h.2.1⟩

private def forceMask (b : Board6) (m : CrossPairing b) (o : Col → Bool)
    (w : Window4) (last : Fin 4) (s : Vector Masks 6) (c : Col) : Nat :=
  let touched := ∃ i : Fin 4, (w.col i=c ∨ w.col i=m.partner c) ∧
      (b.ht (w.col i) < w.row i ∨ (w.row i=b.ht (w.col i) ∧ b.ht (w.col i)%2=1 ∧ i≠last))
  (s.get c).white ||| ((s.get c).upper &&& unionBits (List.finRange 4) (verticalLimit b w last c)) |||
    (if o c && decide touched then (s.get c).cross else 0)

private theorem force_bit (h b m o w last c y) :
    (forceMask b m o w last (masks h b) c).testBit y = true ↔ forcedWhite h b m o w last c y := by
  obtain ⟨_,white,_,upper,cross⟩ := mask_specs h b c y
  have guard (t : Prop) [Decidable t] (n : Nat) : (if t then n else 0).testBit y = true ↔
      t ∧ n.testBit y = true := by by_cases ht : t <;> simp [ht]
  simp only [forceMask,guard,decide_eq_true_eq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    union_bit,List.mem_finRange,true_and,limit_bit,white,upper,forcedWhite]
  simp only [cross,or_assoc,and_comm,and_left_comm]

/-- Lowest set bit of a nonzero mask. Nothing depends on its correctness:
    each use is followed by an explicit test that no bit lies below it. -/
private def lowBit (x : Nat) : Nat := Nat.log2 (x ^^^ (x - 1))

private theorem le_of_low_clear {x t y : Nat} (clear : (x &&& lowBits t) = 0)
    (hy : x.testBit y = true) : t ≤ y := by
  apply Nat.le_of_not_lt
  intro lt
  have bit := congrArg (fun n => n.testBit y) clear
  simp only [Nat.testBit_and, lowBits, Nat.testBit_two_pow_sub_one, hy, Nat.zero_testBit,
    Bool.true_and, decide_eq_false_iff_not] at bit
  exact bit lt

/-- Bits of `hits` at rows where slot `last` can be Black's final move. On a
    vertical line only the top slot qualifies. -/
private def validHits (b : Board6) (a : Encoding.Line) (last : Fin 4) (hits : Nat) : Nat :=
  let t := b.ht (a.col last) - a.dy last
  match a with
  | .v _ => if last.val = 3 then (hits >>> t) <<< t else 0
  | _ => (hits >>> t) <<< t

private theorem validHits_bit {b : Board6} {a : Encoding.Line} {last : Fin 4} {hits y : Nat}
    (valid : ValidGravityLast b (a.win y) last) (hit : hits.testBit y = true) :
    (validHits b a last hits).testBit y = true := by
  have base := valid.1
  simp only [Encoding.win_col, Encoding.win_row] at base
  have shifted : ((hits >>> (b.ht (a.col last) - a.dy last)) <<<
      (b.ht (a.col last) - a.dy last)).testBit y = true := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have e : b.ht (a.col last) - a.dy last + (y - (b.ht (a.col last) - a.dy last)) = y := by omega
    rw [e, hit]
    simp only [Bool.and_true, decide_eq_true_eq]
    omega
  cases a with
  | v c =>
    have top : last.val = 3 := by
      have step := valid.2 3
      simp only [Encoding.win_col, Encoding.win_row] at step
      have hc : ∀ k, Encoding.Line.col (.v c) k = c := fun _ => rfl
      have hd : ∀ k, Encoding.Line.dy (.v c) k = k.val := fun _ => rfl
      have e3 : ((3 : Fin 4) : Nat) = 3 := rfl
      simp only [hc, hd, e3] at step base
      have lt4 := last.isLt
      have h3 := step (by omega) trivial
      omega
    simp only [validHits, top, ↓reduceIte]
    exact shifted
  | hz c => exact shifted
  | up c => exact shifted
  | dn c => exact shifted

/-- The cells forced for White only grow when a line's window moves upward. -/
private theorem forced_mono {H : Nat} {b : Board6} {M : CrossPairing b} {o : Col → Bool}
    {a : Encoding.Line} {y0 y : Nat} {last : Fin 4} (le : y0 ≤ y) {c : Col} {r : Nat}
    (f : forcedWhite H b M o (a.win y0) last c r) : forcedWhite H b M o (a.win y) last c r := by
  unfold forcedWhite at f ⊢
  simp only [Encoding.win_col, Encoding.win_row] at f ⊢
  rcases f with w | ⟨u, k, hk, hk2, hk3⟩ | ⟨x, t, k, hk, hk2⟩
  · exact .inl w
  · refine .inr (.inl ⟨u, k, hk, by omega, ?_⟩)
    rcases hk3 with lt | ⟨ne, le2, le3⟩
    · exact .inl (by omega)
    · exact .inr ⟨ne, by omega, by omega⟩
  · refine .inr (.inr ⟨x, t, k, hk, ?_⟩)
    rcases hk2 with lt | ⟨eq, odd, ne⟩
    · exact .inl (by omega)
    · by_cases same : y0 = y
      · subst same
        exact .inr ⟨eq, odd, ne⟩
      · exact .inl (by omega)

/-- One line of the orientation test. The window condition is monotone in the
    row, so only the lowest hit and, per final slot, the lowest valid hit matter. -/
private def lineCheck (b : Board6) (m : CrossPairing b) (o : Col → Bool) (s : Vector Masks 6)
    (a : Encoding.Line) (hits : Nat) : Bool :=
  hits == 0 || (
    ((hits &&& lowBits (lowBit hits)) == 0) &&
    decide (∃ i, b.ht ((a.win (lowBit hits)).col i) ≤ (a.win (lowBit hits)).row i) &&
    (List.finRange 4).all fun last =>
      validHits b a last hits == 0 ||
        (((validHits b a last hits &&& lowBits (lowBit (validHits b a last hits))) == 0) &&
          maskFour (forceMask b m o (a.win (lowBit (validHits b a last hits))) last s)))

private theorem lineCheck_ok {h : Nat} {b : Board6} {m : CrossPairing b} {o : Col → Bool}
    {a : Encoding.Line} {hits y : Nat}
    (ok : lineCheck b m o (masks h b) a hits = true) (hit : hits.testBit y = true) :
    (∃ i, b.ht ((a.win y).col i) ≤ (a.win y).row i) ∧
    ∀ i, ValidGravityLast b (a.win y) i → hasFourProp (forcedWhite h b m o (a.win y) i) := by
  have nz : hits ≠ 0 := by
    rintro rfl
    simp at hit
  simp only [lineCheck, Bool.or_eq_true, beq_iff_eq, nz, false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at ok
  obtain ⟨⟨clear, low⟩, lasts⟩ := ok
  have y1le := le_of_low_clear clear hit
  refine ⟨?_, fun i valid => ?_⟩
  · obtain ⟨i, hi⟩ := low
    simp only [Encoding.win_col, Encoding.win_row] at hi ⊢
    exact ⟨i, by omega⟩
  · have vb := validHits_bit valid hit
    have vnz : validHits b a i hits ≠ 0 := by
      intro z
      rw [z] at vb
      simp at vb
    rcases lasts i with z | ⟨clear0, four⟩
    · exact absurd z vnz
    · have y0le := le_of_low_clear clear0 vb
      exact hasFour_mono (fun c r f => forced_mono y0le ((force_bit ..).mp f))
        ((maskFour_spec _).mp four)

/-- Cells forced for White without using any cross cell. -/
private def forceMin (b : Board6) (w : Window4) (last : Fin 4) (s : Vector Masks 6) (c : Col) : Nat :=
  (s.get c).white ||| ((s.get c).upper &&& unionBits (List.finRange 4) (verticalLimit b w last c))

private theorem forceMin_bit {h : Nat} {b : Board6} {w : Window4} {last : Fin 4} {c : Col} {y : Nat}
    (M : CrossPairing b) (o : Col → Bool)
    (f : (forceMin b w last (masks h b) c).testBit y = true) : forcedWhite h b M o w last c y := by
  obtain ⟨_,white,_,upper,_⟩ := mask_specs h b c y
  simp only [forceMin, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    union_bit, List.mem_finRange, true_and, limit_bit, white, upper] at f
  unfold forcedWhite
  rcases f with w0 | ⟨u, k, hk⟩
  · exact .inl w0
  · exact .inr (.inl ⟨u, k, hk⟩)

/-- White cells below the window that are forced whatever Black's final slot is. -/
private def coreLimit (b : Board6) (w : Window4) (c : Col) (i : Fin 4) : Nat :=
  if w.col i = c ∧ b.ht c ≤ w.row i then lowBits (w.row i) else 0

private def coreMask (b : Board6) (w : Window4) (s : Vector Masks 6) (c : Col) : Nat :=
  (s.get c).white ||| ((s.get c).upper &&& unionBits (List.finRange 4) (coreLimit b w c))

private theorem coreMask_bit {h : Nat} {b : Board6} {w : Window4} {c : Col} {y : Nat}
    (M : CrossPairing b) (o : Col → Bool) (last : Fin 4)
    (f : (coreMask b w (masks h b) c).testBit y = true) : forcedWhite h b M o w last c y := by
  obtain ⟨_,white,_,upper,_⟩ := mask_specs h b c y
  simp only [coreMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    union_bit, List.mem_finRange, true_and, white, upper] at f
  unfold forcedWhite
  rcases f with w0 | ⟨u, k, hk⟩
  · exact .inl w0
  · refine .inr (.inl ⟨u, k, ?_⟩)
    unfold coreLimit at hk
    split at hk
    · rename_i hit
      simp only [lowBits, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hk
      exact ⟨hit.1, hit.2, .inl hk⟩
    · simp at hk

/-- One four-test per line: White's cells below the lowest hit already contain a
    four. Covers every orientation and every final slot at once. -/
private def lineCheckCore (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (hits : Nat) : Bool :=
  hits == 0 || (
    ((hits &&& lowBits (lowBit hits)) == 0) &&
    decide (∃ i, b.ht ((a.win (lowBit hits)).col i) ≤ (a.win (lowBit hits)).row i) &&
    maskFour (coreMask b (a.win (lowBit hits)) s))

private theorem lineCheckCore_ok {h : Nat} {b : Board6} (M : CrossPairing b) (o : Col → Bool)
    {a : Encoding.Line} {hits y : Nat}
    (ok : lineCheckCore b (masks h b) a hits = true) (hit : hits.testBit y = true) :
    (∃ i, b.ht ((a.win y).col i) ≤ (a.win y).row i) ∧
    ∀ i, ValidGravityLast b (a.win y) i → hasFourProp (forcedWhite h b M o (a.win y) i) := by
  have nz : hits ≠ 0 := by
    rintro rfl
    simp at hit
  simp only [lineCheckCore, Bool.or_eq_true, beq_iff_eq, nz, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨clear, low⟩, four⟩ := ok
  have y1le := le_of_low_clear clear hit
  refine ⟨?_, fun i _ => ?_⟩
  · obtain ⟨i, hi⟩ := low
    simp only [Encoding.win_col, Encoding.win_row] at hi ⊢
    exact ⟨i, by omega⟩
  · exact hasFour_mono (fun c r f => forced_mono y1le (coreMask_bit M o i f))
      ((maskFour_spec _).mp four)

/-- `lineCheck` for all orientations at once: every cross cell counts as a Black
    candidate and none counts as forced for White. When it passes, the line
    holds under every orientation. -/
private def lineCheckMin (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (hits : Nat) : Bool :=
  hits == 0 || (
    ((hits &&& lowBits (lowBit hits)) == 0) &&
    decide (∃ i, b.ht ((a.win (lowBit hits)).col i) ≤ (a.win (lowBit hits)).row i) &&
    (List.finRange 4).all fun last =>
      validHits b a last hits == 0 ||
        (((validHits b a last hits &&& lowBits (lowBit (validHits b a last hits))) == 0) &&
          maskFour (forceMin b (a.win (lowBit (validHits b a last hits))) last s)))

private theorem lineCheckMin_ok {h : Nat} {b : Board6} (M : CrossPairing b) (o : Col → Bool)
    {a : Encoding.Line} {hits y : Nat}
    (ok : lineCheckMin b (masks h b) a hits = true) (hit : hits.testBit y = true) :
    (∃ i, b.ht ((a.win y).col i) ≤ (a.win y).row i) ∧
    ∀ i, ValidGravityLast b (a.win y) i → hasFourProp (forcedWhite h b M o (a.win y) i) := by
  have nz : hits ≠ 0 := by
    rintro rfl
    simp at hit
  simp only [lineCheckMin, Bool.or_eq_true, beq_iff_eq, nz, false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at ok
  obtain ⟨⟨clear, low⟩, lasts⟩ := ok
  have y1le := le_of_low_clear clear hit
  refine ⟨?_, fun i valid => ?_⟩
  · obtain ⟨i, hi⟩ := low
    simp only [Encoding.win_col, Encoding.win_row] at hi ⊢
    exact ⟨i, by omega⟩
  · have vb := validHits_bit valid hit
    have vnz : validHits b a i hits ≠ 0 := by
      intro z
      rw [z] at vb
      simp at vb
    rcases lasts i with z | ⟨clear0, four⟩
    · exact absurd z vnz
    · have y0le := le_of_low_clear clear0 vb
      exact hasFour_mono (fun c r f => forced_mono y0le (forceMin_bit M o f))
        ((maskFour_spec _).mp four)

private def orientationCheck (_h : Nat) (b : Board6) (m : CrossPairing b) (o : Col → Bool)
    (s : Vector Masks 6) : Bool :=
  let candidates := Vector.ofFn fun c => candidateMask (s.get c) (o c)
  maskFour (fun c => fullMask (s.get c) (o c)) && Encoding.lines.xs.all fun a =>
    lineCheck b m o s a (lineMask candidates.get a)

private theorem orient_ok {h b m o} (_even : h%2=0) (_cap : ∀ c, b.ht c ≤ h)
    (ok : orientationCheck h b m o (masks h b) = true) :
    hasFourProp (Wfull h b o) ∧ ∀ w : Window4,
      (∀ i, candB h b o (w.col i) (w.row i)) →
      (∃ i, b.ht (w.col i) ≤ w.row i) ∧
      ∀ i, ValidGravityLast b w i → hasFourProp (forcedWhite h b m o w i) := by
  obtain ⟨white,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨hasFour_mono (fun c y => (full_bit ..).mp) ((maskFour_spec _).mp white),?_⟩
  intro w hc
  obtain ⟨a,y,rfl⟩ := Encoding.covers_window w
  have hit : (lineMask (Vector.ofFn fun c => candidateMask ((masks h b).get c) (o c)).get a).testBit y = true := by
    apply (line_bit ..).mpr
    intro i
    have cand := hc i
    simp only [Encoding.win_col,Encoding.win_row] at cand
    simpa only [vector_val,candidate_bit] using cand
  exact lineCheck_ok (List.all_eq_true.mp rest a (Encoding.lines.mem _)) hit

/-- Bits on even columns never enter a cross-pair. Enumerate the odd columns
    alone and fill all other orientation bits with false. -/
private def orientations (b : Board6) : List (Col → Bool) :=
  products fun c => if b.ht c % 2 = 1 then [false,true] else [false]

/-- The orientation test, shared across orientations where possible: the full
    White set is first tried without cross cells, and each line is first tried
    with `lineCheckMin`; only what fails there is redone per valid orientation. -/
private def matchingCheckWithSpec (h : Nat) (b : Board6) (p : Partners) (s : Vector Masks 6) : Bool :=
  if hp : Encoding.legalMap b p then
    let m : CrossPairing b := ⟨p,hp.1,hp.2.1,hp.2.2⟩
    let os := (orientations b).filter fun o => decide (ValidOrient b m o)
    let super := Vector.ofFn fun c => candidateMask (s.get c) false
    decide (h%2=0 ∧ ∀ c, b.ht c ≤ h) &&
      (maskFour (fun c => (s.get c).white ||| (s.get c).upper) ||
        os.all fun o => maskFour (fun c => fullMask (s.get c) (o c))) &&
      Encoding.lines.xs.all fun a =>
        lineCheckCore b s a (lineMask super.get a) || lineCheckMin b s a (lineMask super.get a) ||
          os.all fun o =>
            lineCheck b m o s a (lineMask (Vector.ofFn fun c => candidateMask (s.get c) (o c)).get a)
  else false

private def matchingCheck (h : Nat) (b : Board6) (p : Partners) : Bool :=
  matchingCheckWithSpec h b p (masks h b)

private theorem matching_ok {h b p} (ok : matchingCheck h b p = true) :
    ∃ m : CrossPairing b, PairLeafProp h b m := by
  unfold matchingCheck matchingCheckWithSpec at ok
  split at ok
  next hp =>
    let m : CrossPairing b := ⟨p,hp.1,hp.2.1,hp.2.2⟩
    obtain ⟨hcf,linePart⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hc,fullPart⟩ := Bool.and_eq_true_iff.mp hcf
    obtain ⟨he,cap⟩ := of_decide_eq_true hc
    refine ⟨m,he,cap,?_⟩
    intro o valid
    let q := fun c => if b.ht c % 2 = 1 then o c else false
    have qmem : q ∈ orientations b := (mem_products _ q).mpr fun c => by
      by_cases odd : b.ht c % 2 = 1 <;> cases ho : o c <;> simp [q,odd,ho]
    have vq : ValidOrient b m q := by
      intro c odd
      simpa only [q,ite_eq_left odd,ite_eq_left (m.partner_odd c odd)] using valid c odd
    have qos : q ∈ (orientations b).filter fun o => decide (ValidOrient b m o) :=
      List.mem_filter.mpr ⟨qmem, decide_eq_true vq⟩
    have hf : hasFourProp (Wfull h b q) := by
      rcases Bool.or_eq_true_iff.mp fullPart with base | each
      · refine hasFour_mono (fun c y bit => ?_) ((maskFour_spec _).mp base)
        obtain ⟨_,white,_,upper,_⟩ := mask_specs h b c y
        simp only [Nat.testBit_or, Bool.or_eq_true, white, upper] at bit
        rcases bit with w | u
        · exact .inl w
        · exact .inr (.inl u)
      · exact hasFour_mono (fun c y => (full_bit ..).mp)
          ((maskFour_spec _).mp (List.all_eq_true.mp each q qos))
    have hr : ∀ w : Window4, (∀ i, candB h b q (w.col i) (w.row i)) →
        (∃ i, b.ht (w.col i) ≤ w.row i) ∧
        ∀ i, ValidGravityLast b w i → hasFourProp (forcedWhite h b m q w i) := by
      intro w hc
      obtain ⟨a,y,rfl⟩ := Encoding.covers_window w
      have wideHit : (lineMask (Vector.ofFn fun c => candidateMask ((masks h b).get c) false).get a).testBit y = true := by
        apply (line_bit ..).mpr
        intro i
        have cand := hc i
        simp only [Encoding.win_col,Encoding.win_row] at cand
        have wide : candB h b (fun _ => false) (a.col i) (y + a.dy i) := by
          rcases cand with z | z | ⟨e,_⟩
          · exact .inl z
          · exact .inr (.inl z)
          · exact .inr (.inr ⟨e,rfl⟩)
        simpa only [vector_val] using (candidate_bit h b (fun _ => false) _ _).mpr wide
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp linePart a (Encoding.lines.mem _))
        with coreOrShared | each
      · rcases Bool.or_eq_true_iff.mp coreOrShared with core | shared
        · exact lineCheckCore_ok m q core wideHit
        exact lineCheckMin_ok m q shared wideHit
      · have hit : (lineMask (Vector.ofFn fun c => candidateMask ((masks h b).get c) (q c)).get a).testBit y = true := by
          apply (line_bit ..).mpr
          intro i
          have cand := hc i
          simp only [Encoding.win_col,Encoding.win_row] at cand
          simpa only [vector_val,candidate_bit] using cand
        exact lineCheck_ok (List.all_eq_true.mp each q qos) hit
    have ec (c y) (e : isCrossCell b c y) : q c = o c := ite_eq_left e.1
    refine ⟨hasFour_mono (fun c y hw => ?_) hf,?_⟩
    · rcases hw with w | u | ⟨e,t⟩
      · exact .inl w
      · exact .inr (.inl u)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t⟩)
    · intro w hw
      have hh := hr w fun i => by
        rcases hw i with z | z | ⟨e,t⟩
        · exact .inl z
        · exact .inr (.inl z)
        · exact .inr (.inr ⟨e,(ec _ _ e).trans t⟩)
      refine ⟨hh.1,fun i hi => hasFour_mono (fun c y hw => ?_) (hh.2 i hi)⟩
      rcases hw with z | z | ⟨e,t,hk⟩
      · exact .inl z
      · exact .inr (.inl z)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t,hk⟩)
  next => contradiction


/- Packed leaf replay. The frame proof still uses arbitrary boards. In the
   kernel's executable path every column is a height and integer masks. -/
private def ones (n : Nat) := (1 <<< n) - 1

private theorem ones_eq (n : Nat) : ones n = lowBits n := by
  simp [ones, lowBits, Nat.shiftLeft_eq]

private def stripes (m : Nat) := ones (2*m) / 3

private theorem stripes_eq (m : Nat) : stripes m = altBits m := by
  have power : 2^(2*m) = 3 * altBits m + 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Nat.pow_add, ih]
      simp only [altBits]
      omega
  simp only [stripes, ones_eq, lowBits, power]
  omega

private theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

private theorem bif_dec {P : Prop} [Decidable P] (a b : α) :
    (bif decide P then a else b) = (if P then a else b) := by
  by_cases h : P <;> simp [h]

private def masksAtP (h ht ink : Nat) : Masks :=
  let occ := ones ht
  let black := ink &&& occ
  let bottom := ht + ht%2
  let band := bif Nat.ble bottom h then ones h ^^^ ones bottom else 0
  let evens := stripes (h/2+1)
  ⟨black, occ ^^^ black, band &&& evens, band &&& (evens <<< 1),
   bif Nat.beq (ht%2) 1 then 1 <<< ht else 0⟩

private theorem masksAtP_eq (h : Nat) (ht ink : Col → Nat) (c : Col) :
    masksAtP h (ht c) (ink c) = (masksP h ht ink).get c := by
  simp only [masksP, vector_val, masksAtP, ones_eq, stripes_eq, ble_dec, beq_dec,
    bif_dec, bandBits, Nat.shiftLeft_eq, Nat.one_mul]

private def union4 (f : Fin 4 → Nat) := f 0 ||| (f 1 ||| (f 2 ||| f 3))
private def any4 (f : Fin 4 → Bool) := f 0 || (f 1 || (f 2 || f 3))
private def all4 (f : Fin 4 → Bool) := f 0 && (f 1 && (f 2 && f 3))

private theorem union4_eq (f : Fin 4 → Nat) : union4 f = unionBits (List.finRange 4) f := by
  change _ = f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| 0)))
  simp [union4]

private theorem all4_eq (f : Fin 4 → Bool) : all4 f = (List.finRange 4).all f := by
  change _ = (f 0 && (f 1 && (f 2 && (f 3 && true))))
  simp [all4]

private theorem any4_iff (f : Fin 4 → Bool) : any4 f = true ↔ ∃ i, f i = true := by
  simp [any4, Fin.exists_fin_succ]

private def allLines (f : Encoding.Line → Bool) : Bool :=
  f (.v 0) && f (.v 1) && f (.v 2) && f (.v 3) && f (.v 4) && f (.v 5) &&
  f (.hz 0) && f (.hz 1) && f (.hz 2) && f (.up 0) && f (.up 1) && f (.up 2) &&
  f (.dn 0) && f (.dn 1) && f (.dn 2)

private theorem allLines_eq (f : Encoding.Line → Bool) :
    allLines f = Encoding.lines.xs.all f := by
  change _ = ([.v 0,.v 1,.v 2,.v 3,.v 4,.v 5,.hz 0,.hz 1,.hz 2,
    .up 0,.up 1,.up 2,.dn 0,.dn 1,.dn 2] : List Encoding.Line).all f
  simp only [allLines, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private def rayCol (a : Encoding.Line) (i : Fin 4) : Col :=
  match a with
  | .v c => c
  | .hz c | .up c | .dn c => ⟨c.val+i.val, by omega⟩

private theorem rayCol_eq (a : Encoding.Line) (i : Fin 4) : rayCol a i = a.col i := by cases a <;> rfl

private def verticalHits (x : Nat) :=
  let two := x &&& (x >>> 1)
  two &&& (two >>> 2)

private theorem verticalHits_eq (x : Nat) :
    verticalHits x = x &&& (x >>> 1) &&& (x >>> 2) &&& (x >>> 3) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [verticalHits, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_assoc]
  rw [show 1+(2+i) = 3+i by omega]

private def rayHits (m : Col → Nat) (a : Encoding.Line) :=
  let x := m (rayCol a 0)
  let b := m (rayCol a 1)
  let c := m (rayCol a 2)
  let d := m (rayCol a 3)
  match a with
  | .v _ => verticalHits x
  | .hz _ => x &&& b &&& c &&& d
  | .up _ => x &&& (b >>> 1) &&& (c >>> 2) &&& (d >>> 3)
  | .dn _ => (x >>> 3) &&& (b >>> 2) &&& (c >>> 1) &&& d

private theorem rayHits_eq (m : Col → Nat) (a : Encoding.Line) : rayHits m a = lineMask m a := by
  cases a <;> simp only [rayHits, verticalHits_eq] <;> rfl

private def spanHits (a b c d : Nat) :=
  (a &&& b &&& c &&& d) ||| (a &&& (b >>> 1) &&& (c >>> 2) &&& (d >>> 3)) |||
    ((a >>> 3) &&& (b >>> 2) &&& (c >>> 1) &&& d)

/-- Test three lines over the same four columns with one zero comparison. -/
private def leafFour (m : Col → Nat) :=
  let a := m 0
  let b := m 1
  let c := m 2
  let d := m 3
  let e := m 4
  let f := m 5
  !Nat.beq (spanHits a b c d) 0 || !Nat.beq (spanHits b c d e) 0 || !Nat.beq (spanHits c d e f) 0 ||
    !Nat.beq (verticalHits a ||| verticalHits b ||| verticalHits c ||| verticalHits d |||
      verticalHits e ||| verticalHits f) 0

private theorem leafFour_eq (m : Col → Nat) : leafFour m = maskFour m := by
  have nz (a b : Nat) : (a ||| b) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
    simp only [ne_zero_bits, Nat.testBit_or, Bool.or_eq_true, exists_or]
  have join (a b : Nat) : (!Nat.beq (a ||| b) 0) = (!Nat.beq a 0 || !Nat.beq b 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.or_eq_true, beq_dec, decide_eq_false_iff_not, nz]
  have nonzero (a : Nat) : (!Nat.beq a 0) = (a != 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_dec, decide_eq_false_iff_not, bne_iff_ne]
  have spans (a b c d) : (!Nat.beq (spanHits a b c d) 0) = spanFour a b c d := by
    simp only [spanHits, spanFour, join, nonzero]
  have verts (a) : (!Nat.beq (verticalHits a) 0) = verticalFour a := by
    rw [verticalHits_eq, nonzero]; rfl
  unfold leafFour maskFour
  rw [Bool.or_comm (_ || _ || _) (!Nat.beq _ 0)]
  simp only [spans, join, verts, Bool.or_assoc]

/-- Scatter the four slot masks into their columns. A vertical line has one
    destination. In the other directions each slot has a distinct column. -/
private def windowUnion (a : Encoding.Line) (f : Fin 4 → Nat) (c : Col) : Nat :=
  match a with
  | .v d => bif Nat.beq c.val d.val then union4 f else 0
  | .hz d | .up d | .dn d =>
    match c.val + 3 - d.val with
    | 3 => f 0 | 4 => f 1 | 5 => f 2 | 6 => f 3 | _ => 0

private theorem windowUnion_eq (a : Encoding.Line) (f : Fin 4 → Nat) (c : Col) :
    windowUnion a f c = unionBits (List.finRange 4) (fun i => if a.col i = c then f i else 0) := by
  rw [← union4_eq]
  cases a with
  | v d =>
    change (bif Nat.beq c.val d.val then union4 f else 0) =
      union4 fun i => if d = c then f i else 0
    by_cases e : d = c
    · subst c; simp
    · have ne : c.val ≠ d.val := fun h => e (Fin.ext h.symm)
      simp [beq_dec, ne, e, union4]
  | hz d | up d | dn d =>
    change (match c.val + 3 - d.val with
      | 3 => f 0 | 4 => f 1 | 5 => f 2 | 6 => f 3 | _ => 0) = _
    simp only [union4, Fin.ext_iff]
    change _ = (if d.val+0 = c.val then f 0 else 0) |||
      ((if d.val+1 = c.val then f 1 else 0) ||| ((if d.val+2 = c.val then f 2 else 0) |||
      (if d.val+3 = c.val then f 3 else 0)))
    simp only [Nat.add_zero]
    by_cases e0 : d.val = c.val
    · rw [show c.val+3-d.val = 3 by omega]
      simp [e0]
    by_cases e1 : d.val+1 = c.val
    · rw [show c.val+3-d.val = 4 by omega]
      simp [e0, e1, show d.val+2 ≠ c.val by omega, show d.val+3 ≠ c.val by omega]
    by_cases e2 : d.val+2 = c.val
    · rw [show c.val+3-d.val = 5 by omega]
      simp [e0, e1, e2, show d.val+3 ≠ c.val by omega]
    by_cases e3 : d.val+3 = c.val
    · rw [show c.val+3-d.val = 6 by omega]
      simp [e0, e1, e2, e3]
    simp only [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, Nat.or_zero]
    split <;> first | rfl | (exfalso; omega)

private def clearBelow (hits low : Nat) := Nat.beq (hits &&& ones low) 0

private def opensAt (ht : Col → Nat) (a : Encoding.Line) (y : Nat) :=
  any4 fun i => Nat.ble (ht (rayCol a i)) (y + a.dy i)

private theorem opensAt_eq (b : Board6) (a : Encoding.Line) (y : Nat) :
    opensAt b.ht a y = decide (∃ i, b.ht ((a.win y).col i) ≤ (a.win y).row i) := by
  rw [Bool.eq_iff_iff]
  simp [opensAt, any4_iff, Nat.ble_eq, rayCol_eq]

private def coreCells (ht : Col → Nat) (s : Col → Masks) (a : Encoding.Line) (y : Nat) (c : Col) :=
  (s c).white ||| ((s c).upper &&& windowUnion a (fun i =>
    let r := y + a.dy i
    bif Nat.ble (ht (rayCol a i)) r then ones r else 0) c)

private theorem coreCells_eq (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (y : Nat) :
    coreCells b.ht s.get a y = coreMask b (a.win y) s := by
  funext c
  simp only [coreCells, coreMask, windowUnion_eq, rayCol_eq, ble_dec, bif_dec, ones_eq]
  congr 2
  apply congrArg (unionBits (List.finRange 4))
  funext i
  by_cases e : a.col i = c <;> simp [coreLimit,e]

private def minCells (ht : Col → Nat) (s : Col → Masks) (a : Encoding.Line) (y : Nat)
    (last : Fin 4) (c : Col) :=
  (s c).white ||| ((s c).upper &&& windowUnion a (fun i =>
    let r := y + a.dy i
    let t := ht (rayCol a i)
    bif Nat.ble t r then
      ones (bif !Nat.beq i.val last.val && Nat.ble (t+t%2) r then r+2 else r)
    else 0) c)

private theorem minCells_eq (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (y : Nat)
    (last : Fin 4) : minCells b.ht s.get a y last = forceMin b (a.win y) last s := by
  funext c
  simp only [minCells, forceMin, windowUnion_eq, rayCol_eq, ble_dec, beq_dec, Bool.cond_eq_ite,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ones_eq, ← Fin.ext_iff]
  congr 2
  apply congrArg (unionBits (List.finRange 4))
  funext i
  by_cases e : a.col i = c <;> simp [verticalLimit,e]

private def forcedCells (ht : Col → Nat) (p : Partners) (o : Col → Bool) (s : Col → Masks)
    (a : Encoding.Line) (y : Nat) (last : Fin 4) (c : Col) :=
  let touched := any4 fun i =>
    let d := rayCol a i
    let r := y + a.dy i
    let t := ht d
    (Nat.beq d.val c.val || Nat.beq d.val (p c).val) &&
      (Nat.ble (t+1) r || (Nat.beq r t && Nat.beq (t%2) 1 && !Nat.beq i.val last.val))
  minCells ht s a y last c ||| (bif o c && touched then (s c).cross else 0)

private theorem forcedCells_eq (b : Board6) (m : CrossPairing b) (o : Col → Bool) (s : Vector Masks 6)
    (a : Encoding.Line) (y : Nat) (last : Fin 4) :
    forcedCells b.ht m.partner o s.get a y last = forceMask b m o (a.win y) last s := by
  funext c
  simp only [forcedCells, minCells_eq, forceMin, forceMask, Encoding.win_col, Encoding.win_row, rayCol_eq]
  congr 1
  rw [Bool.cond_eq_ite]
  congr 1
  simp only [Bool.and_eq_true, any4_iff, Bool.or_eq_true, beq_dec, Nat.ble_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← Fin.ext_iff, Nat.succ_le_iff,
    and_assoc]

private def validHitsP (ht : Col → Nat) (a : Encoding.Line) (last : Fin 4) (hits : Nat) :=
  let t := ht (rayCol a last) - a.dy last
  match a with
  | .v _ => bif Nat.beq last.val 3 then (hits >>> t) <<< t else 0
  | _ => (hits >>> t) <<< t

private theorem validHitsP_eq (b : Board6) (a : Encoding.Line) (last : Fin 4) (hits : Nat) :
    validHitsP b.ht a last hits = validHits b a last hits := by
  cases a <;> simp [validHitsP, validHits, beq_dec, rayCol_eq]

private def coreLineP (ht : Col → Nat) (s : Col → Masks) (a : Encoding.Line) (hits : Nat) :=
  let y := lowBit hits
  Nat.beq hits 0 || (clearBelow hits y && opensAt ht a y && leafFour (coreCells ht s a y))

/-- Both final-slot checks differ only in which White cells they may use. -/
private def lastLineP (ht : Col → Nat) (a : Encoding.Line) (hits : Nat)
    (cells : Nat → Fin 4 → Col → Nat) :=
  let y := lowBit hits
  Nat.beq hits 0 || (clearBelow hits y && opensAt ht a y && all4 fun last =>
    let valid := validHitsP ht a last hits
    let lo := lowBit valid
    Nat.beq valid 0 || (clearBelow valid lo && leafFour (cells lo last)))

private theorem coreLineP_eq (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (hits : Nat) :
    coreLineP b.ht s.get a hits = lineCheckCore b s a hits := by
  simp only [coreLineP, lineCheckCore, clearBelow, ones_eq, coreCells_eq, opensAt_eq, beq_dec, leafFour_eq]
  rfl

private theorem minLineP_eq (b : Board6) (s : Vector Masks 6) (a : Encoding.Line) (hits : Nat) :
    lastLineP b.ht a hits (minCells b.ht s.get a) = lineCheckMin b s a hits := by
  simp only [lastLineP, lineCheckMin, clearBelow, ones_eq, minCells_eq, opensAt_eq, all4_eq, validHitsP_eq, beq_dec, leafFour_eq]
  rfl

private theorem forcedLineP_eq (b : Board6) (m : CrossPairing b) (o : Col → Bool)
    (s : Vector Masks 6) (a : Encoding.Line) (hits : Nat) :
    lastLineP b.ht a hits (forcedCells b.ht m.partner o s.get a) = lineCheck b m o s a hits := by
  simp only [lastLineP, lineCheck, clearBelow, ones_eq, forcedCells_eq, opensAt_eq, all4_eq, validHitsP_eq, beq_dec, leafFour_eq]
  rfl

private def legalP (ht : Col → Nat) (p : Partners) :=
  allCols fun c => !(Nat.beq (ht c%2) 1) ||
    (Nat.beq (p (p c)).val c.val && !Nat.beq (p c).val c.val && Nat.beq (ht (p c)%2) 1)

private theorem legalP_iff (b : Board6) (p : Partners) : legalP b.ht p = true ↔ Encoding.legalMap b p := by
  simp only [legalP, allCols_iff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_dec, decide_eq_true_eq, decide_eq_false_iff_not, ← Fin.ext_iff, Encoding.legalMap]
  constructor
  · intro H
    exact ⟨fun c hc => ((H c).resolve_left (not_not_intro hc)).1.1,
      fun c hc => ((H c).resolve_left (not_not_intro hc)).1.2,
      fun c hc => ((H c).resolve_left (not_not_intro hc)).2⟩
  · rintro ⟨a,d,t⟩ c
    by_cases hc : b.ht c % 2 = 1
    · exact .inr ⟨⟨a c hc,d c hc⟩,t c hc⟩
    · exact .inl hc

private def firstSide (ht : Col → Nat) (p : Partners) (c : Col) :=
  Nat.beq (ht c%2) 1 && Nat.ble (c.val+1) (p c).val

private def pairOrient (ht : Col → Nat) (p : Partners) (seed : Col → Bool) (c : Col) :=
  bif Nat.beq (ht c%2) 1 then
    bif Nat.ble (c.val+1) (p c).val then seed c else !seed (p c)
  else false

/-- Only the smaller column of each pair chooses an orientation. -/
private def pairOrients (ht : Col → Nat) (p : Partners) :=
  (prod6 fun c => bif firstSide ht p c then [false,true] else [false]).map (pairOrient ht p)

private theorem orientations_mem (b : Board6) (o : Col → Bool) :
    o ∈ orientations b ↔ ∀ c, b.ht c%2 ≠ 1 → o c = false := by
  rw [orientations, mem_products]
  constructor
  · intro h c hc
    simpa [hc] using h c
  · intro h c
    by_cases hc : b.ht c%2 = 1
    · cases o c <;> simp [hc]
    · simp [hc,h c hc]

private theorem pairOrients_mem (b : Board6) (m : CrossPairing b) (o : Col → Bool) :
    o ∈ pairOrients b.ht m.partner ↔
      o ∈ (orientations b).filter (fun q => decide (ValidOrient b m q)) := by
  simp only [pairOrients, prod6_eq, List.mem_map, List.mem_filter, orientations_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨seed,_,rfl⟩
    constructor
    · intro c hc
      simp [pairOrient, beq_dec, hc]
    · intro c odd
      have inv := m.partner_invol c odd
      have odd' := m.partner_odd c odd
      have ne : (m.partner c).val ≠ c.val := fun e => m.partner_ne c odd (Fin.ext e)
      by_cases lt : c.val+1 ≤ (m.partner c).val
      · have rev : ¬ (m.partner c).val+1 ≤ c.val := by omega
        simp [pairOrient, ble_dec, odd, odd', inv, lt, rev]
      · have rev : (m.partner c).val+1 ≤ c.val := by omega
        simp [pairOrient, ble_dec, odd, odd', inv, lt, rev]
  · rintro ⟨even,valid⟩
    let seed := fun c => bif firstSide b.ht m.partner c then o c else false
    refine ⟨seed,(mem_products ..).mpr (fun c => ?_),?_⟩
    · cases e : firstSide b.ht m.partner c <;> cases v : o c <;> simp [seed,e,v]
    · funext c
      by_cases odd : b.ht c%2 = 1
      · by_cases lt : c.val+1 ≤ (m.partner c).val
        · simp [pairOrient, firstSide, seed, beq_dec, ble_dec, odd, lt]
        · have inv := m.partner_invol c odd
          have ne : (m.partner c).val ≠ c.val := fun e => m.partner_ne c odd (Fin.ext e)
          have rev : (m.partner c).val+1 ≤ c.val := by omega
          simp [pairOrient, firstSide, seed, beq_dec, ble_dec, odd, lt, m.partner_odd c odd,
            inv, rev, valid c odd]
      · simp [pairOrient, beq_dec, odd, even c odd]

private theorem pairOrients_all (b : Board6) (m : CrossPairing b) (f : (Col → Bool) → Bool) :
    (pairOrients b.ht m.partner).all f =
      ((orientations b).filter (fun q => decide (ValidOrient b m q))).all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, pairOrients_mem]

private def fitsP (h : Nat) (ht : Col → Nat) :=
  Nat.beq (h%2) 0 && allCols fun c => Nat.ble (ht c) h

private theorem fitsP_eq (h : Nat) (ht : Col → Nat) :
    fitsP h ht = decide (h%2=0 ∧ ∀ c, ht c ≤ h) := by
  rw [Bool.eq_iff_iff]
  simp [fitsP, allCols_iff, Nat.beq_eq, Nat.ble_eq]

private def matchingCheckWith (h : Nat) (ht : Col → Nat) (p : Partners) (s : Col → Masks) :=
  let os := pairOrients ht p
  let super := fun c => candidateMask (s c) false
  legalP ht p && (fitsP h ht &&
    (leafFour (fun c => (s c).white ||| (s c).upper) ||
      os.all fun o => leafFour (fun c => fullMask (s c) (o c))) &&
    allLines fun a =>
      let hits := rayHits super a
      coreLineP ht s a hits || lastLineP ht a hits (minCells ht s a) ||
        os.all fun o => lastLineP ht a (rayHits (fun c => candidateMask (s c) (o c)) a)
          (forcedCells ht p o s a))

private theorem matchingCheckWith_eq (h : Nat) (b : Board6) (p : Partners) (s : Vector Masks 6) :
    matchingCheckWith h b.ht p s.get = matchingCheckWithSpec h b p s := by
  unfold matchingCheckWith matchingCheckWithSpec
  split
  next hp =>
    let m : CrossPairing b := ⟨p,hp.1,hp.2.1,hp.2.2⟩
    have ori := pairOrients_all b m
    have vec (f : Col → Nat) : (Vector.ofFn f).get = f := funext (vector_val f)
    have forc (o a hits) := forcedLineP_eq b m o s a hits
    simp only [m] at ori forc
    simp only [(legalP_iff ..).mpr hp, Bool.true_and, fitsP_eq, ori, allLines_eq, vec, rayHits_eq, leafFour_eq,
      coreLineP_eq, minLineP_eq, forc]
  next hp =>
    have no := Bool.eq_false_iff.mpr (fun e => hp ((legalP_iff ..).mp e))
    simp only [no, Bool.false_and]

/-- Force a numeral before passing it to several windows in kernel reduction. -/
private def withNat {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with | 0 => f 0 | k+1 => f (Nat.succ k)

private theorem withNat_eq {α : Type} (v : Nat) (f : Nat → α) : withNat v f = f v := by cases v <;> rfl

private def withSix {α β : Type} (col : Col → (α → β) → β) (act : (Col → α) → β) :=
  col 0 fun a => col 1 fun b => col 2 fun c =>
    col 3 fun d => col 4 fun e => col 5 fun f => act (six a b c d e f)

private theorem six_eta {α : Type} (f : Col → α) : six (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl

private def withMasks {α : Type} (s : Masks) (act : Masks → α) :=
  withNat s.black fun b => withNat s.white fun w => withNat s.lower fun l =>
    withNat s.upper fun u => withNat s.cross fun x => act ⟨b,w,l,u,x⟩

private theorem withMasks_eq {α : Type} (s : Masks) (act : Masks → α) : withMasks s act = act s := by
  simp only [withMasks, withNat_eq]

/-- The same test for a packed board, with its masks in closed form. -/
private def matchingCheckP (h : Nat) (ht ink : Col → Nat) (p : Partners) : Bool :=
  withNat h fun h => withSix (fun c => withNat (ht c)) fun t =>
    withSix (fun c => withMasks (masksAtP h (t c) (ink c))) fun s => matchingCheckWith h t p s

private theorem matchingCheckP_eq (h : Nat) (ht ink : Col → Nat) (p : Partners) :
    matchingCheckP h ht ink p = matchingCheck h ⟨ht, fun c y => (ink c).testBit y⟩ p := by
  unfold matchingCheckP matchingCheck
  simp only [withNat_eq, withSix, withMasks_eq, six_eta]
  rw [← matchingCheckWith_eq, ← masksP_eq]
  simp only [masksAtP_eq h ht ink, six_eta]

private theorem matchingP_ok {h ht ink p} (ok : matchingCheckP h ht ink p = true) :
    ∃ m : CrossPairing ⟨ht, fun c y => (ink c).testBit y⟩,
      PairLeafProp h ⟨ht, fun c y => (ink c).testBit y⟩ m := by
  exact matching_ok ((matchingCheckP_eq ..).symm.trans ok)

private def pointCheckP (p : Rep) := matchingCheckP p.h (fun c => (p.cols c).len)
  (fun c => (p.cols c).black &&& ones (p.cols c).len)

private theorem pointCheckP_eq (p : Rep) (m : Partners) :
    pointCheckP p m = matchingCheck p.h (posToBoard6 p.pos) m := by
  rw [pointCheckP, matchingCheckP_eq]
  congr 1
  refine Board6.mk.injEq .. |>.mpr ⟨rfl,funext fun c => funext fun y => ?_⟩
  change ((p.cols c).black &&& ones (p.cols c).len).testBit y =
    (posToBoard6 (board6ToPos p.h p.board)).stoneB c y
  rw [Complete.board6_roundtrip_stoneB]
  change ((p.cols c).black &&& ones (p.cols c).len).testBit y =
    (if y < (p.cols c).len then (p.cols c).black.testBit y else false)
  by_cases hy : y < (p.cols c).len <;>
    simp [ones_eq, lowBits, hy]

/- A physical warp embeds each old row m at push m. Between push m and
   push (m+1) it repeats old rows m-1,m in that order. The statement about
   the preceding row also holds when several cuts share an endpoint. -/
private structure WarpLaw (xs : List Nat) (w : Warp) : Prop where
  mono : ∀ {m n}, m < n → w.push m < w.push n
  location : ∀ m, w.push m = m + 2 * xs.countP (fun a => decide (a < m))
  original : ∀ m, w.pull (w.push m) = m
  previous : ∀ m, w.pull (w.push m - 1) = m - 1
  gap : ∀ m y, w.push m < y → y < w.push (m+1) →
    w.pull y = if y%2 = m%2 then m else m-1

private theorem warp_add {xs w} (hw : WarpLaw xs w) (a : Nat) :
    WarpLaw (xs ++ [a]) (addCut w a) := by
  have order (m n : Nat) : w.push m ≤ w.push n ↔ m ≤ n := by
    constructor
    · intro h
      exact Nat.le_of_not_gt (fun gt => (Nat.not_lt_of_ge h) (hw.mono gt))
    · intro h
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact Nat.le_of_lt (hw.mono h)
      · exact Nat.le_refl _
  constructor
  · intro m n h
    exact (up_lt ..).mpr (hw.mono h)
  · intro m
    change up (w.push a) (w.push m) = _
    simp only [up,order,List.countP_append]
    by_cases h : a < m
    · simp [Nat.not_le.mpr h,h,hw.location]
      omega
    · simp [Nat.le_of_not_lt h,h,hw.location]
  · intro m
    change w.pull (down _ (up _ _)) = _
    rw [down_up,hw.original]
  · intro m
    change w.pull (down _ (up _ _ - 1)) = _
    rw [down_up_prev,hw.previous]
  · intro m y lo hi
    change up (w.push a) (w.push m) < y at lo
    change y < up (w.push a) (w.push (m+1)) at hi
    change w.pull (down (w.push a) y) = _
    simp only [up,order] at lo hi
    by_cases left : m < a
    · rw [ite_eq_left (by omega)] at lo hi
      rw [down,ite_eq_left (by have := (order (m+1) a).mpr (by omega); omega)]
      exact hw.gap m y lo hi
    · by_cases right : a < m
      · rw [ite_eq_right (by omega)] at lo hi
        have lt := hw.mono right
        rw [down,ite_eq_right (by omega),hw.gap m (y-2) (by omega) (by omega)]
        rw [show (y-2)%2=y%2 by omega]
      · have e : a = m := by omega
        subst m
        rw [ite_eq_left (by omega)] at lo
        rw [ite_eq_right (by omega)] at hi
        have parity := hw.location a
        rw [down,ite_eq_right (by omega)]
        by_cases next : y = w.push a + 1
        · rw [show y-2 = w.push a-1 by omega,hw.previous,ite_eq_right (by omega)]
        by_cases next' : y = w.push a + 2
        · rw [show y-2 = w.push a by omega,hw.original,ite_eq_left (by omega)]
        · rw [hw.gap a (y-2) (by omega) (by omega)]
          rw [show (y-2)%2=y%2 by omega]

private theorem warp_law (xs : List Nat) : WarpLaw xs (warp xs) := by
  suffices aux : ∀ ys : List Nat, WarpLaw ys.reverse (warp ys.reverse) by
    simpa using aux xs.reverse
  intro ys
  induction ys with
  | nil =>
    refine ⟨fun h => h,fun _ => by simp [warp,ident],fun _ => rfl,fun _ => rfl,?_⟩
    intro m y lo hi
    change m < y at lo
    change y < m+1 at hi
    omega
  | cons a as ih => simpa [warp,List.foldl_append] using warp_add ih a

/-- Expand a chart in base coordinates. Equal marks are kept with multiplicity. -/
private def expand (f : Nat → Rank) (n : Nat → Nat) : Nat → List Rank
  | 0 => []
  | t+1 => expand f n t ++ List.replicate (n t) (f t)

private theorem expand_length (f : Nat → Rank) (n : Nat → Nat) (t : Nat) :
    (expand f n t).length = sumPrefix n t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [expand,sumPrefix,ih]

private theorem expand_congr {f : Nat → Rank} {n d : Nat → Nat} {t}
    (eq : ∀ i, i<t → n i = d i) : expand f n t = expand f d t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [expand,expand,ih (fun i hi => eq i (by omega)),eq t (by omega)]

private theorem expand_more (f : Nat → Rank) (n : Nat → Nat) {i t : Nat} (hi : i<t) :
    (expand f (fun j => if j=i then n j+1 else n j) t).Perm (f i :: expand f n t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : i=t
    · subst i
      simp only [expand,↓reduceIte,List.replicate_succ]
      rw [expand_congr (d := n) (fun j hj => ite_eq_right (by omega))]
      exact List.perm_middle
    · simp only [expand,ite_eq_right (Ne.symm e)]
      exact (ih (by omega)).append_right _

private theorem chart_multiplicities {xs : List Rank} {f : Nat → Rank} {k : Nat}
    (covered : ∀ a ∈ xs, ∃ i : Fin k, f i = a) :
    ∃ v : Fin k → Nat, xs.Perm (expand f (Encoding.pad v) k) := by
  suffices aux : ∃ n, xs.Perm (expand f n k) by
    obtain ⟨n,hn⟩ := aux
    refine ⟨fun i => n i,?_⟩
    rwa [expand_congr (n := Encoding.pad _) (d := n) (fun j hj => by simp [Encoding.pad,hj])]
  induction xs with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    suffices e : ∀ t, expand f (fun _ => 0) t = [] by rw [e]
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [expand,ih]
  | cons a as ih =>
    obtain ⟨n,hn⟩ := ih (fun z hz => covered z (by simp [hz]))
    obtain ⟨i,ei⟩ := covered a (by simp)
    exact ⟨_,(List.Perm.cons a hn).trans (ei ▸ (expand_more f n i.isLt).symm)⟩

private theorem expand_count (f : Nat → Rank) (n : Nat → Nat) (t : Nat) (c : Col) (r : Nat) :
    (profile c (expand f n t)).countP (fun a => decide (a < r+1)) =
      Encoding.weight (fun i => f i c) r n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa [expand,profile,List.countP_append,List.countP_replicate,Encoding.weight,
      Nat.lt_succ_iff] using congrArg (· + (if f t c ≤ r then n t else 0)) ih

private theorem interval_index (f : Nat → Nat) {a b z : Nat} (lo : f a ≤ z) (hi : z < f b) (le : a ≤ b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ z ∧ z < f (i+1) := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    rw [e] at lo
    omega
  | succ b ih =>
    have ne : a ≠ b+1 := fun e => (Nat.not_lt_of_ge (e ▸ lo)) hi
    by_cases h : f b ≤ z
    · exact ⟨b,by omega,by omega,h,hi⟩
    · obtain ⟨i,ai,ib,il,iu⟩ := ih (by omega) (by omega)
      exact ⟨i,ai,by omega,il,iu⟩


private def phase (b : Board6) (c : Col) (l parity : Nat) : Bool :=
  if parity%2=l%2 then b.stoneB c (l-2) else b.stoneB c (l-1)

private abbrev levels {h k} (g : Encoding.Frame h k) (i : Nat) (c : Col) :=
  Encoding.levelAt g.chain c i

private theorem original_black (h : Nat) (b : Board6) (c : Col) {i} (hi : i < b.ht c) :
    ((board6ToPos h b).col c).read (i+1) = .stone false ↔ b.stoneB c i = true := by
  change (if i < b.ht c then Cell.stone (!(b.stoneB c i)) else .air) = _ ↔ _
  cases b.stoneB c i <;> simp [hi]

/-- Identify the physical SW series with the encoded board, including every
    old stone and every inserted stone. The frame's level l denotes insertion
    after one-based row l. Its first new cell copies row l-1. -/
private theorem frame_series {h k} (g : Encoding.Frame h k) (n : Nat → Nat)
    (two : ∀ (j : Fin k) c, 2 ≤ (g.chain.shape j).level c)
    (evenBit : ∀ (j : Fin k) c, (g.chain.shape j).evenBlack c = phase g.base c ((g.chain.shape j).level c) 0)
    (oddBit : ∀ (j : Fin k) c, (g.chain.shape j).oddBlack c = phase g.base c ((g.chain.shape j).level c) 1)
    (st : ∀ c, Stack ((series (board6ToPos h g.base) (expand (levels g) n k)).col c)) :
    posToBoard6 (series (board6ToPos h g.base) (expand (levels g) n k)) = g.board n := by
  let X := expand (levels g) n k
  let p := board6ToPos h g.base
  let w := fun c => warp (profile c X)
  have law (c) : WarpLaw (profile c X) (w c) := warp_law _
  have loc (c i) : (w c).push (i+1) = Encoding.rowOf g.chain n c i + 1 := by
    rw [(law c).location,expand_count]
    change i+1+2*Encoding.weight (Encoding.levelAt g.chain c) i n k =
      i+2*Encoding.weight (Encoding.levelAt g.chain c) i n k+1
    omega
  have ht (c) : (posToBoard6 (series p X)).ht c = (g.board n).ht c := by
    change (w c).push (g.base.ht c+1)-1 = Encoding.rowOf g.chain n c _
    rw [loc]; omega
  have gap_color (c l y : _) (hl : 2 ≤ l) (mat : l ≤ g.base.ht c)
      (lo : (w c).push l < y+1) (hi : y+1 < (w c).push (l+1)) :
      (p.col c).read ((w c).pull (y+1)) = .stone false ↔ phase g.base c l y = true := by
    rw [(law c).gap l (y+1) lo hi]
    unfold phase
    by_cases eq : y%2=l%2
    · rw [ite_eq_left eq,ite_eq_right (by omega)]
      simpa only [show l-2+1=l-1 by omega] using
        original_black h g.base c (i := l-2) (by omega)
    · rw [ite_eq_right eq,ite_eq_left (by omega)]
      simpa only [show l-1+1=l by omega] using
        original_black h g.base c (i := l-1) (by omega)
  have start (c l : _) (hl : 0<l) :
      (w c).push l = l + 2 * sumPrefix n (Encoding.cutN (Encoding.levelAt g.chain c) (l-1) k) := by
    have e := loc c (l-1)
    rw [show l-1+1=l by omega,Encoding.rowOf_anchor] at e
    omega
  have old (c i : _) (hi : i < g.base.ht c) :
      (p.col c).read ((w c).pull (Encoding.rowOf g.chain n c i + 1)) = .stone false ↔
        g.base.stoneB c i = true := by
    rw [← loc,(law c).original]
    exact original_black _ _ _ hi
  have phase_iff (j : Fin k) (c y : _) :
      phase g.base c ((g.chain.shape j).level c) y = true ↔
        (y%2=1 ∧ (g.chain.shape j).oddBlack c = true) ∨
        (y%2≠1 ∧ (g.chain.shape j).evenBlack c = true) := by
    by_cases eq : y%2=1
    · simp [eq,oddBit,phase]
    · simp [evenBit,phase,show y%2=0 by omega]
  have inkEq (c y) : (p.col c).read ((w c).pull (y+1)) = .stone false ↔
      Encoding.ink g.chain n c y := by
    constructor
    · intro black
      have bound : y+1 < (w c).push (g.base.ht c+1) := by
        apply Nat.lt_of_not_ge
        intro ge
        have ha := (st c).air (y+1) ge
        change (p.col c).read ((w c).pull (y+1)) = .air at ha
        rw [ha] at black
        contradiction
      have first : (w c).push 1 = 1 := by
        rw [loc c 0]
        suffices e : Encoding.cutN (Encoding.levelAt g.chain c) 0 k = 0 by
          simp [Encoding.rowOf_anchor,e,sumPrefix]
        by_cases zero : k=0
        · subst k; rfl
        · let j : Fin k := ⟨0,by omega⟩
          have t := two j c
          have e := Encoding.stone_gap_prefix g.chain c 0 j
          change 0 < _ ↔ _ at e
          omega
      obtain ⟨l,hl,lh,low,high⟩ := interval_index ((w c).push) (a := 1)
        (b := g.base.ht c+1) (z := y+1) (by omega) bound (by omega)
      by_cases atOld : (w c).push l = y+1
      · have yy : y = Encoding.rowOf g.chain n c (l-1) := by
          have e := loc c (l-1)
          rw [show l-1+1=l by omega, atOld] at e
          omega
        subst y
        exact .inl ⟨⟨l-1,by omega⟩,(old c _ (by omega)).mp black,rfl⟩
      · let f := Encoding.levelAt g.chain c
        let lo := Encoding.cutN f (l-1) k
        let hi := Encoding.cutN f l k
        have le : lo ≤ hi := by
          by_cases e : lo=0
          · omega
          have lk : lo ≤ k := Encoding.cutN_le ..
          let j : Fin k := ⟨lo-1,by omega⟩
          have t := (Encoding.stone_gap_prefix g.chain c (l-1) j).mp
            (show j.val < lo by dsimp [j]; omega)
          have u : j.val < hi := (Encoding.stone_gap_prefix g.chain c l j).mpr (by omega)
          dsimp [j] at u
          omega
        have L := start c l (by omega)
        have U := loc c l
        rw [Encoding.rowOf_anchor] at U
        change (w c).push l = l+2*sumPrefix n lo at L
        change (w c).push (l+1) = l+2*sumPrefix n hi+1 at U
        obtain ⟨i,li,iu,il,ir⟩ := interval_index (fun z => l+2*sumPrefix n z)
          (a := lo) (b := hi) (z := y) (by omega) (by omega) le
        have ik : hi ≤ k := Encoding.cutN_le ..
        let j : Fin k := ⟨i,by omega⟩
        have upper := (Encoding.stone_gap_prefix g.chain c l j).mp iu
        have notLower : ¬ (g.chain.shape j).level c ≤ l-1 := fun h =>
          (Nat.not_lt_of_ge li) ((Encoding.stone_gap_prefix g.chain c (l-1) j).mpr h)
        have eq : (g.chain.shape j).level c = l := by omega
        have mat : l ≤ g.base.ht c := by omega
        refine .inr ⟨j,by omega,?_,?_,(phase_iff j c y).mp ?_⟩
        · simpa [Encoding.gapBase,eq,Nat.min_eq_left mat,j] using il
        · simpa [Encoding.gapBase,eq,Nat.min_eq_left mat,j] using ir
        · rw [eq]
          exact (gap_color c l y (eq ▸ two j c) mat (by omega) high).mp black
    · rintro (⟨i,black,rfl⟩ | ⟨j,mat,low,high,color⟩)
      · exact (old c i i.isLt).mpr black
      · let l := (g.chain.shape j).level c
        have t : 2 ≤ l := two j c
        have lo : Encoding.cutN (Encoding.levelAt g.chain c) (l-1) k ≤ j.val :=
          Nat.le_of_not_gt fun e => (show ¬ l ≤ l-1 by omega)
            ((Encoding.stone_gap_prefix g.chain c _ j).mp e)
        have hi := (Encoding.stone_gap_prefix g.chain c l j).mpr (Nat.le_refl l)
        have a := sumPrefix_mono n lo
        have b : sumPrefix n (j.val+1) ≤ sumPrefix n (Encoding.cutN (Encoding.levelAt g.chain c) l k) :=
          sumPrefix_mono n (by omega)
        have L := start c l (by omega)
        have U := loc c l
        rw [Encoding.rowOf_anchor] at U
        simp only [Encoding.gapBase,Nat.min_eq_left mat] at low high
        change l + 2*sumPrefix n j.val ≤ y at low
        change y < l + 2*sumPrefix n (j.val+1) at high
        exact (gap_color c l y t mat (by omega) (by omega)).mpr ((phase_iff j c y).mpr color)
  have bits : (posToBoard6 (series p X)).stoneB = (g.board n).stoneB := by
    funext c y
    apply Bool.eq_iff_iff.mpr
    rw [Encoding.board_ink]
    exact decide_eq_true_iff.trans (inkEq c y)
  exact Board6.mk.injEq .. |>.mpr ⟨funext ht,bits⟩


private instance rankEq : DecidableEq Rank := fun a b =>
  decidable_of_iff (∀ c, a c = b c) ⟨funext,fun e c => congrFun e c⟩

private instance (a b : Rank) : Decidable (Below a b) :=
  inferInstanceAs (Decidable (∀ c, a c ≤ b c))

private def airRank (p : Pos) : Rank := fun c => (p.col c).top+1
private def addAir (p : Pos) (a : Nat) : Pos := ⟨p.h+2*a,p.col⟩

private theorem air_front (p : Pos) (st : ∀ c, Stack (p.col c)) (xs : List Rank)
    (bounded : ∀ z ∈ xs, Below z (airRank p)) (a : Nat) :
    series p (List.replicate a (airRank p) ++ xs) = addAir (series p xs) a := by
  have one (ys : List Rank) (ok : ∀ z ∈ ys, Below z (airRank p)) :
      series p (airRank p :: ys) = addAir (series p ys) 1 := by
    have eq : ys.map (imageRank (airRank p)) = ys := by
      calc
        _ = ys.map id := List.map_congr_left fun z hz => funext fun c => ite_eq_left (ok z hz c)
        _ = ys := by simp
    have cols : (stretch p (airRank p)).col = p.col :=
      funext fun c => air_cut_eq (st c).air
    rw [series_cons,eq]
    apply Pos.ext
    · change p.h+2+2*ys.length = p.h+2*ys.length+2*1
      omega
    · change (fun c => evalAxis ((stretch p (airRank p)).col c) _) = _
      rw [cols]
      rfl
  induction a with
  | zero => simp [addAir]
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,one,ih]
    · exact Pos.ext (by simp [addAir]; omega) rfl
    · intro z hz
      rcases List.mem_append.mp hz with hr | hr
      · rw [(List.mem_replicate.mp hr).2]
        exact fun _ => Nat.le_refl _
      · exact bounded z hr

private theorem coneStacks {p r} (h : Cone p r) (st : ∀ c, Stack (p.col c)) :
    ∀ c, Stack (r.col c) := by
  induction h with
  | base => exact st
  | step _ ok _ ih => exact ih (stack_stretch ok st)

private def chartValid (p : Rep) (xs : List Rank) : Prop :=
  (∀ (i : Fin xs.length) c, 2 ≤ xs[i] c ∧
    (xs[i] c ≤ (p.cols c).len ∨ xs[i] c = (p.cols c).len+2)) ∧
  ∀ i j : Fin xs.length, i.val ≤ j.val → Below xs[i] xs[j]

private def ranksSortedP : List Rank → Bool
  | [] => true
  | a :: tail => (tail.all fun b => allCols fun c => Nat.ble (a c) (b c)) && ranksSortedP tail

private theorem ranksSortedP_iff (xs : List Rank) :
    ranksSortedP xs = true ↔ xs.Pairwise Below := by
  induction xs with
  | nil => simp [ranksSortedP]
  | cons a xs ih => simp [ranksSortedP, List.pairwise_cons, ih, allCols_iff, Nat.ble_eq, Below]

private def chartValidP (p : Rep) (xs : List Rank) :=
  (xs.all fun z => allCols fun c =>
    let ht := (p.cols c).len
    Nat.ble 2 (z c) && (Nat.ble (z c) ht || Nat.beq (z c) (ht+2))) && ranksSortedP xs

private theorem chartValidP_iff (p : Rep) (xs : List Rank) : chartValidP p xs = true ↔ chartValid p xs := by
  simp only [chartValidP, chartValid, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, allCols_iff,
    Nat.ble_eq, Nat.beq_eq, ranksSortedP_iff, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨valid,ord⟩
    refine ⟨fun i => valid _ (List.getElem_mem ..),fun i j ij => ?_⟩
    rcases Nat.lt_or_eq_of_le ij with lt | eq
    · exact ord _ _ i.isLt j.isLt lt
    · have eq' := Fin.ext eq
      subst j
      exact fun _ => Nat.le_refl _
  · rintro ⟨valid,ord⟩
    refine ⟨fun a ha => ?_,fun i j hi hj ij => ord ⟨i,hi⟩ ⟨j,hj⟩ (Nat.le_of_lt ij)⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact valid i

private instance (p xs) : Decidable (chartValid p xs) :=
  decidable_of_iff (chartValidP p xs = true) (chartValidP_iff p xs)

private def makeFrame (p : Rep) (xs : List Rank) (hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h)
    (hc : chartValid p xs) : Encoding.Frame p.h xs.length where
  base := p.board
  fits := hb.2
  even := hb.1
  chain :=
    { shape := fun i =>
        { level := xs[i]
          valid := fun c => (hc.1 i c).2
          evenBlack := fun c => phase p.board c (xs[i] c) 0
          oddBlack := fun c => phase p.board c (xs[i] c) 1 }
      sorted := hc.2 }

private def rangeBits (lo hi : Nat) : Nat := if lo ≤ hi then lowBits hi ^^^ lowBits lo else 0

private theorem range_bit (lo hi y) :
    (rangeBits lo hi).testBit y = true ↔ lo ≤ y ∧ y < hi := by
  unfold rangeBits
  by_cases ord : lo ≤ hi <;> by_cases a : y < lo <;> by_cases b : y < hi <;>
    simp [ord,a,b,lowBits,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] <;> omega

private def chartInk {h k} (g : Encoding.Frame h k) (n : Nat → Nat) (c : Col) : Nat :=
  let old := unionBits (List.finRange (g.base.ht c)) fun i =>
    if g.base.stoneB c i then 2 ^ Encoding.rowOf g.chain n c i else 0
  let inserted := unionBits (List.finRange k) fun j =>
    let s := g.chain.shape j
    if s.level c ≤ g.base.ht c then
      let base := Encoding.gapBase g.chain c j
      let lo := base+2*sumPrefix n j.val
      let hi := base+2*sumPrefix n (j.val+1)
      rangeBits lo hi &&& maskRows (fun y => if y%2=1 then s.oddBlack c else s.evenBlack c) hi
    else 0
  old ||| inserted

private theorem chartInk_bit {h k} (g : Encoding.Frame h k) (n : Nat → Nat) (c y) :
    (chartInk g n c).testBit y = true ↔ Encoding.ink g.chain n c y := by
  have bitIf (P : Prop) [Decidable P] (m : Nat) :
      (if P then m else 0).testBit y = true ↔ P ∧ m.testBit y = true := by
    by_cases hp : P <;> simp [hp]
  simp only [chartInk,Nat.testBit_or,Bool.or_eq_true,union_bit,List.mem_finRange,true_and,
    bitIf,Nat.testBit_two_pow,decide_eq_true_eq,Nat.testBit_and,Bool.and_eq_true,
    mask_bit,range_bit,Encoding.ink]
  constructor
  · rintro (⟨i,col,eq⟩ | ⟨j,mat,⟨lo,hi⟩,_,bit⟩)
    · exact .inl ⟨i,col,eq.symm⟩
    · exact .inr ⟨j,mat,lo,hi,by by_cases odd : y%2=1 <;> simp_all⟩
  · rintro (⟨i,col,eq⟩ | ⟨j,mat,lo,hi,phase⟩)
    · exact .inl ⟨i,col,eq.symm⟩
    · exact .inr ⟨j,mat,⟨lo,hi⟩,hi,by rcases phase with ⟨e,z⟩ | ⟨e,z⟩ <;> simp [e,z]⟩

private def sliceBits (lo hi : Nat) := ones (hi-lo) <<< lo

private theorem sliceBits_bit (lo hi y : Nat) :
    (sliceBits lo hi).testBit y = true ↔ lo ≤ y ∧ y < hi := by
  simp only [sliceBits, ones_eq, lowBits, Nat.testBit_shiftLeft, Bool.and_eq_true,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

private theorem shifted_slice_bit (raw lo hi off y : Nat) :
    ((raw &&& sliceBits lo hi) <<< off).testBit y = true ↔
      ∃ x, lo ≤ x ∧ x < hi ∧ raw.testBit x = true ∧ y = x+off := by
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq,
    sliceBits_bit]
  constructor
  · rintro ⟨h,bit,lo',hi'⟩
    exact ⟨y-off,lo',hi',bit,by omega⟩
  · rintro ⟨x,lo',hi',bit,rfl⟩
    simpa using And.intro (Nat.le_add_left off x) (And.intro bit (And.intro lo' hi'))

/-- Copy each interval of original stones once at its stretched offset.
    Gaps are sorted, so only the part below the last cut remains to copy. -/
private def oldBands (raw : Nat) (level n : Nat → Nat) : Nat → Nat → Nat
  | 0, top => raw &&& ones top
  | j+1, top =>
    let lo := level j
    oldBands raw level n j (bif Nat.ble top lo then top else lo) |||
      ((raw &&& sliceBits lo top) <<< (2 * sumPrefix n (j+1)))

private theorem oldBands_bit (raw : Nat) (level n : Nat → Nat) (j top y : Nat)
    (sorted : ∀ a b, a ≤ b → b < j → level a ≤ level b) :
    (oldBands raw level n j top).testBit y = true ↔
      ∃ x, x < top ∧ raw.testBit x = true ∧ y = x + 2 * Encoding.weight level x n j := by
  induction j generalizing top y with
  | zero =>
    simp only [oldBands, ones_eq, lowBits, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Encoding.weight, Nat.mul_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨y,h.2,h.1,rfl⟩, fun ⟨_,cap,bit,rfl⟩ => ⟨bit,cap⟩⟩
  | succ j ih =>
    have cut : (bif Nat.ble top (level j) then top else level j) = min top (level j) := by
      rw [ble_dec, bif_dec]; rfl
    have prev := ih (min top (level j)) y (fun a b ab bj => sorted a b ab (by omega))
    have allWeight (x) (hx : level j ≤ x) :
        Encoding.weight level x n (j+1) = sumPrefix n (j+1) :=
      Encoding.weight_all _ _ _ _ fun i hi => Nat.le_trans (sorted i j (by omega) (by omega)) hx
    simp only [oldBands, cut, Nat.testBit_or, Bool.or_eq_true, prev, shifted_slice_bit, Nat.lt_min]
    constructor
    · rintro (⟨x,⟨cap,before⟩,bit,eq⟩ | ⟨x,after,cap,bit,eq⟩)
      · exact ⟨x,cap,bit,by simpa [Encoding.weight,Nat.not_le_of_lt before] using eq⟩
      · exact ⟨x,cap,bit,by rwa [allWeight x after]⟩
    · rintro ⟨x,cap,bit,eq⟩
      by_cases after : level j ≤ x
      · exact .inr ⟨x,after,cap,bit,by rwa [allWeight x after] at eq⟩
      · exact .inl ⟨x,⟨cap,by omega⟩,bit,by simpa [Encoding.weight,after] using eq⟩

private def parityBits (hi : Nat) (even odd : Bool) :=
  let ev := stripes ((hi+1)/2)
  (bif even then ev else 0) ||| (bif odd then ev <<< 1 else 0)

private theorem parityBits_bit {hi y : Nat} (lt : y < hi) (even odd : Bool) :
    (parityBits hi even odd).testBit y = true ↔
      (y%2=1 ∧ odd=true) ∨ (y%2≠1 ∧ even=true) := by
  cases even <;> cases odd <;>
    simp [parityBits, stripes_eq, Nat.testBit_shiftLeft, altBits_bit, Nat.testBit_or] <;> omega

private def phaseBit (raw cut parity : Nat) :=
  bit raw (bif Nat.beq (parity%2) (cut%2) then cut-2 else cut-1)

private theorem phaseBit_eq (p : Rep) (c : Col) (l q : Nat) :
    phaseBit (p.cols c).black l q = phase p.board c l q := by
  simp only [phaseBit, beq_dec, bif_dec, bit_eq, phase, Rep.board]
  split <;> rfl

private def insertedBands (ht raw : Nat) (level n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let l := level j
    insertedBands ht raw level n j ||| (bif Nat.ble l ht then
      let lo := l + 2 * sumPrefix n j
      let hi := lo + 2 * n j
      sliceBits lo hi &&& parityBits hi (phaseBit raw l 0) (phaseBit raw l 1)
    else 0)

private theorem insertedBands_bit (ht raw : Nat) (level n : Nat → Nat) (k y : Nat) :
    (insertedBands ht raw level n k).testBit y = true ↔ ∃ j < k,
      level j ≤ ht ∧ level j + 2*sumPrefix n j ≤ y ∧ y < level j + 2*sumPrefix n (j+1) ∧
      ((y%2=1 ∧ phaseBit raw (level j) 1=true) ∨
       (y%2≠1 ∧ phaseBit raw (level j) 0=true)) := by
  induction k with
  | zero => simp [insertedBands]
  | succ k ih =>
    have step := fun (P : Nat → Prop) =>
      (show (∃ j < k+1, P j) ↔ (∃ j < k, P j) ∨ P k by
        constructor
        · rintro ⟨j,h,hj⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
          · exact .inl ⟨j,lt,hj⟩
          · exact .inr hj
        · rintro (⟨j,h,hj⟩ | hk)
          · exact ⟨j,by omega,hj⟩
          · exact ⟨k,by omega,hk⟩)
    rw [step, insertedBands, Nat.testBit_or, Bool.or_eq_true, ih]
    apply or_congr_right
    rw [ble_dec, bif_dec]
    by_cases mat : level k ≤ ht
    · simp only [mat, ite_true, true_and, Nat.testBit_and, Bool.and_eq_true, sliceBits_bit,
        sumPrefix, Nat.mul_add, ← Nat.add_assoc]
      constructor
      · rintro ⟨⟨lo,hi⟩,p⟩
        exact ⟨lo,hi,(parityBits_bit hi ..).mp p⟩
      · rintro ⟨lo,hi,p⟩
        exact ⟨⟨lo,hi⟩,(parityBits_bit hi ..).mpr p⟩
    · simp [mat]

private def chartInkP (p : Rep) (marks : List Rank) (n : Nat → Nat) (c : Col) :=
  let col := p.cols c
  let level := fun j => (marks.getD j (fun _ => col.len+2)) c
  oldBands col.black level n marks.length col.len |||
    insertedBands col.len col.black level n marks.length

private theorem chartInkP_eq (p : Rep) (marks : List Rank) (hb hc) (n : Nat → Nat) :
    chartInkP p marks n = chartInk (makeFrame p marks hb hc) n := by
  let g := makeFrame p marks hb hc
  funext c
  have level : (fun j => (marks.getD j (fun _ => (p.cols c).len+2)) c) =
      Encoding.levelAt g.chain c := by
    funext j
    by_cases hj : j < marks.length <;> simp [Encoding.levelAt,g,makeFrame,hj,List.getD,Rep.board]
  apply Nat.eq_of_testBit_eq
  intro y
  rw [Bool.eq_iff_iff, chartInk_bit]
  simp only [chartInkP, level, Nat.testBit_or, Bool.or_eq_true,
    oldBands_bit _ _ _ _ _ _ (fun a b ab bk => Encoding.levelAt_mono g.chain c ab bk),
    insertedBands_bit]
  apply or_congr
  · constructor
    · rintro ⟨i,hi,bit,eq⟩
      exact ⟨⟨i,hi⟩,bit,eq⟩
    · rintro ⟨i,bit,eq⟩
      exact ⟨i.val,i.isLt,bit,eq⟩
  · constructor
    · rintro ⟨j,hj,mat,lo,hi,ph⟩
      simp only [Encoding.levelAt, dite_eq_left hj, g, makeFrame, phaseBit_eq] at mat lo hi ph
      refine ⟨⟨j,hj⟩,mat,?_,?_,?_⟩
      · simpa only [Encoding.gapBase, makeFrame, Rep.board, Nat.min_eq_left mat] using lo
      · simpa only [Encoding.gapBase, makeFrame, Rep.board, Nat.min_eq_left mat] using hi
      · exact ph
    · rintro ⟨j,mat,lo,hi,ph⟩
      refine ⟨j.val,j.isLt,?_⟩
      simp only [Encoding.levelAt, dite_eq_left j.isLt]
      refine ⟨mat,?_,?_,?_⟩
      · simpa [Encoding.gapBase, Nat.min_eq_left mat] using lo
      · simpa [Encoding.gapBase, Nat.min_eq_left mat] using hi
      · simpa only [phaseBit_eq, g, makeFrame] using ph

private def finiteBoard {h k} (g : Encoding.Frame h k) (n : Nat → Nat) : Board6 :=
  let ink := Vector.ofFn (chartInk g n)
  let heights := Vector.ofFn (fun c => Encoding.rowOf g.chain n c (g.base.ht c))
  ⟨heights.get,fun c y => (ink.get c).testBit y⟩

private theorem finiteBoard_eq {h k} (g : Encoding.Frame h k) (n : Nat → Nat) :
    finiteBoard g n = g.board n := by
  refine Board6.mk.injEq .. |>.mpr ⟨funext fun c => vector_val _ c,
    funext fun c => funext fun y => Bool.eq_iff_iff.mpr ?_⟩
  change ((Vector.ofFn (chartInk g n)).get c).testBit y = true ↔ (g.board n).stoneB c y = true
  rw [vector_val,chartInk_bit,Encoding.board_ink]

private theorem finiteBoard_packed {h k} (g : Encoding.Frame h k) (n : Nat → Nat) :
    finiteBoard g n = ⟨fun c => Encoding.rowOf g.chain n c (g.base.ht c),
      fun c y => (chartInk g n c).testBit y⟩ := by
  unfold finiteBoard
  refine Board6.mk.injEq .. |>.mpr ⟨funext fun c => vector_val _ c, funext fun c => funext fun y => ?_⟩
  simp only [vector_val]

/-- Fixed matching, search pool, or indexed box witnesses. A cell also
    supplies the expanded packed board. Coordinate zero is the least
    significant mixed-radix digit. -/
inductive MatchBook where
  | uniform (m : Partners)
  | pool (ms : List Partners)
  | grid (ms : Array Partners)
  | cells (entries : Array (Rep × Partners))

private def MatchBook.atIndex : MatchBook → Nat → List Partners
  | .uniform m, _ => [m]
  | .pool ms, _ => ms
  | .grid ms, i => ms[i]?.toList
  | .cells es, i => (es[i]?.map Prod.snd).toList

private def boxIndex (base : Nat) (v : Fin k → Fin base) : Nat :=
  (List.ofFn v).foldr (fun d rest => d.val + base*rest) 0

/- Stream the product. The checker can stop at the first failing coordinate
   without constructing the list of all (K+1)^k vectors. -/
private def allVectors {α : Type} (digits : List α) : (k : Nat) → ((Fin k → α) → Bool) → Bool
  | 0, f => f Fin.elim0
  | k+1, f => digits.all fun d => allVectors digits k fun v => f (Fin.cases d v)

private theorem allVectors_ok {α} {digits : List α} (cover : ∀ d, d ∈ digits)
    {k} {f : (Fin k → α) → Bool} (ok : allVectors digits k f = true) :
    ∀ v, f v = true := by
  induction k with
  | zero =>
    intro v
    have eq : v = Fin.elim0 := funext (fun i => i.elim0)
    rwa [eq]
  | succ k ih =>
    intro v
    have hh := ih (List.all_eq_true.mp ok (v 0) (cover _)) (fun i => v i.succ)
    have eq : (Fin.cases (v 0) (fun i => v i.succ)) = v :=
      funext (Fin.cases rfl fun _ => rfl)
    change f _ = true at hh
    rwa [eq] at hh

/-- Vectors `v : Fin k → Nat` with `v i ≤ bnd (off + i)`, coordinate `off`
    outermost, the leading coordinates fixed by `pre`. A digit out of range gives a
    vacuous slice; the split lemma below only asks for digits in range. -/
private def tightVectors (bnd : Nat → Nat) : (k : Nat) → (off : Nat) → List Nat →
    ((Fin k → Nat) → Bool) → Bool
  | 0, _, _, f => f Fin.elim0
  | k+1, off, [], f => (List.range (bnd off + 1)).all fun d =>
      tightVectors bnd k (off+1) [] fun v => f (Fin.cases d v)
  | k+1, off, d :: pre, f =>
      if d ≤ bnd off then tightVectors bnd k (off+1) pre (fun v => f (Fin.cases d v)) else true

private theorem tightVectors_ok {bnd : Nat → Nat} {k off : Nat} {f : (Fin k → Nat) → Bool}
    (ok : tightVectors bnd k off [] f = true) :
    ∀ v : Fin k → Nat, (∀ i : Fin k, v i ≤ bnd (off + i.val)) → f v = true := by
  induction k generalizing off with
  | zero =>
    intro v _
    have eq : v = Fin.elim0 := funext (fun i => i.elim0)
    rw [eq]
    exact ok
  | succ k ih =>
    intro v hv
    simp only [tightVectors] at ok
    have first := List.all_eq_true.mp ok (v 0) (List.mem_range.mpr (by have := hv 0; simp at this; omega))
    have rest := ih first (fun i => v i.succ) (fun i => by
      have := hv i.succ
      simp only [Fin.val_succ] at this
      rwa [show off + (i.val + 1) = off + 1 + i.val by omega] at this)
    have eq : (Fin.cases (v 0) (fun i => v i.succ) : Fin (k+1) → Nat) = v :=
      funext (Fin.cases rfl (fun _ => rfl))
    rwa [eq] at rest


/-- One proof per digit, in the shape of a right-nested conjunction. -/
def SlicesOK (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | d :: ds => P d ∧ SlicesOK P ds

theorem SlicesOK.get {P : Nat → Prop} {ds : List Nat} (ok : SlicesOK P ds) {d : Nat}
    (mem : d ∈ ds) : P d := by
  induction ds with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok.1
    · exact ih ok.2 m

theorem SlicesOK.imp {P Q : Nat → Prop} (h : ∀ d, P d → Q d) :
    ∀ {ds : List Nat}, SlicesOK P ds → SlicesOK Q ds
  | [], _ => trivial
  | _ :: _, ⟨a, b⟩ => ⟨h _ a, SlicesOK.imp h b⟩

/-- A slice holds once every one-digit extension holds. -/
private theorem tightVectors_split {bnd : Nat → Nat} {k off : Nat} {f : (Fin k → Nat) → Bool}
    {pre : List Nat} (short : pre.length < k)
    (parts : SlicesOK (fun d => tightVectors bnd k off (pre ++ [d]) f = true)
      (List.range (bnd (off + pre.length) + 1))) :
    tightVectors bnd k off pre f = true := by
  induction pre generalizing k off with
  | nil =>
    cases k with
    | zero => simp at short
    | succ k =>
      simp only [tightVectors]
      apply List.all_eq_true.mpr
      intro d hd
      have one := parts.get (by simpa using hd)
      have le : d ≤ bnd off := by have := List.mem_range.mp hd; omega
      simpa only [List.nil_append, tightVectors, le, ↓reduceIte] using one
  | cons p ps ih =>
    cases k with
    | zero => simp at short
    | succ k =>
      simp only [tightVectors]
      by_cases hp : p ≤ bnd off
      · simp only [hp, ↓reduceIte]
        apply ih (by simp only [List.length_cons] at short; omega)
        have e : off + (p :: ps).length = off + 1 + ps.length := by simp; omega
        rw [e] at parts
        apply SlicesOK.imp _ parts
        intro d hd
        simpa only [List.cons_append, tightVectors, hp, ↓reduceIte] using hd
      · simp only [hp, ↓reduceIte]


/-- A literal boxed board is checked once against the six expanded column
    masks. Subsequent window checks can use those literals throughout. -/
private def boxEntryAt (height : Nat) (ht ink : Col → Nat) (book : MatchBook) (idx : Nat) : Bool :=
  match book with
  | .cells entries => entries[idx]?.any fun (p,m) =>
    (Nat.beq p.h height && allCols fun c =>
      Nat.beq (p.cols c).len (ht c) && Nat.beq (p.cols c).black (ink c)) &&
        matchingCheckP p.h (fun c => (p.cols c).len) (fun c => (p.cols c).black) m
  | other => (other.atIndex idx).any (matchingCheckP height ht ink)

private def boxEntry {h k} (g : Encoding.Frame h k) (n : Nat → Nat) (book : MatchBook) (idx : Nat) :=
  boxEntryAt (Encoding.ceiling h k n 0) (fun c => Encoding.rowOf g.chain n c (g.base.ht c))
    (chartInk g n) book idx

private theorem boxEntry_ok {h k} {g : Encoding.Frame h k} {n book idx}
    (ok : boxEntry g n book idx = true) : Encoding.Possible g n 0 := by
  cases book with
  | cells es =>
    obtain ⟨⟨p,m⟩,_,ok⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨eq,pass⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Bool.and_eq_true, Nat.beq_eq, allCols_iff] at eq
    obtain ⟨hh,cols⟩ := eq
    have board : p.board = finiteBoard g n := by
      refine Board6.mk.injEq .. |>.mpr ⟨funext fun c => ?_,funext fun c => funext fun y => ?_⟩
      · exact (cols c).1.trans (vector_val (fun d => Encoding.rowOf g.chain n d (g.base.ht d)) c).symm
      · change (p.cols c).black.testBit y = ((Vector.ofFn (chartInk g n)).get c).testBit y
        rw [(cols c).2,vector_val]
    have pl : ∃ M : CrossPairing p.board, PairLeafProp p.h p.board M := matchingP_ok pass
    rwa [hh,board,finiteBoard_eq] at pl
  | _ =>
    obtain ⟨m,_,pass⟩ := List.any_eq_true.mp ok
    have pl := matchingP_ok pass
    rw [← finiteBoard_packed] at pl
    rwa [finiteBoard_eq] at pl

/-- Mixed-radix index of a boxed vector, coordinate zero least significant. -/
private def boxIndexT {h k} (g : Encoding.Frame h k) (v : Fin k → Nat) : Nat :=
  (List.finRange k).foldr (fun i rest => v i + (tightK g i.val + 1) * rest) 0

/-- The box of `TightClipping`: coordinate `r` runs over `[0, tightK g r]`. -/
private def boxCheck {h k} (g : Encoding.Frame h k) (book : MatchBook) : Bool :=
  tightVectors (tightK g) k 0 [] fun v => boxEntry g (Encoding.pad v) book (boxIndexT g v)

private theorem box_zero {h k} {g : Encoding.Frame h k} {book}
    (ok : boxCheck g book = true) (v : Fin k → Nat) (hv : ∀ i : Fin k, v i ≤ tightK g i.val) :
    Encoding.Possible g (Encoding.pad v) 0 :=
  boxEntry_ok (tightVectors_ok ok v (fun i => by simpa using hv i))

/-- The box restricted to vectors whose leading coordinates are `pre`. -/
private def boxSlice {h k} (g : Encoding.Frame h k) (book : MatchBook) (pre : List Nat) : Bool :=
  tightVectors (tightK g) k 0 pre fun v => boxEntry g (Encoding.pad v) book (boxIndexT g v)

private theorem boxCheck_eq_slice {h k} (g : Encoding.Frame h k) (book : MatchBook) :
    boxCheck g book = boxSlice g book [] := rfl

private def foldCols (f : Nat → Col → Nat) (z : Nat) :=
  f (f (f (f (f (f z 0) 1) 2) 3) 4) 5

private theorem foldCols_eq (f : Nat → Col → Nat) (z : Nat) :
    foldCols f z = (Encoding.fins 6).xs.foldl f z := rfl

private def mn (x y : Nat) := bif Nat.ble x y then x else y

private def tightKP {h k} (g : Encoding.Frame h k) (r : Nat) :=
  if hr : r < k then
    let level := (g.chain.shape ⟨r,hr⟩).level
    let hi := foldCols (fun acc c => mx acc (mn (level c) (g.base.ht c + g.base.ht c%2))) 0
    let lo := foldCols (fun acc c => mn acc (bif Nat.ble (level c) (g.base.ht c) then level c else h)) h
    (hi-lo+11)/2
  else 5

private theorem tightKP_eq {h k} (g : Encoding.Frame h k) (r : Nat) : tightKP g r = tightK g r := by
  unfold tightKP tightK upperAt lowerAt
  by_cases hr : r < k
  · simp only [hr, dite_true, foldCols_eq, TightClipping.upperCol, TightClipping.lowerCol, mx, mn, ble_dec, bif_dec,
      ← Nat.max_def, ← Nat.min_def]
  · simp only [hr, dite_false, TightClipping.upperCol, TightClipping.lowerCol]
    change 5 = (max (max (max (max (max (max 0 0) 0) 0) 0) 0) 0 -
      min (min (min (min (min (min h h) h) h) h) h) h + 11)/2
    simp

/-- Use the original packed column directly when expanding a chart. -/
private def packedBoxSlice (p : Rep) (marks : List Rank) (hb hc) (book : MatchBook) (pre : List Nat) :=
  let g := makeFrame p marks hb hc
  tightVectors (tightKP g) marks.length 0 pre fun v =>
    let n := Encoding.pad v
    let index := (List.finRange marks.length).foldr (fun i rest => v i + (tightKP g i.val+1)*rest) 0
    boxEntryAt (Encoding.ceiling p.h marks.length n 0)
      (fun c => Encoding.rowOf g.chain n c (p.cols c).len) (chartInkP p marks n) book index

private theorem packedBoxSlice_eq (p : Rep) (marks : List Rank) (hb hc) (book : MatchBook) (pre : List Nat) :
    packedBoxSlice p marks hb hc book pre = boxSlice (makeFrame p marks hb hc) book pre := by
  simp only [packedBoxSlice, boxSlice, boxEntry, boxIndexT, funext (tightKP_eq _), tightKP_eq, chartInkP_eq p marks hb hc]
  rfl

/-- `TightClipping.possible_of_zero_box_tight` lifts the zero-air box to every
    vector and every air height. -/
private theorem checked_frame {h k} (g : Encoding.Frame h k) {book}
    (pass : boxCheck g book = true) (v : Fin k → Nat) (air : Nat)
    (room : 0<air → ∀ c, g.base.ht c+2 ≤ h) :
    Encoding.Possible g (Encoding.pad v) air :=
  possible_of_zero_box_tight g (fun w hw => box_zero pass w hw) v air room


private abbrev LeafResult (r : Pos) :=
  ∃ M : CrossPairing (posToBoard6 r), PairLeafProp r.h (posToBoard6 r) M

private def Comparable (xs : List Rank) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, Below a b ∨ Below b a

private theorem chain_comparable {xs : List Rank} (hc : SW.Chain xs) : Comparable xs := by
  induction xs with
  | nil => simp [Comparable]
  | cons a as ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hxs
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl fun _ => Nat.le_refl _
      · exact .inl (hc.1 y hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inr (hc.1 x hxs)
      · exact ih hc.2 x hxs y hy

/-- At a fork, neither branch needs to cover both incomparable ranks.
    A chart lists ranks in increasing componentwise order. Every subchain,
    including the empty one, is covered by allowing zero multiplicities. -/
inductive LeafCert where
  | point (book : MatchBook)
  | chart (marks : List Rank) (book : MatchBook)
  | fork (a b : Rank) (withoutA withoutB : LeafCert)

private def repFitsDec (p : Rep) : Decidable (p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h) :=
  decidable_of_iff (fitsP p.h (fun c => (p.cols c).len) = true)
    (by rw [fitsP_eq, decide_eq_true_iff])

private def coversRanks (marks candidates : List Rank) :=
  candidates.all fun z => marks.any fun a => allCols fun c => Nat.beq (a c) (z c)

private theorem coversRanks_iff (marks candidates : List Rank) :
    coversRanks marks candidates = true ↔ ∀ z ∈ candidates, z ∈ marks := by
  simp only [coversRanks, List.all_eq_true, List.any_eq_true, allCols_iff, Nat.beq_eq,
    ← funext_iff]
  simp

private def checkCharts (p : Rep) (hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h)
    (candidates : List Rank) : LeafCert → Bool
  | .point book => candidates.isEmpty && (book.atIndex 0).any (pointCheckP p)
  | .chart marks book =>
    coversRanks marks candidates &&
      (if hc : chartValid p marks then packedBoxSlice p marks hb hc book [] else false)
  | .fork a b l r => !decide (Below a b ∨ Below b a) &&
      checkCharts p hb (candidates.filter (· != a)) l &&
      checkCharts p hb (candidates.filter (· != b)) r

private def chartLeafCheck (p : Rep) (cert : LeafCert) : Bool :=
  letI := repFitsDec p
  if hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h then
    checkCharts p hb ((allowedRanksP p).filter (· != airRank p.pos)) cert
  else false

private def windowWhiteMask (p : Rep) (c : Col) : Nat :=
  let s := masksAtP p.h (p.cols c).len (p.cols c).black
  s.white ||| s.upper

private theorem windowWhiteMask_bit (p : Rep) (he : p.h%2 = 0)
    (cap : ∀ c, (p.cols c).len ≤ p.h) (c : Col) (y : Nat) :
    (windowWhiteMask p c).testBit y = (decide (y<p.h) && WindowCone.whiteAt (p.pos.col c) (y+1)) := by
  have ht : (posToBoard6 p.pos).ht = p.board.ht := funext fun _ => Nat.add_sub_cancel _ _
  have fit (j : Col) : (posToBoard6 p.pos).ht j ≤ p.pos.h := by rw [ht]; exact cap j
  have phys : (y < p.h ∧ WindowCone.whiteAt (p.pos.col c) (y+1) = true) ↔
      isWhiteStone (posToBoard6 p.pos) c y ∨ isUpperVert p.h (posToBoard6 p.pos) c y :=
    (WindowCone.colors (p := p.pos) (Complete.board6ToPos_stacks _ _) he fit c y).1
  have eq : masksAtP p.h (p.cols c).len (p.cols c).black = (masks p.h p.board).get c :=
    (masksAtP_eq p.h (fun j => (p.cols j).len) (fun j => (p.cols j).black) c).trans
      (congrArg (fun v : Vector Masks 6 => v.get c) (masksP_eq p.h _ _))
  obtain ⟨_,white,_,upper,_⟩ := mask_specs p.h p.board c y
  apply Bool.eq_iff_iff.mpr
  rw [windowWhiteMask, eq, Nat.testBit_or, Bool.or_eq_true, white, upper,
    Bool.and_eq_true, decide_eq_true_eq, phys]
  simp only [isWhiteStone, isUpperVert, ht]
  change (_ ∧ _ ∨ _) ↔ (_ ∧ (posToBoard6 (board6ToPos p.h p.board)).stoneB c y = false ∨ _)
  rw [Complete.board6_roundtrip_stoneB]
  by_cases b : y < p.board.ht c <;> simp [b]

private def windowFour (p : Rep) (x : Bool) : Bool :=
  leafFour fun c => bif x then windowWhiteMask p c else ones p.h ^^^ windowWhiteMask p c

private theorem windowFour_spec (p : Rep) (he : p.h%2 = 0)
    (cap : ∀ c, (p.cols c).len ≤ p.h) (x : Bool) :
    windowFour p x = true ↔ WindowCone.FourIn p.pos x := by
  rw [windowFour, leafFour_eq, maskFour_spec, WindowCone.FourIn]
  apply Iff.of_eq
  apply congrArg hasFourProp
  funext c y
  apply propext
  cases x <;> simp only [Bool.cond_false, Bool.cond_true, Nat.testBit_xor, ones_eq,
    lowBits, Nat.testBit_two_pow_sub_one, windowWhiteMask_bit p he cap, pos_h]
  all_goals by_cases h : y < p.h <;> cases WindowCone.whiteAt (p.pos.col c) (y+1) <;> simp [h]

private def windowCheck (p : Rep) (m : Partners) : Bool :=
  fitsP p.h (fun c => (p.cols c).len) && legalP (fun c => (p.cols c).len) m &&
    !windowFour p false && windowFour p true

/-- A matching hint can be read without changing the chart paths used by
previously generated slice proofs. Its legality is checked on the root board. -/
def LeafCert.windowPartner? : LeafCert → Option Partners
  | .point (.uniform m) | .chart _ (.uniform m) => some m
  | .fork _ _ left _ => left.windowPartner?
  | _ => none

private def windowWitness (p : Rep) (cert : LeafCert) : Bool :=
  cert.windowPartner?.any (windowCheck p)

def leafCheck (p : Rep) (cert : LeafCert) : Bool :=
  windowWitness p cert || chartLeafCheck p cert

private theorem charts_ok {p : Rep} {hb candidates cert} (ok : checkCharts p hb candidates cert = true)
    (xs : List Rank) (comp : Comparable xs) (okXs : ∀ z ∈ xs, Allowed p.pos z)
    (covered : ∀ z ∈ xs, z ∈ candidates) (air : Nat)
    (room : 0<air → ∀ c, (p.cols c).len+2 ≤ p.h) : LeafResult (addAir (series p.pos xs) air) := by
  induction cert generalizing candidates with
  | point book =>
    obtain ⟨empty,check⟩ := Bool.and_eq_true_iff.mp ok
    have emp := List.isEmpty_iff.mp empty
    have ex : xs=[] := List.eq_nil_iff_forall_not_mem.mpr fun a h => by simpa [emp] using covered a h
    obtain ⟨m,_,pass⟩ := List.any_eq_true.mp check
    obtain ⟨M,base⟩ := matching_ok ((pointCheckP_eq p m).symm.trans pass)
    rw [ex,series_nil]
    refine ⟨M,?_⟩
    change PairLeafProp (p.h+2*air) (posToBoard6 p.pos) M
    cases air with
    | zero => simpa using base
    | succ a =>
      have hr := room (by omega)
      have step (n : Nat) : PairLeafProp (p.h+2*n) (posToBoard6 p.pos) M := by
        induction n with
        | zero => simpa using base
        | succ n ih =>
          rw [show p.h+2*(n+1)=p.h+2*n+2 by omega]
          apply air_monotonicity _ ih
          intro c
          have := hr c
          change (p.cols c).len+1-1+2 ≤ _
          omega
      exact step _
  | chart marks book =>
    obtain ⟨sub,run⟩ := Bool.and_eq_true_iff.mp ok
    change (if hc : chartValid p marks then packedBoxSlice p marks hb hc book [] else false) = true at run
    split at run
    next hc =>
      let g := makeFrame p marks hb hc
      obtain ⟨v,perm⟩ := chart_multiplicities (f := levels g) (k := marks.length) (xs := xs) (by
        intro z hz
        obtain ⟨i,eq⟩ := List.mem_iff_get.mp ((coversRanks_iff ..).mp sub z (covered z hz))
        refine ⟨i,?_⟩
        rw [← eq]
        funext c
        simp [levels,Encoding.levelAt,i.isLt,g,makeFrame])
      let n := Encoding.pad v
      have eq := series_profiles (xs := xs) (ys := expand (levels g) n marks.length) p.pos
        (fun c => perm.map (fun (a : Rank) => a c))
      have physical := cone_series.mpr ⟨xs,okXs,rfl⟩
      have st := coneStacks physical (Complete.board6ToPos_stacks p.h p.board)
      rw [eq] at st ⊢
      have bridge := frame_series g n (fun j c => (hc.1 j c).1) (fun _ _ => rfl) (fun _ _ => rfl) st
      have height : (addAir (series p.pos (expand (levels g) n marks.length)) air).h =
          Encoding.ceiling p.h marks.length n air := by
        change p.h+2*(expand (levels g) n marks.length).length+2*air = _
        rw [expand_length]; rfl
      change posToBoard6 (series p.pos (expand (levels g) n marks.length)) = g.board n at bridge
      unfold LeafResult
      change ∃ M : CrossPairing (posToBoard6 (series p.pos (expand (levels g) n marks.length))),
        PairLeafProp _ _ M
      rw [bridge,height]
      exact checked_frame g ((boxCheck_eq_slice g book).trans ((packedBoxSlice_eq ..).symm.trans run)) v air room
    next => contradiction
  | fork a b left right il ir =>
    obtain ⟨⟨inc,hl⟩,hr⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    have no : ¬ (Below a b ∨ Below b a) := by simpa using inc
    by_cases ha : a ∈ xs
    · exact ir hr fun z hz => List.mem_filter.mpr ⟨covered z hz,bne_iff_ne.mpr fun e =>
        no (comp a ha b (e ▸ hz))⟩
    · exact il hl fun z hz => List.mem_filter.mpr ⟨covered z hz,bne_iff_ne.mpr fun e => ha (e ▸ hz)⟩

private theorem chartLeafCheck_sound {p cert} (ok : chartLeafCheck p cert = true) {r} (path : Cone p.pos r) :
    LeafResult r := by
  unfold chartLeafCheck at ok
  split at ok
  next hb =>
    rw [allowedRanksP_eq] at ok
    obtain ⟨xs,chain,allowed,rfl⟩ := sorted_cone path
    let air := airRank p.pos
    let a := xs.filter (fun z => decide (z=air))
    let stones := xs.filter (fun z => !decide (z=air))
    have perm : (a ++ stones).Perm xs := List.filter_append_perm _ _
    have dup : a = List.replicate a.length air := List.eq_replicate_iff.mpr
      ⟨rfl,fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2⟩
    have actual := series_profiles (xs := a ++ stones) (ys := xs) p.pos
      (fun c => perm.map (fun (z : Rank) => z c))
    have cover (z) (hz : z ∈ stones) := (List.mem_filter.mp hz).1
    have bound (z) (hz : z ∈ stones) : Below z (airRank p.pos) := by
      obtain ⟨u,b⟩ := allowed z (cover _ hz)
      intro c
      rcases supported_of_band (b.band c) with h | h <;> unfold airRank <;> omega
    rw [← actual,dup,air_front p.pos (Complete.board6ToPos_stacks _ _) stones bound]
    apply charts_ok ok stones (fun z hz v hv => chain_comparable chain z (cover _ hz) v (cover _ hv))
      (fun z hz => allowed z (cover _ hz))
    · intro z hz
      exact List.mem_filter.mpr ⟨mem_allowedRanks.mpr (allowed z (cover _ hz)),
        by simpa [air] using (List.mem_filter.mp hz).2⟩
    · intro pos c
      obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp pos
      have hz' := List.mem_filter.mp hz
      have ez : z=air := of_decide_eq_true hz'.2
      obtain ⟨u,b⟩ := allowed air (ez ▸ hz'.1)
      have wide := width b c
      have cap := (b.band c).2.2.1
      change (p.cols c).len+1+1+4 ≤ u c at wide
      change u c ≤ p.h+1 at cap
      omega
  next => contradiction



theorem leafCheck_sound {p cert} (ok : leafCheck p cert = true) {r} (path : Cone p.pos r) :
    LeafResult r := by
  rcases Bool.or_eq_true_iff.mp ok with quick | old
  · obtain ⟨m,_,pass⟩ := (Option.any_eq_true _ _).mp quick
    simp only [windowCheck, Bool.and_eq_true, Bool.not_eq_true', fitsP_eq, decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨he,hc⟩,hm⟩,hb⟩,hw⟩ := pass
    have ht (c : Col) : (posToBoard6 p.pos).ht c = (p.cols c).len := Nat.add_sub_cancel _ _
    apply WindowCone.sound path (Complete.board6ToPos_stacks _ _) he (fun c => by rw [ht, pos_h]; exact hc c)
    · apply (legalP_iff _ _).mp
      rwa [funext ht]
    · exact (windowFour_spec p he hc true).mp hw
    · intro h
      exact Bool.noConfusion (hb.symm.trans ((windowFour_spec p he hc false).mpr h))
  · exact chartLeafCheck_sound old path

/-- A material chart split into independently checked slices of its box. -/
private def chartSlice (p : Rep) (cert : LeafCert) (pre : List Nat) : Bool :=
  letI := repFitsDec p
  match cert with
  | .chart marks book =>
    if hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h then
      if hc : chartValid p marks then packedBoxSlice p marks hb hc book pre else false
    else false
  | _ => false

/-- Everything a chart leaf checks outside its box. -/
private def chartRest (p : Rep) (cert : LeafCert) : Bool :=
  match cert with
  | .chart marks _ =>
    fitsP p.h (fun c => (p.cols c).len) &&
      coversRanks marks ((allowedRanksP p).filter (· != airRank p.pos))
  | _ => false

private def chartDepth : LeafCert → Nat
  | .chart marks _ => marks.length
  | _ => 0

/-- Digit range of coordinate `j` of a chart leaf (1 when the chart is invalid,
    so that the split lemma still sees the failing slice). -/
private def chartBase (p : Rep) (cert : LeafCert) (j : Nat) : Nat :=
  letI := repFitsDec p
  match cert with
  | .chart marks _ =>
    if hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h then
      if hc : chartValid p marks then tightKP (makeFrame p marks hb hc) j + 1 else 1
    else 1
  | _ => 1

private theorem chartSlice_split {p : Rep} {cert : LeafCert} {pre : List Nat}
    (short : pre.length < chartDepth cert)
    (parts : SlicesOK (fun d => chartSlice p cert (pre ++ [d]) = true)
      (List.range (chartBase p cert pre.length))) :
    chartSlice p cert pre = true := by
  cases cert with
  | chart marks book =>
    simp only [chartDepth] at short
    by_cases hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h
    · by_cases hc : chartValid p marks
      · simp only [chartSlice, chartBase, packedBoxSlice_eq, boxSlice, tightKP_eq, hb, hc, ↓reduceDIte] at parts ⊢
        exact tightVectors_split short (by simpa using parts)
      · have zero := parts.get (d := 0) (by simp [chartBase, hb, hc])
        simp [chartSlice, hb, hc] at zero
    · have zero := parts.get (d := 0) (by simp [chartBase, hb])
      simp [chartSlice, hb] at zero
  | point _ => simp [chartDepth] at short
  | fork _ _ _ _ => simp [chartDepth] at short

private theorem leafCheck_of_slices {p : Rep} {cert : LeafCert} (rest : chartRest p cert = true)
    (box : chartSlice p cert [] = true) : leafCheck p cert = true := by
  apply Bool.or_eq_true_iff.mpr (Or.inr ?_)
  cases cert with
  | chart marks book =>
    simp only [chartRest, fitsP_eq, Bool.and_eq_true, decide_eq_true_eq] at rest
    obtain ⟨hb, cover⟩ := rest
    by_cases hc : chartValid p marks
    · simp only [chartSlice, hb, hc, ↓reduceDIte] at box
      unfold chartLeafCheck
      rw [dite_eq_left hb]
      unfold checkCharts
      rw [dite_eq_left hc]
      apply Bool.and_eq_true_iff.mpr
      exact ⟨cover, box⟩
    · simp [chartSlice, hb, hc] at box
  | point _ => simp [chartRest] at rest
  | fork _ _ _ _ => simp [chartRest] at rest

/- Forked leaf sub-proof helpers: descend a `LeafCert.fork` tree along a `Bool` path,
   slicing any large child `.chart` into independent boxed subsets. -/
private def subTree : LeafCert → List Bool → Option LeafCert
  | cert, [] => some cert
  | .fork _ _ l _, false :: bs => subTree l bs
  | .fork _ _ _ r, true :: bs => subTree r bs
  | _, _ => none

private def subCertAt (cands : List Rank) : LeafCert → List Bool → Option (List Rank × LeafCert)
  | cert, [] => some (cands, cert)
  | .fork a _ l _, false :: bs => subCertAt (cands.filter (· != a)) l bs
  | .fork _ b _ r, true :: bs => subCertAt (cands.filter (· != b)) r bs
  | _, _ => none

private theorem subCertAt_append (cands : List Rank) (cert : LeafCert) (p1 p2 : List Bool) :
    subCertAt cands cert (p1 ++ p2) =
      (subCertAt cands cert p1).bind (fun cc => subCertAt cc.1 cc.2 p2) := by
  induction p1 generalizing cands cert with
  | nil => cases cert <;> rfl
  | cons hd tl ih =>
    cases cert with
    | fork a b l r => cases hd <;> simp only [List.cons_append, subCertAt, ih]
    | point _ => simp [subCertAt]
    | chart _ _ => simp [subCertAt]

private theorem subCertAt_snd (cands : List Rank) (cert : LeafCert) (path : List Bool) :
    (subCertAt cands cert path).map Prod.snd = subTree cert path := by
  induction path generalizing cands cert with
  | nil => cases cert <;> rfl
  | cons hd tl ih =>
    cases cert with
    | fork a b l r => cases hd <;> simp only [subCertAt, subTree, ih]
    | point _ => simp [subCertAt, subTree]
    | chart _ _ => simp [subCertAt, subTree]

private def subCheck (p : Rep) (cert : LeafCert) (path : List Bool) : Bool :=
  letI := repFitsDec p
  if hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h then
    (subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert path).any
      fun (cs, c) => checkCharts p hb cs c
  else false

private def subForkStep (cert : LeafCert) (path : List Bool) : Bool :=
  (subTree cert path).any fun
    | .fork a b _ _ => !decide (Below a b ∨ Below b a)
    | _ => false

private def subChartSlice (p : Rep) (cert : LeafCert) (path : List Bool) (pre : List Nat) : Bool :=
  (subTree cert path).any fun c => chartSlice p c pre

private def subChartRest (p : Rep) (cert : LeafCert) (path : List Bool) : Bool :=
  fitsP p.h (fun c => (p.cols c).len) &&
    (subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert path).any fun (cs, c) =>
      match c with
      | .chart marks _ => coversRanks marks cs
      | _ => false

private def subChartDepth (cert : LeafCert) (path : List Bool) : Nat :=
  ((subTree cert path).map chartDepth).getD 0

private def subChartBase (p : Rep) (cert : LeafCert) (path : List Bool) (j : Nat) : Nat :=
  ((subTree cert path).map fun c => chartBase p c j).getD 1

private theorem subChartSlice_split {p : Rep} {cert : LeafCert} {path : List Bool} {pre : List Nat}
    (short : pre.length < subChartDepth cert path)
    (parts : SlicesOK (fun d => subChartSlice p cert path (pre ++ [d]) = true)
      (List.range (subChartBase p cert path pre.length))) :
    subChartSlice p cert path pre = true := by
  unfold subChartSlice subChartDepth subChartBase at *
  cases ht : subTree cert path with
  | none => simp [ht] at short
  | some c =>
    simp only [ht, Option.any_some, Option.map_some, Option.getD_some] at short parts ⊢
    exact chartSlice_split short parts

private theorem subCheck_of_chart {p : Rep} {cert : LeafCert} {path : List Bool}
    (rest : subChartRest p cert path = true) (box : subChartSlice p cert path [] = true) :
    subCheck p cert path = true := by
  unfold subChartRest at rest
  obtain ⟨hf, hcov⟩ := Bool.and_eq_true_iff.mp rest
  have hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h := by simpa only [fitsP_eq, decide_eq_true_eq] using hf
  cases hsub : subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert path with
  | none => simp [hsub] at hcov
  | some cc =>
    rcases cc with ⟨cs, c⟩
    simp only [hsub, Option.any_some] at hcov
    cases c with
    | point _ => simp at hcov
    | fork _ _ _ _ => simp at hcov
    | chart marks book =>
      have htree : subTree cert path = some (.chart marks book) := by
        simpa [hsub] using (subCertAt_snd ((allowedRanksP p).filter (· != airRank p.pos)) cert path).symm
      unfold subChartSlice at box
      rw [htree] at box
      simp only [Option.any_some, chartSlice, hb] at box
      by_cases hc : chartValid p marks
      · simp only [hc, ↓reduceDIte] at box
        unfold subCheck
        rw [dite_eq_left hb, hsub]
        simp only [Option.any_some, checkCharts, hcov, Bool.true_and, hc, ↓reduceDIte]
        exact box
      · simp [hc] at box

private theorem subCheck_of_fork {p : Rep} {cert : LeafCert} {path : List Bool}
    (step : subForkStep cert path = true)
    (hl : subCheck p cert (path ++ [false]) = true)
    (hr : subCheck p cert (path ++ [true]) = true) :
    subCheck p cert path = true := by
  unfold subCheck at hl hr ⊢
  split at hl
  next hb =>
    rw [dite_eq_left hb] at hr ⊢
    cases hsub : subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert path with
    | none =>
      have hnone : subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert (path ++ [false]) = none := by
        rw [subCertAt_append, hsub]; rfl
      simp [hnone] at hl
    | some cc =>
      rcases cc with ⟨cs, c⟩
      have htree : subTree cert path = some c := by
        simpa [hsub] using (subCertAt_snd ((allowedRanksP p).filter (· != airRank p.pos)) cert path).symm
      unfold subForkStep at step
      rw [htree] at step
      cases c with
      | point _ => simp at step
      | chart _ _ => simp at step
      | fork a b l r =>
        simp only [Option.any_some] at step
        have hl' : subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert (path ++ [false]) =
            some (cs.filter (· != a), l) := by
          rw [subCertAt_append, hsub]; simp [subCertAt]
        have hr' : subCertAt ((allowedRanksP p).filter (· != airRank p.pos)) cert (path ++ [true]) =
            some (cs.filter (· != b), r) := by
          rw [subCertAt_append, hsub]; simp [subCertAt]
        rw [hl'] at hl
        rw [hr'] at hr
        simp only [Option.any_some] at hl hr ⊢
        simp only [checkCharts, step, hl, hr, Bool.and_self]
  next => contradiction

private theorem leafCheck_of_subCheck {p : Rep} {cert : LeafCert}
    (ok : subCheck p cert [] = true) : leafCheck p cert = true := by
  apply Bool.or_eq_true_iff.mpr (Or.inr ?_)
  simpa [subCheck, subCertAt, chartLeafCheck] using ok

/- An edge stores an index, an orientation and the successive physical lower
   marks, starting in the chosen orientation of the target representative.
   Each mark is relative to the board reached so far. -/
structure Link (ι : Type) where
  target : ι
  mirrored : Bool := false
  marks : List Rank := []

inductive BlackIndex where
  | leaf (i : Nat)
  | node (i : Nat)

inductive ReplyEdge where
  | win
  | next (link : Link BlackIndex)

structure LeafRow where
  rep : Rep
  cert : LeafCert

structure BlackRow where
  rep : Rep
  edges : Col → List (Link Nat)

structure WhiteRow where
  rep : Rep
  reply : Col
  edges : List ReplyEdge

structure SWTable where
  leaves : Array LeafRow
  nodes : Array BlackRow
  whites : Array WhiteRow

private def belongs {α} (rows : Array α) (rep : α → Rep) (p : Pos) : Prop :=
  ∃ row ∈ rows, (rep row).pos = p

def SWTable.B_leaf (t : SWTable) := belongs t.leaves LeafRow.rep
def SWTable.B_node (t : SWTable) := belongs t.nodes BlackRow.rep
def SWTable.W_rep (t : SWTable) := belongs t.whites WhiteRow.rep

def SWTable.blackAt (t : SWTable) : BlackIndex → Option Rep
  | .leaf i => t.leaves[i]?.map LeafRow.rep
  | .node i => t.nodes[i]?.map BlackRow.rep

def SWTable.whiteAt (t : SWTable) (i : Nat) := t.whites[i]?.map WhiteRow.rep

def oriented (p : Pos) (mir : Bool) : Pos := if mir then Complete.mirrorPos p else p

def walkCheck (v p : Pos) : List Rank → Bool
  | [] => samePos p v
  | k :: ks => allowedCheck p k && walkCheck v (stretch p k) ks

theorem walk_ok {v p} (sv : ∀ c, Stack (v.col c)) (sp : ∀ c, Stack (p.col c)) {ks}
    (ok : walkCheck v p ks = true) : Cone p v := by
  induction ks generalizing p with
  | nil => exact (samePos_spec sp sv).mp ok ▸ Cone.base p
  | cons k ks ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have hk := allowedCheck_spec.mp a
    exact Cone.step k hk (ih (stack_stretch hk sp) b)

def linkCheck {ι} (fetch : ι → Option Rep) (v : Pos) (link : Link ι) : Bool :=
  (fetch link.target).any (fun p => walkCheck v (oriented p.pos link.mirrored) link.marks)

theorem link_ok {ι} {fetch : ι → Option Rep} {S : Pos → Prop}
    (fetch_ok : ∀ i b, fetch i = some b → S b.pos) {v} (sv : ∀ c, Stack (v.col c)) {link}
    (ok : linkCheck fetch v link = true) : Complete.Represented S v := by
  obtain ⟨b,hb,walk⟩ := (Option.any_eq_true _ _).mp ok
  refine ⟨b.pos,fetch_ok _ _ hb,?_⟩
  cases e : link.mirrored with
  | false =>
    simp only [oriented,e,Bool.false_eq_true,↓reduceIte] at walk
    exact .inl (walk_ok sv (Complete.board6ToPos_stacks _ _) walk)
  | true =>
    simp only [oriented,e,↓reduceIte] at walk
    exact .inr (walk_ok sv (fun c => Complete.board6ToPos_stacks b.h b.board (Complete.mirrorCol c)) walk)

private def zipCheck {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => f a b && zipCheck f as bs
  | _, _ => false

private theorem zip_ok {α β : Type} {f : α → β → Bool} {as bs} (ok : zipCheck f as bs = true) :
    ∀ a ∈ as, ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,h⟩
      · exact ih t x hx

private def blackEdge (whiteAt : Nat → Option Rep) (v : Pos) (l : Link Nat) : Bool :=
  !fourCheck v false && decide (∃ j, Free v j) && linkCheck whiteAt v l

private def whiteEdge (blackAt : BlackIndex → Option Rep) (v : Pos) : ReplyEdge → Bool
  | .win => fourCheck v true
  | .next l => decide (∃ j, Free v j) && linkCheck blackAt v l

private def blackCheckWith (whiteAt : Nat → Option Rep) (r : BlackRow) : Bool :=
  let before := successors r.rep.pos
  repCheck r.rep && decide (∀ c, if Free r.rep.pos c then
    zipCheck (blackEdge whiteAt) (variantsFrom before r.rep.pos c false) (r.edges c) = true
    else (r.edges c).isEmpty = true)

private def whiteCheckWith (blackAt : BlackIndex → Option Rep) (r : WhiteRow) : Bool :=
  repCheck r.rep && decide (Free r.rep.pos r.reply) &&
    zipCheck (whiteEdge blackAt) (variantsList r.rep.pos r.reply true) r.edges

private def walkCheckP (v p : Rep) : List Rank → Bool
  | [] => samePosP p v
  | k :: ks => allowedCheckP p k && walkCheckP v (stretchRep p k) ks

private theorem walkCheckP_eq (v p : Rep) (ks : List Rank) : walkCheckP v p ks = walkCheck v.pos p.pos ks := by
  induction ks generalizing p with
  | nil => simp only [walkCheckP, walkCheck, samePosP_eq]
  | cons k ks ih =>
    simp only [walkCheckP, walkCheck]
    by_cases hk : Allowed p.pos k
    · rw [allowedCheckP_iff.mpr hk, allowedCheck_spec.mpr hk, stretch_pos hk, ih]
    · rw [Bool.eq_false_iff.mpr (fun h => hk (allowedCheckP_iff.mp h)),
        Bool.eq_false_iff.mpr (fun h => hk (allowedCheck_spec.mp h))]
      rfl

private def orientedP (p : Rep) (mir : Bool) : Rep :=
  bif mir then ⟨p.h, fun c => p.cols (Complete.mirrorCol c)⟩ else p

private theorem oriented_pos (p : Rep) (mir : Bool) : oriented p.pos mir = (orientedP p mir).pos := by
  cases mir <;> rfl

private def linkCheckP {ι} (fetch : ι → Option Rep) (v : Rep) (link : Link ι) : Bool :=
  (fetch link.target).any (fun p => walkCheckP v (orientedP p link.mirrored) link.marks)

private theorem linkCheckP_eq {ι} (fetch : ι → Option Rep) (v : Rep) (link : Link ι) :
    linkCheckP fetch v link = linkCheck fetch v.pos link := by
  unfold linkCheckP linkCheck
  congr 1
  funext p
  rw [walkCheckP_eq, oriented_pos]

private def anyFreeP (v : Rep) : Bool := anyCols fun j => freeP v j

private theorem anyFreeP_eq (v : Rep) : anyFreeP v = decide (∃ j, Free v.pos j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyFreeP, anyCols_iff, freeP_eq, decide_eq_true_eq]

private def blackEdgeP (whiteAt : Nat → Option Rep) (v : Rep) (l : Link Nat) : Bool :=
  !repFour v false && anyFreeP v && linkCheckP whiteAt v l

private theorem blackEdgeP_eq (whiteAt : Nat → Option Rep) (v : Rep) (l : Link Nat) :
    blackEdgeP whiteAt v l = blackEdge whiteAt v.pos l := by
  simp only [blackEdgeP, blackEdge, repFour_eq, anyFreeP_eq, linkCheckP_eq]

private def whiteEdgeP (blackAt : BlackIndex → Option Rep) (v : Rep) : ReplyEdge → Bool
  | .win => repFour v true
  | .next l => anyFreeP v && linkCheckP blackAt v l

private theorem whiteEdgeP_eq (blackAt : BlackIndex → Option Rep) (v : Rep) (e : ReplyEdge) :
    whiteEdgeP blackAt v e = whiteEdge blackAt v.pos e := by
  cases e <;> simp only [whiteEdgeP, whiteEdge, repFour_eq, anyFreeP_eq, linkCheckP_eq]

private theorem zipCheck_map {α β γ : Type} (f : α → β → Bool) (g : γ → α) (as : List γ) (bs : List β) :
    zipCheck f (as.map g) bs = zipCheck (fun a b => f (g a) b) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih => cases bs <;> simp [zipCheck, ih]

private def blackCheckWithP (whiteAt : Nat → Option Rep) (r : BlackRow) : Bool :=
  let p := r.rep
  let before := successorsP p
  repCheck p && allCols fun c =>
    bif freeP p c then zipCheck (blackEdgeP whiteAt) (variantsFromP before p c false) (r.edges c)
    else (r.edges c).isEmpty

private theorem blackCheckWithP_eq (whiteAt : Nat → Option Rep) (r : BlackRow) :
    blackCheckWithP whiteAt r = blackCheckWith whiteAt r := by
  unfold blackCheckWithP blackCheckWith
  dsimp only
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [allCols_iff, decide_eq_true_iff]
  apply forall_congr'
  intro c
  rw [freeP_eq]
  by_cases hf : Free r.rep.pos c
  · have e : blackEdgeP whiteAt = fun a b => blackEdge whiteAt a.pos b :=
      funext fun a => funext fun b => blackEdgeP_eq whiteAt a b
    rw [decide_eq_true hf, Bool.cond_true, ite_eq_left hf, ← successorsP_eq, ← variantsFromP_eq,
      zipCheck_map, e]
  · rw [decide_eq_false hf, Bool.cond_false, ite_eq_right hf]

private def whiteCheckWithP (blackAt : BlackIndex → Option Rep) (r : WhiteRow) : Bool :=
  repCheck r.rep && freeP r.rep r.reply &&
    zipCheck (whiteEdgeP blackAt) (variantsFromP (successorsP r.rep) r.rep r.reply true) r.edges

private theorem whiteCheckWithP_eq (blackAt : BlackIndex → Option Rep) (r : WhiteRow) :
    whiteCheckWithP blackAt r = whiteCheckWith blackAt r := by
  have e : whiteEdgeP blackAt = fun a b => whiteEdge blackAt a.pos b :=
    funext fun a => funext fun b => whiteEdgeP_eq blackAt a b
  unfold whiteCheckWithP whiteCheckWith variantsList
  rw [freeP_eq, ← successorsP_eq, ← variantsFromP_eq, zipCheck_map, e]

private def blackCheck (t : SWTable) := blackCheckWithP t.whiteAt
private def whiteCheck (t : SWTable) := whiteCheckWithP t.blackAt

def SWTable.check (t : SWTable) : Bool :=
  t.leaves.toList.all (fun r => repCheck r.rep && leafCheck r.rep r.cert) &&
  t.nodes.toList.all (blackCheck t) && t.whites.toList.all (whiteCheck t)

/-- Row numbers in a replay block run through leaves, black nodes, then white
    replies. Independent block proofs bound peak kernel memory on large files. -/
def SWTable.rowCount (t : SWTable) := t.leaves.size + t.nodes.size + t.whites.size

def SWTable.checkRow (t : SWTable) (i : Nat) : Bool :=
  if h : i<t.leaves.size then
    let r := t.leaves[i]
    repCheck r.rep && leafCheck r.rep r.cert
  else if h : i-t.leaves.size<t.nodes.size then blackCheck t t.nodes[i-t.leaves.size]
  else if h : i-t.leaves.size-t.nodes.size<t.whites.size then
    whiteCheck t t.whites[i-t.leaves.size-t.nodes.size]
  else false

def SWTable.checkBlock (t : SWTable) (start count : Nat) : Bool :=
  (List.range' start count).all t.checkRow

def SWTable.BlocksOK (t : SWTable) (start : Nat) : List Nat → Prop
  | [] => True
  | n::ns => t.checkBlock start n = true ∧ t.BlocksOK (start+n) ns

theorem SWTable.checkOfBlocks {t : SWTable} (lengths : List Nat) (total : t.rowCount ≤ lengths.sum)
    (proofs : t.BlocksOK 0 lengths) : t.check = true := by
  have pass {first ns} (h : t.BlocksOK first ns) {i} (lo : first ≤ i) (hi : i < first+ns.sum) :
      t.checkRow i = true := by
    induction ns generalizing first with
    | nil => simp at hi; omega
    | cons n ns ih =>
      by_cases here : i<first+n
      · exact List.all_eq_true.mp h.1 i (List.mem_range'_1.mpr ⟨lo,here⟩)
      · simp only [List.sum_cons] at hi
        exact ih h.2 (by omega) (by omega)
  have rows (i) (hi : i<t.rowCount) := pass proofs (Nat.zero_le i) (by omega)
  simp only [SWTable.check,Array.all_toList,Bool.and_eq_true,Array.all_eq_true]
  unfold SWTable.rowCount at *
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simpa only [SWTable.checkRow,dite_eq_left hi,Bool.and_eq_true] using rows i (by omega)
  · intro i hi
    have a : ¬ t.leaves.size+i<t.leaves.size := by omega
    simpa only [SWTable.checkRow,dite_eq_right a,Nat.add_sub_cancel_left,dite_eq_left hi] using
      rows (t.leaves.size+i) (by omega)
  · intro i hi
    have a : ¬ t.leaves.size+(t.nodes.size+i)<t.leaves.size := by omega
    have b : ¬ t.nodes.size+i<t.nodes.size := by omega
    simpa only [SWTable.checkRow,dite_eq_right a,Nat.add_sub_cancel_left,dite_eq_right b,dite_eq_left hi] using
      rows (t.leaves.size+(t.nodes.size+i)) (by omega)

private theorem array_all {α} {a : Array α} {f : α → Bool} (ok : a.toList.all f = true)
    {x} (hm : x ∈ a) : f x = true := List.all_eq_true.mp ok _ (Array.mem_toList_iff.mpr hm)

theorem fetch_ok {α} {a : Array α} {rep : α → Rep} {i : Nat} {b}
    (eq : a[i]?.map rep = some b) : belongs a rep b.pos := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  exact ⟨_,Array.getElem_mem hi,rfl⟩

private theorem variant_stack {p c x v} (st : ∀ j, Stack (p.col j)) (h : Variant p c x v) :
    ∀ j, Stack (v.col j) := by
  rcases h with rfl | ⟨k,hk,_,rfl,_⟩
  · exact play_preserves_stack st c x
  · exact play_preserves_stack (stack_stretch hk st) c x

theorem SWTable.tableSpec {t : SWTable} (ok : t.check = true) :
    Complete.TableSpec t.B_leaf t.B_node t.W_rep := by
  obtain ⟨⟨leaves,nodes⟩,whites⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  have lf {r} (h : r ∈ t.leaves) := Bool.and_eq_true_iff.mp (array_all leaves h)
  have bn {r} (h : r ∈ t.nodes) := Bool.and_eq_true_iff.mp
    ((blackCheckWithP_eq t.whiteAt r).symm.trans (array_all nodes h))
  have wr {r} (h : r ∈ t.whites) := Bool.and_eq_true_iff.mp
    ((whiteCheckWithP_eq t.blackAt r).symm.trans (array_all whites h)) |>.imp_left Bool.and_eq_true_iff.mp
  constructor
  · rintro p (⟨r,hm,rfl⟩ | ⟨r,hm,rfl⟩ | ⟨r,hm,rfl⟩)
    · exact (rep_ok (lf hm).1).2
    · exact (rep_ok (bn hm).1).2
    · exact (rep_ok (wr hm).1.1).2
  · rintro p ⟨r,hm,rfl⟩ c free v var
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    have all := of_decide_eq_true (bn hm).2 c
    rw [ite_eq_left free] at all
    obtain ⟨l,edge⟩ := zip_ok all v ((mem_variantsList sp).mpr var)
    obtain ⟨⟨safe,room⟩,link⟩ := Bool.and_eq_true_iff.mp edge |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨fun win => ?_,of_decide_eq_true room,
      link_ok (S := t.W_rep) (fun _ _ h => fetch_ok h) (variant_stack sp var) link⟩
    simp [(fourCheck_spec ..).mpr win] at safe
  · rintro p ⟨r,hm,rfl⟩
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    refine ⟨r.reply,of_decide_eq_true (wr hm).1.2,fun v var => ?_⟩
    obtain ⟨e,edge⟩ := zip_ok (wr hm).2 v ((mem_variantsList sp).mpr var)
    cases e with
    | win => exact .inl ((fourCheck_spec ..).mp edge)
    | next l =>
      obtain ⟨room,link⟩ := Bool.and_eq_true_iff.mp edge
      refine .inr ⟨of_decide_eq_true room,link_ok (fetch := t.blackAt) ?_ (variant_stack sp var) link⟩
      intro idx b h
      cases idx with
      | leaf i => exact .inl (fetch_ok h)
      | node i => exact .inr (fetch_ok h)
  · rintro p ⟨r,hm,rfl⟩ q path
    exact leafCheck_sound (lf hm).2 path

theorem SWTable.sound {t : SWTable} (ok : t.check = true) :
    (∀ p r, (t.B_leaf p ∨ t.B_node p) → Cone p r → WWin false r) ∧
    (∀ p r, t.W_rep p → Cone p r → WWin true r) :=
  Complete.representative_table_sw_sound _ _ _ (t.tableSpec ok)

/-- Only column 1 is free. Its paired White reply completes the top row. -/
def pilotRep : Rep := ⟨2,fun c => match c.val with
  | 0 => ⟨0,0⟩ | 1 => ⟨2,1⟩ | 2 => ⟨2,0⟩ | 3 => ⟨2,1⟩ | 4 => ⟨2,2⟩ | _ => ⟨2,3⟩⟩

def pilotTable : SWTable := ⟨#[⟨pilotRep,.point (.uniform id)⟩],#[],#[]⟩

theorem pilot_checked : pilotTable.check = true := by decide +kernel

theorem pilot_wwin : SW.WWin false pilotRep.pos := by
  apply (SWTable.sound pilot_checked).1 _ _ (.inl ?_) (.base _)
  exact ⟨_,Array.getElem_mem (xs := pilotTable.leaves) (i := 0) (by decide),rfl⟩

#print axioms mem_variantsList
#print axioms leafCheck_sound
#print axioms SWTable.tableSpec
#print axioms SWTable.sound
#print axioms pilot_checked
#print axioms pilot_wwin


/- CCLOSURE_TABLE_V1 carries representatives, tags and one-based replies.
   The producer below reconstructs the additional witnesses. The soundness
   theorem only trusts a replay of those witnesses by SWTable.check. -/
structure RawTable where
  root : Rep
  whiteRoot : Bool
  leaves : Array Rep := #[]
  nodes : Array Rep := #[]
  whites : Array (Rep × Col) := #[]

private def parseColumn (s : String) : Except String PackedCol := do
  if s = "." then return ⟨0,0⟩
  if s.isEmpty then throw "empty column token"
  let mut col : PackedCol := ⟨0,0⟩
  for ch in s.toList do
    match ch with
    | 'B' => col := ⟨col.len+1,col.black ||| (1 <<< col.len)⟩
    | 'W' => col := ⟨col.len+1,col.black⟩
    | _ => throw s!"invalid column {s}"
  return col

private def decimal (s : String) : Option Nat := do
  if s.isEmpty then none else
    s.toList.foldlM (init := 0) fun n c =>
      if '0' ≤ c && c ≤ '9' then some (10*n+(c.toNat-'0'.toNat)) else none

private def parseRep (fields : List String) : Except String Rep := do
  let h :: cols := fields | throw "missing height"
  let some H := decimal h | throw s!"invalid height {h}"
  let cs ← cols.toArray.mapM parseColumn
  if hc : cs.size=6 then return ⟨H,fun c => cs[c.val]'(by rw [hc]; exact c.isLt)⟩
  else throw "expected six columns"

def parseTable (input : String) : Except String RawTable := do
  let rows := ((input.splitOn "\n").map fun line =>
    ((line.split Char.isWhitespace).toList.filter (!·.isEmpty)).map String.Slice.toString).filter (!·.isEmpty)
  let ["CCLOSURE_TABLE_V1","leafdepth",depth] :: ("ROOT" :: side :: fs) :: body := rows
    | throw "expected CCLOSURE_TABLE_V1 header followed by ROOT"
  if (decimal depth).isNone then throw "invalid leafdepth"
  if side != "W" && side != "B" then throw "invalid ROOT side"
  let root ← parseRep fs
  let mut t : RawTable := ⟨root,side == "W",#[],#[],#[]⟩
  for (line,i) in body.zipIdx 3 do
    match line with
    | tag :: h :: a :: b :: c :: d :: e :: f :: suffix =>
      let p ← parseRep [h,a,b,c,d,e,f]
      match tag,suffix with
      | "TB", ["LEAF"] => t := {t with leaves := t.leaves.push p}
      | "TB", ["NODE"] => t := {t with nodes := t.nodes.push p}
      | "TW", ["REPLY",number] =>
        let some n := decimal number | throw s!"line {i}, invalid REPLY"
        if hr : 1 ≤ n ∧ n ≤ 6 then
          t := {t with whites := t.whites.push (p,⟨n-1,by omega⟩)}
        else throw s!"line {i}, REPLY outside 1..6"
      | _,_ => throw s!"line {i}, invalid record"
    | _ => throw s!"line {i}, incomplete record"
  return t

private def pairingPool : Nat → List Col → List Partners
  | _, [] => [id]
  | 0, _::_ => []
  | fuel+1, a::as => as.flatMap fun b =>
    (pairingPool fuel (as.erase b)).map fun m c => if c=a then b else if c=b then a else m c

private def automaticCharts (book : MatchBook) : Nat → List Rank → LeafCert
  | 0, _ => .point book
  | fuel+1, ks =>
    if ks.isEmpty then .point book else
      let incomparable := ks.findSome? fun a =>
        (ks.find? fun b => !decide (Below a b ∨ Below b a)).map (a,·)
      match incomparable with
      | none => .chart (ks.mergeSort (fun a b => decide (Below a b))) book
      | some (a,b) => .fork a b (automaticCharts book fuel (ks.filter (· != a)))
                                (automaticCharts book fuel (ks.filter (· != b)))

private def leafPool (p : Rep) : List Partners :=
  let odd := (List.finRange 6).filter (fun c => (p.cols c).len % 2 == 1)
  pairingPool 3 odd

private def leafWitness (p : Rep) : LeafCert :=
  let ms := leafPool p
  let book := match ms with
    | m :: _ => if windowCheck p m then MatchBook.uniform m else .pool ms
    | [] => MatchBook.pool []
  let ks := (allowedRanksP p).filter (· != airRank p.pos)
  automaticCharts book (ks.length+1) ks

private abbrev BoardKey := Nat × List (Nat × Nat)

private def repKey (p : Rep) (mir : Bool) : BoardKey :=
  (p.h,List.ofFn fun c : Col =>
    let s := p.cols (if mir then Complete.mirrorCol c else c)
    (s.len,s.black))

private structure Lookup (ι : Type) where
  minHeight : Nat
  direct : Std.HashMap BoardKey (ι × Bool)

private def indexReps {ι} (rs : Array (ι × Rep)) : Lookup ι :=
  let first := rs[0]?.map (fun entry => entry.2.h) |>.getD 0
  ⟨rs.foldl (init := first) (fun h entry => min h entry.2.h),rs.foldl (init := ∅) fun m (i,p) =>
    (m.insert (repKey p true) (i,true)).insert (repKey p false) (i,false)⟩

/-- Reverse one two-row insertion per column. The producer can discard a
    candidate as soon as the adjacent mark band or a restored cell disagrees. -/
private def uncutColumn (v : Rep) (c : Col) : List (Nat × PackedCol) :=
  let s := v.cols c
  let len := s.len
  let black := s.black
  let h := v.h-2
  let materials := ((List.range (len-1)).filter (2 ≤ ·)).map fun l =>
    (l, (⟨len-2, (black &&& lowBits l) ||| ((black >>> (l+2)) <<< l)⟩ : PackedCol))
  ((len+2,s) :: materials).filter fun (l,k) =>
    Nat.ble k.len h && bit (lowerMask h k) l && colSame (stretchCol k l) s

private def predecessors (v : Rep) : List (Rep × Rank) :=
  (prod6 (uncutColumn v)).filterMap fun z =>
    let q : Rep := ⟨v.h-2,fun c => (z c).2⟩
    let k : Rank := fun c => (z c).1
    if sepP q k then some (q,k) else none

private def findLinkAux {ι} (idx : Lookup ι) : Nat → Rep → Option (Link ι)
  | fuel, v =>
    match idx.direct[repKey v false]? with
    | some (i,m) => some ⟨i,m,[]⟩
    | none => match fuel with
      | 0 => none
      | d+1 => if v.h < idx.minHeight+2 then none else
        (predecessors v).findSome? fun (q,k) =>
          (findLinkAux idx d q).map fun l => {l with marks := l.marks ++ [k]}

private def findLink {ι} (idx : Lookup ι) (v : Rep) : Option (Link ι) := findLinkAux idx (v.h/2) v

inductive RootRef where
  | black (i : BlackIndex) (mirrored : Bool)
  | white (i : Nat) (mirrored : Bool)

def RootRef.whiteTurn : RootRef → Bool
  | .black .. => false
  | .white .. => true

structure TableFile where
  table : SWTable
  root : Rep
  rootRef : RootRef

def TableFile.rootCheck (f : TableFile) : Bool := match f.rootRef with
  | .black i m => linkCheck f.table.blackAt f.root.pos ⟨i,m,[]⟩
  | .white i m => linkCheck f.table.whiteAt f.root.pos ⟨i,m,[]⟩

def TableFile.check (f : TableFile) : Bool := f.rootCheck && f.table.check

theorem represented_wins {S : Pos → Prop} {t : Bool}
    (win : ∀ p r, S p → Cone p r → WWin t r) {r} (h : Complete.Represented S r) : WWin t r := by
  obtain ⟨p,hp,c | c⟩ := h
  · exact win _ _ hp c
  · apply (Complete.mirror_wwin t r).mp
    apply win p _ hp
    apply (Complete.mirror_cone ..).mp
    simpa only [Complete.mirror_invol] using c

/-- A balanced index has a literal size at each fork. In kernel reduction an
    array lookup traverses its underlying list, so production replays use
    these logarithmic lookups and transfer the result to the original arrays. -/
inductive RowTree (α : Type) : Nat → Type where
  | empty : RowTree α 0
  | single (value : α) : RowTree α 1
  | fork {nl nr : Nat} (left : RowTree α nl) (right : RowTree α nr) : RowTree α (nl+nr)

private def RowTree.items {n} : RowTree α n → List α
  | .empty => []
  | .single x => [x]
  | .fork l r => l.items ++ r.items

def RowTree.lookup {n} : RowTree α n → Nat → Option α
  | .empty, _ => none
  | .single x, i => if i=0 then some x else none
  | .fork (nl := nl) l r, i => if i<nl then l.lookup i else r.lookup (i-nl)

@[simp] private theorem RowTree.length_items {n} (t : RowTree α n) : t.items.length = n := by
  induction t with
  | empty => rfl
  | single => rfl
  | fork l r il ir => simp [RowTree.items,il,ir]

private theorem RowTree.lookup_list {n} (t : RowTree α n) (i : Nat) :
    t.lookup i = t.items[i]? := by
  induction t generalizing i with
  | empty => simp [lookup,items]
  | single x => cases i <;> simp [lookup,items]
  | fork l r il ir => simp [lookup,items,List.getElem?_append,il,ir]

theorem RowTree.lookup_lt {n} {t : RowTree α n} {i x} (h : t.lookup i = some x) : i < n := by
  rw [lookup_list] at h
  simpa only [length_items] using (List.getElem?_eq_some_iff.mp h).1

private def RowTree.rows {n} (t : RowTree α n) := t.items.toArray

private theorem RowTree.lookup_rows {n} (t : RowTree α n) : t.lookup = (fun i => t.rows[i]?) := by
  funext i
  simpa [rows] using t.lookup_list i

@[simp] private theorem RowTree.size_rows {n} (t : RowTree α n) : t.rows.size = n := by simp [rows]

structure IndexedFile where
  nl : Nat
  nb : Nat
  nw : Nat
  leaves : RowTree LeafRow nl
  nodes : RowTree BlackRow nb
  whites : RowTree WhiteRow nw
  root : Rep
  rootRef : RootRef

def IndexedFile.file (s : IndexedFile) : TableFile :=
  ⟨⟨s.leaves.rows,s.nodes.rows,s.whites.rows⟩,s.root,s.rootRef⟩

private def IndexedFile.whiteAt (s : IndexedFile) (i : Nat) := (s.whites.lookup i).map WhiteRow.rep

private def IndexedFile.blackAt (s : IndexedFile) : BlackIndex → Option Rep
  | .leaf i => (s.leaves.lookup i).map LeafRow.rep
  | .node i => (s.nodes.lookup i).map BlackRow.rep

private theorem IndexedFile.white_eq (s : IndexedFile) : s.whiteAt = s.file.table.whiteAt := by
  funext i
  simp only [whiteAt,file,SWTable.whiteAt,RowTree.lookup_rows]

private theorem IndexedFile.black_eq (s : IndexedFile) : s.blackAt = s.file.table.blackAt := by
  funext i
  cases i <;> simp only [blackAt,file,SWTable.blackAt,RowTree.lookup_rows]

private def IndexedFile.checkRow (s : IndexedFile) (i : Nat) : Bool :=
  if i<s.nl then (s.leaves.lookup i).any (fun r => repCheck r.rep && leafCheck r.rep r.cert)
  else if i-s.nl<s.nb then (s.nodes.lookup (i-s.nl)).any (blackCheckWithP s.whiteAt)
  else (s.whites.lookup (i-s.nl-s.nb)).any (whiteCheckWithP s.blackAt)

private theorem IndexedFile.row_eq (s : IndexedFile) (i : Nat) :
    s.checkRow i = s.file.table.checkRow i := by
  simp only [checkRow,SWTable.checkRow,white_eq,black_eq,blackCheck,whiteCheck,file,
    RowTree.size_rows,RowTree.lookup_rows]
  by_cases hl : i<s.nl
  · simp [hl]
  · by_cases hb : i-s.nl<s.nb
    · simp [hl,hb]
    · by_cases hw : i-s.nl-s.nb<s.nw
      · simp [hl,hb,hw]
      · simp [hl,hb,hw]

def IndexedFile.checkBlock (s : IndexedFile) (first count : Nat) :=
  (List.range' first count).all s.checkRow

theorem IndexedFile.block_eq (s : IndexedFile) (first count : Nat) :
    s.checkBlock first count = s.file.table.checkBlock first count :=
  congrArg (List.all (List.range' first count)) (funext s.row_eq)

/-- Only the numeric row addresses change during the optimized replay. This
    statement transfers a block proof back to the ordinary table checker. -/
theorem IndexedFile.block_checked {s : IndexedFile} (first count : Nat)
    (pass : s.checkBlock first count = true) : s.file.table.checkBlock first count = true :=
  (s.block_eq first count).symm.trans pass

def IndexedFile.rowSlice (s : IndexedFile) (i : Nat) (pre : List Nat) : Bool :=
  (s.leaves.lookup i).any fun r => chartSlice r.rep r.cert pre

def IndexedFile.rowRest (s : IndexedFile) (i : Nat) : Bool :=
  decide (i < s.nl) && (s.leaves.lookup i).any fun r => repCheck r.rep && chartRest r.rep r.cert

def IndexedFile.sliceDepth (s : IndexedFile) (i : Nat) : Nat :=
  ((s.leaves.lookup i).map fun r => chartDepth r.cert).getD 0

def IndexedFile.sliceBase (s : IndexedFile) (i j : Nat) : Nat :=
  ((s.leaves.lookup i).map fun r => chartBase r.rep r.cert j).getD 1

theorem IndexedFile.rowSlice_split {s : IndexedFile} {i : Nat} {pre : List Nat} (N : Nat)
    (base : s.sliceBase i pre.length = N) (short : pre.length < s.sliceDepth i)
    (parts : SlicesOK (fun d => s.rowSlice i (pre ++ [d]) = true) (List.range N)) :
    s.rowSlice i pre = true := by
  subst base
  unfold rowSlice sliceDepth sliceBase at *
  cases hl : s.leaves.lookup i with
  | none => simp [hl] at short
  | some r =>
    simp only [hl, Option.any_some, Option.map_some, Option.getD_some] at short parts ⊢
    exact chartSlice_split short parts

/-- A leaf row proved slice by slice stands in for a replay block of one row. -/
theorem IndexedFile.sliced_block {s : IndexedFile} {i : Nat}
    (rest : s.rowRest i = true) (box : s.rowSlice i [] = true) :
    s.file.table.checkBlock i 1 = true := by
  apply IndexedFile.block_checked i 1
  unfold rowRest at rest
  obtain ⟨lt, rest⟩ := Bool.and_eq_true_iff.mp rest
  have lt := of_decide_eq_true lt
  cases hl : s.leaves.lookup i with
  | none => simp [hl] at rest
  | some r =>
    simp only [hl, Option.any_some, Bool.and_eq_true] at rest
    simp only [rowSlice, hl, Option.any_some] at box
    show (List.range' i 1).all s.checkRow = true
    simp only [List.range', List.all_cons, List.all_nil, Bool.and_true, IndexedFile.checkRow, lt,
      ↓reduceIte, hl, Option.any_some, Bool.and_eq_true]
    exact ⟨rest.1, leafCheck_of_slices rest.2 box⟩

def IndexedFile.rowFitsHead (s : IndexedFile) (i : Nat) : Bool :=
  decide (i < s.nl) && (s.leaves.lookup i).any fun r => repCheck r.rep

def IndexedFile.rowSubCheck (s : IndexedFile) (i : Nat) (path : List Bool) : Bool :=
  (s.leaves.lookup i).any fun r => subCheck r.rep r.cert path

def IndexedFile.rowSubForkStep (s : IndexedFile) (i : Nat) (path : List Bool) : Bool :=
  (s.leaves.lookup i).any fun r => subForkStep r.cert path

def IndexedFile.rowSubRest (s : IndexedFile) (i : Nat) (path : List Bool) : Bool :=
  (s.leaves.lookup i).any fun r => subChartRest r.rep r.cert path

def IndexedFile.rowSubSlice (s : IndexedFile) (i : Nat) (path : List Bool) (pre : List Nat) : Bool :=
  (s.leaves.lookup i).any fun r => subChartSlice r.rep r.cert path pre

def IndexedFile.rowSubDepth (s : IndexedFile) (i : Nat) (path : List Bool) : Nat :=
  ((s.leaves.lookup i).map fun r => subChartDepth r.cert path).getD 0

def IndexedFile.rowSubBase (s : IndexedFile) (i : Nat) (path : List Bool) (j : Nat) : Nat :=
  ((s.leaves.lookup i).map fun r => subChartBase r.rep r.cert path j).getD 1

theorem IndexedFile.rowSubSlice_split {s : IndexedFile} {i : Nat} {path : List Bool} {pre : List Nat}
    (N : Nat) (base : s.rowSubBase i path pre.length = N) (short : pre.length < s.rowSubDepth i path)
    (parts : SlicesOK (fun d => s.rowSubSlice i path (pre ++ [d]) = true) (List.range N)) :
    s.rowSubSlice i path pre = true := by
  subst base
  unfold rowSubSlice rowSubDepth rowSubBase at *
  cases hl : s.leaves.lookup i with
  | none => simp [hl] at short
  | some r =>
    simp only [hl, Option.any_some, Option.map_some, Option.getD_some] at short parts ⊢
    exact subChartSlice_split short parts

theorem IndexedFile.rowSubCheck_chart {s : IndexedFile} {i : Nat} {path : List Bool}
    (rest : s.rowSubRest i path = true) (box : s.rowSubSlice i path [] = true) :
    s.rowSubCheck i path = true := by
  unfold rowSubRest rowSubSlice rowSubCheck at *
  cases hl : s.leaves.lookup i with
  | none => simp [hl] at rest
  | some r =>
    simp only [hl, Option.any_some] at rest box ⊢
    exact subCheck_of_chart rest box

theorem IndexedFile.rowSubCheck_fork {s : IndexedFile} {i : Nat} {path : List Bool}
    (step : s.rowSubForkStep i path = true)
    (hl : s.rowSubCheck i (path ++ [false]) = true)
    (hr : s.rowSubCheck i (path ++ [true]) = true) :
    s.rowSubCheck i path = true := by
  unfold rowSubForkStep rowSubCheck at *
  cases hs : s.leaves.lookup i with
  | none => simp [hs] at step
  | some r =>
    simp only [hs, Option.any_some] at step hl hr ⊢
    exact subCheck_of_fork step hl hr

/-- A forked leaf row proved branch-by-branch (and slice-by-slice) stands in for a block of one row. -/
theorem IndexedFile.fork_block {s : IndexedFile} {i : Nat}
    (head : s.rowFitsHead i = true) (sub : s.rowSubCheck i [] = true) :
    s.file.table.checkBlock i 1 = true := by
  apply IndexedFile.block_checked i 1
  unfold rowFitsHead at head
  obtain ⟨lt, rep⟩ := Bool.and_eq_true_iff.mp head
  have lt := of_decide_eq_true lt
  unfold rowSubCheck at sub
  cases hl : s.leaves.lookup i with
  | none => simp [hl] at rep
  | some r =>
    simp only [hl, Option.any_some] at rep sub
    show (List.range' i 1).all s.checkRow = true
    simp only [List.range', List.all_cons, List.all_nil, Bool.and_true, IndexedFile.checkRow, lt,
      ↓reduceIte, hl, Option.any_some, Bool.and_eq_true]
    exact ⟨rep, leafCheck_of_subCheck sub⟩

theorem IndexedFile.checkOfBlocks {s : IndexedFile} (lengths : List Nat)
    (total : s.nl+s.nb+s.nw ≤ lengths.sum) (parts : s.file.table.BlocksOK 0 lengths) :
    s.file.table.check = true :=
  SWTable.checkOfBlocks lengths (by simpa only [file,SWTable.rowCount,RowTree.size_rows] using total) parts

def IndexedFile.rootCheck (s : IndexedFile) : Bool := match s.rootRef with
  | .black i m => linkCheck s.blackAt s.root.pos ⟨i,m,[]⟩
  | .white i m => linkCheck s.whiteAt s.root.pos ⟨i,m,[]⟩

theorem IndexedFile.root_checked {s : IndexedFile} (pass : s.rootCheck = true) :
    s.file.rootCheck = true := by
  cases h : s.rootRef <;>
    simpa only [rootCheck,TableFile.rootCheck,black_eq,white_eq,file,h] using pass

theorem TableFile.sound {f : TableFile} (ok : f.check = true) :
    SW.WWin f.rootRef.whiteTurn f.root.pos := by
  obtain ⟨root,checked⟩ := Bool.and_eq_true_iff.mp ok
  have wins := SWTable.sound checked
  have st := Complete.board6ToPos_stacks f.root.h f.root.board
  cases e : f.rootRef with
  | black i m =>
    simp only [TableFile.rootCheck,e] at root
    apply represented_wins wins.1
    apply link_ok (fetch := f.table.blackAt) _ st root
    intro j b h
    cases j with
    | leaf i => exact .inl (fetch_ok h)
    | node i => exact .inr (fetch_ok h)
  | white i m =>
    simp only [TableFile.rootCheck,e] at root
    exact represented_wins wins.2 (link_ok (fun _ _ h => fetch_ok h) st root)

def RawTable.prepare (r : RawTable) : Except String TableFile := do
  let black := indexReps ((r.leaves.zipIdx.map fun (p,i) => (BlackIndex.leaf i,p)) ++
                           (r.nodes.zipIdx.map fun (p,i) => (BlackIndex.node i,p)))
  let white := indexReps (r.whites.zipIdx.map fun ((p,_),i) => (i,p))
  let root ← if r.whiteRoot then do
    let some (i,m) := white.direct[repKey r.root false]? | throw "ROOT missing from TW"
    pure (RootRef.white i m)
  else do
    let some (i,m) := black.direct[repKey r.root false]? | throw "ROOT missing from TB"
    pure (RootRef.black i m)
  let nodes ← r.nodes.zipIdx.mapM fun (p,i) => do
    let before := successorsP p
    let edges ← (List.finRange 6).mapM fun c => do
      if !freeP p c then return []
      (variantsFromP before p c false).mapM fun v =>
        (findLink white v).elim (throw s!"TB node {i}, column {c.val+1}, missing TW edge") pure
    return (⟨p,fun c => edges[c.val]?.getD []⟩ : BlackRow)
  let whites ← r.whites.zipIdx.mapM fun ((p,c),i) => do
    let edges ← (variantsFromP (successorsP p) p c true).mapM fun v => do
      if repFour v true then return ReplyEdge.win
      let some l := findLink black v | throw s!"TW {i}, missing TB edge"
      return .next l
    return (⟨p,c,edges⟩ : WhiteRow)
  return ⟨⟨r.leaves.map (fun p => ⟨p,leafWitness p⟩),nodes,whites⟩,r.root,root⟩

def prepareTable (text : String) : Except String TableFile := do
  (← parseTable text).prepare

/-- File entry point for a Boolean check. The kernel-facing entry point for an
    already enriched certificate is SWTable.tableSpec or TableFile.sound. -/
def checkText (input : String) : Bool :=
  match prepareTable input with
  | .ok f => f.check
  | .error _ => false

theorem checkText_sound {input} (ok : checkText input = true) :
    ∃ f, prepareTable input = .ok f ∧ SW.WWin f.rootRef.whiteTurn f.root.pos := by
  unfold checkText at ok
  split at ok
  next f e => exact ⟨f,e,f.sound ok⟩
  next => contradiction

#print axioms TableFile.sound
#print axioms IndexedFile.block_checked
#print axioms checkText_sound

/- Resolve matching searches when embedding a file. The resulting literal
   carries one map per point, or one grid for a chart whose matching varies. -/
private def selectMatching (ms : List Partners) (p : Rep) : Partners :=
  (ms.find? (pointCheckP p)).getD id

private def selectCharts (p : Rep) : LeafCert → LeafCert
  | .point (.pool ms) => .point (.uniform (selectMatching ms p))
  | .chart marks (.pool ms) =>
    if hb : p.h%2=0 ∧ ∀ c, (p.cols c).len ≤ p.h then
      if hc : chartValid p marks then
        let g := makeFrame p marks hb hc
        let bases := (List.range marks.length).map fun j => tightKP g j + 1
        let place (j : Nat) : Nat := (bases.take j).foldl (· * ·) 1
        let total := bases.foldl (· * ·) 1
        let vecOf (i : Nat) : Nat → Nat :=
          Encoding.pad (fun j : Fin marks.length => i / place j.val % bases.getD j.val 1)
        let passesAll (m : Partners) : Bool := (List.range total).all fun i =>
          matchingCheckP (Encoding.ceiling p.h marks.length (vecOf i) 0)
            (fun c => Encoding.rowOf g.chain (vecOf i) c (g.base.ht c)) (chartInkP p marks (vecOf i)) m
        match ms.find? passesAll with
        | some m => .chart marks (.uniform m)
        | none =>
        let grid := Array.ofFn fun i : Fin total =>
          let n := vecOf i.val
          let cols := Vector.ofFn fun c =>
            (⟨Encoding.rowOf g.chain n c (g.base.ht c),chartInkP p marks n c⟩ : PackedCol)
          let board : Rep := ⟨Encoding.ceiling p.h marks.length n 0,cols.get⟩
          (board,selectMatching ms board)
        .chart marks (.cells grid)
      else .chart marks (.pool [])
    else .chart marks (.pool [])
  | .fork a b l r => .fork a b (selectCharts p l) (selectCharts p r)
  | other => other

private def selectMatches (f : TableFile) : TableFile :=
  {f with table := {f.table with leaves := f.table.leaves.map fun r =>
    {r with cert := selectCharts r.rep r.cert}}}

section
open Lean Elab Term

/-- A balanced literal keeps the expression for a large array shallow. The
    leaves of this tree are ordinary lists of at most 32 quoted elements. -/
private def quoteChunks {α : Type} [ToExpr α] (xs : Array α) : Nat → Nat → Nat → Expr
  | 0, lo, hi => toExpr (xs.extract lo hi).toList
  | fuel+1, lo, hi =>
    if hi ≤ lo+32 then toExpr (xs.extract lo hi).toList else
      let mid := (lo+hi)/2
      mkApp3 (mkConst ``List.append [.zero]) (toTypeExpr α)
        (quoteChunks xs fuel lo mid) (quoteChunks xs fuel mid hi)

private instance (priority := high) {α : Type} [ToExpr α] : ToExpr (Array α) where
  toTypeExpr := mkApp (mkConst ``Array [.zero]) (toTypeExpr α)
  toExpr xs := mkApp2 (mkConst ``List.toArray [.zero]) (toTypeExpr α)
    (quoteChunks xs xs.size 0 xs.size)

private instance {α : Type} [ToExpr α] : ToExpr (Col → α) where
  toTypeExpr := .forallE .anonymous (toTypeExpr Col) (toTypeExpr α) .default
  toExpr f := mkAppN (mkConst ``six) #[toTypeExpr α,toExpr (f 0),toExpr (f 1),
    toExpr (f 2),toExpr (f 3),toExpr (f 4),toExpr (f 5)]

deriving instance ToExpr for PackedCol
deriving instance ToExpr for Rep
deriving instance ToExpr for MatchBook
deriving instance ToExpr for LeafCert
deriving instance ToExpr for Link
deriving instance ToExpr for BlackIndex
deriving instance ToExpr for ReplyEdge
deriving instance ToExpr for LeafRow
deriving instance ToExpr for BlackRow
deriving instance ToExpr for WhiteRow
deriving instance ToExpr for SWTable
deriving instance ToExpr for RootRef
deriving instance ToExpr for TableFile

private def quoteIndex {α : Type} [ToExpr α] (xs : Array α) : Nat → Nat → Nat → Expr
  | 0, _, _ => mkApp (mkConst ``RowTree.empty) (toTypeExpr α)
  | fuel+1, first, width =>
    if width=0 then mkApp (mkConst ``RowTree.empty) (toTypeExpr α)
    else if width=1 then
      match xs[first]? with
      | some x => mkApp2 (mkConst ``RowTree.single) (toTypeExpr α) (toExpr x)
      | none => mkApp (mkConst ``RowTree.empty) (toTypeExpr α)
    else
      let left := width/2
      let right := width-left
      mkApp5 (mkConst ``RowTree.fork) (toTypeExpr α) (toExpr left) (toExpr right)
        (quoteIndex xs fuel first left) (quoteIndex xs fuel (first+left) right)

private def indexedExpr (f : TableFile) : Expr :=
  let a := f.table.leaves
  let b := f.table.nodes
  let w := f.table.whites
  mkAppN (mkConst ``IndexedFile.mk) #[toExpr a.size,toExpr b.size,toExpr w.size,
    quoteIndex a a.size 0 a.size,quoteIndex b b.size 0 b.size,quoteIndex w w.size 0 w.size,
    toExpr f.root,toExpr f.rootRef]

private def embedTable (atSyntax : Syntax) (input : String) (indexed : Bool := false) : TermElabM Expr := do
  match prepareTable input with
  | .error e => throwErrorAt atSyntax "{e}"
  | .ok f =>
    let f := selectMatches f
    return if indexed then indexedExpr f else toExpr f

/-- Embed the records of a table supplied as a string literal. -/
elab "sw_table_text% " input:str : term => embedTable input input.getString

elab "sw_indexed_text% " input:str : term => embedTable input input.getString true

/-- Embed an indexed certificate as literal data. For example,
    `def f : TableFile := sw_table% "../tables_new/A4air_b6_B6.table"`.
    File IO and witness search finish at elaboration. The kernel replays the
    resulting data in `f.sound (by decide +kernel)`. -/
elab "sw_table% " path:str : term => do
  let src := System.FilePath.mk (← readThe Core.Context).fileName
  let dir := src.parent.getD "."
  embedTable path (← IO.FS.readFile (dir / path.getString))

/-- Certify a file using separate kernel decisions for contiguous row blocks.
    For example, `sw_certify a14 from "../tables_19/A1_4.table" blocks_of 8`
    declares `a14.file`, `a14.checked` and the root win theorem `a14`. -/
elab "sw_certify " result:ident " from " path:str " blocks_of " block:num : command => do
  let width := block.getNat
  if width = 0 then throwErrorAt block "a replay block must contain at least one row"
  let src := System.FilePath.mk (← getFileName)
  let input ← IO.FS.readFile (src.parent.getD "." / path.getString)
  let raw ← match parseTable input with
    | .ok r => pure r
    | .error e => throwErrorAt path "{e}"
  let count := raw.leaves.size + raw.nodes.size + raw.whites.size
  -- The compiler also traverses the complete literal to emit the file data.
  -- Keep its recursion allowance local to the generated declarations.
  let depth := max (maxRecDepth.get (← getOptions)) (16*count+2048)
  Lean.Elab.Command.withScope (fun sc => {sc with opts := maxRecDepth.set sc.opts depth}) do
    let index := mkIdent (result.getId.str "rows")
    let file := mkIdent (result.getId.str "file")
    let checked := mkIdent (result.getId.str "checked")
    let literal := Syntax.mkStrLit input
    Lean.Elab.Command.elabCommand (← `(def $index : IndexedFile := sw_indexed_text% $literal))
    Lean.Elab.Command.elabCommand (← `(def $file : TableFile := IndexedFile.file $index))
    let numeral (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
    let mut lengths : Array (TSyntax `term) := #[]
    let mut parts : Array Ident := #[]
    for i in [:(count+width-1)/width] do
      let start := i*width
      let first := numeral start
      let len := numeral (min width (count-start))
      let part := mkIdent (result.getId.str s!"block_{i}")
      Lean.Elab.Command.elabCommand (← `(private theorem $part :
        SWTable.checkBlock (TableFile.table $file) $first $len = true :=
        IndexedFile.block_checked (s := $index) $first $len (by decide +kernel)))
      lengths := lengths.push len
      parts := parts.push part
    let mut proof ← `(True.intro)
    for part in parts.reverse do proof ← `(And.intro $part $proof)
    Lean.Elab.Command.elabCommand (← `(theorem $checked : SWTable.check (TableFile.table $file) = true :=
      IndexedFile.checkOfBlocks (s := $index) [$[$lengths],*] (by decide +kernel) $proof))
    Lean.Elab.Command.elabCommand (← `(theorem $result :
      SW.WWin (RootRef.whiteTurn (TableFile.rootRef $file)) (Rep.pos (TableFile.root $file)) :=
      TableFile.sound (f := $file) (Bool.and_eq_true_iff.mpr
          ⟨IndexedFile.root_checked (s := $index) (by decide +kernel),$checked⟩)))

/-- All prefixes of the given length over `[0, base)`, in lexicographic order. -/
private def slicePrefixes (bases : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (slicePrefixes bases n).flatMap fun p =>
      (List.range (bases.getD n 1)).map fun x => p ++ [x]

/-- Per-coordinate digit ranges `tightK g r + 1` of a chart. -/
private def chartBases (p : Rep) (marks : List Rank) : List Nat :=
  (List.range marks.length).map fun j => chartBase p (.chart marks (.pool [])) j

/-- Boxed boards a leaf certificate asks the kernel to replay. -/
private def certBoards (p : Rep) : LeafCert → Nat
  | .point _ => 1
  | .chart marks _ => (chartBases p marks).foldl (· * ·) 1
  | .fork _ _ l r => certBoards p l + certBoards p r

/-- How a leaf row is sliced: its digit ranges and the number of fixed leading
    coordinates, chosen so that each slice holds at most `limit` boards. -/
private def slicePlan (p : Rep) (limit : Nat) : Option (List Nat × Nat) :=
  match leafWitness p with
  | .chart marks _ =>
    let bases := chartBases p marks
    let k := bases.length
    let size (d : Nat) := (bases.drop d).foldl (· * ·) 1
    if size 0 ≤ limit then none
    else some (bases, ((List.range (k+1)).find? fun d => size d ≤ limit).getD k)
  | _ => none

/-- Like `sw_certify`, but a leaf row whose box holds more than `slices_of`
    boards is proved slice by slice: one kernel decision per prefix of its
    leading coordinates, assembled by `IndexedFile.rowSlice_split`. Ordinary rows
    are packed into blocks of at most `blocks_of` rows and `slices_of` boxed
    boards. Each kernel decision then replays at most `slices_of` boards, which
    bounds peak memory (times the number of elaboration threads).
    For example, `sw_certify_sliced a14 from "A1_4.table" blocks_of 8 slices_of 32`. -/
elab "sw_certify_sliced " result:ident " from " path:str " blocks_of " block:num
    " slices_of " slice:num : command => do
  let width := block.getNat
  let limit := slice.getNat
  if width = 0 then throwErrorAt block "a replay block must contain at least one row"
  if limit = 0 then throwErrorAt slice "a slice must contain at least one board"
  let src := System.FilePath.mk (← getFileName)
  let input ← IO.FS.readFile (src.parent.getD "." / path.getString)
  let raw ← match parseTable input with
    | .ok r => pure r
    | .error e => throwErrorAt path "{e}"
  let count := raw.leaves.size + raw.nodes.size + raw.whites.size
  let depth := max (maxRecDepth.get (← getOptions)) (16*count+2048)
  Lean.Elab.Command.withScope (fun sc => {sc with opts := maxRecDepth.set sc.opts depth}) do
    let index := mkIdent (result.getId.str "rows")
    let file := mkIdent (result.getId.str "file")
    let checked := mkIdent (result.getId.str "checked")
    let literal := Syntax.mkStrLit input
    Lean.Elab.Command.elabCommand (← `(def $index : IndexedFile := sw_indexed_text% $literal))
    Lean.Elab.Command.elabCommand (← `(def $file : TableFile := IndexedFile.file $index))
    let numeral (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
    let listStx (xs : List Nat) : Lean.Elab.Command.CommandElabM (TSyntax `term) := do
      let arr : Array (TSyntax `term) := xs.toArray.map numeral
      `([$arr,*])
    let mut lengths : Array (TSyntax `term) := #[]
    let mut parts : Array Ident := #[]
    let mut blockNo := 0
    let mut start := 0
    let mut weight := 0
    for row in [:count+1] do
      let leaf := if row < raw.leaves.size then raw.leaves[row]? else none
      let sliced := leaf.bind fun p => slicePlan p limit
      let cost := match leaf with
        | some p => certBoards p (leafWitness p)
        | none => 1
      -- close the open block before a sliced row, at the end, or when it is full
      if row > start && (row = count || sliced.isSome || row - start ≥ width ||
          weight + cost > limit) then
        let len := row - start
        let part := mkIdent (result.getId.str s!"block_{blockNo}")
        Lean.Elab.Command.elabCommand (← `(private theorem $part :
          SWTable.checkBlock (TableFile.table $file) $(numeral start) $(numeral len) = true :=
          IndexedFile.block_checked (s := $index) $(numeral start) $(numeral len) (by decide +kernel)))
        lengths := lengths.push (numeral len)
        parts := parts.push part
        blockNo := blockNo + 1
        start := row
        weight := 0
      if let some (bases, d) := sliced then
        let name (pre : List Nat) : Ident :=
          mkIdent (result.getId.str s!"slice_{row}{String.join (pre.map fun x => s!"_{x}")}")
        for pre in slicePrefixes bases d do
          let preStx ← listStx pre
          Lean.Elab.Command.elabCommand (← `(private theorem $(name pre) :
            IndexedFile.rowSlice $index $(numeral row) $preStx = true := by decide +kernel))
        for lvl in (List.range d).reverse do
          for pre in slicePrefixes bases lvl do
            let preStx ← listStx pre
            let mut proof ← `(True.intro)
            for x in (List.range (bases.getD lvl 1)).reverse do
              proof ← `(And.intro $(name (pre ++ [x])) $proof)
            Lean.Elab.Command.elabCommand (← `(private theorem $(name pre) :
              IndexedFile.rowSlice $index $(numeral row) $preStx = true :=
              IndexedFile.rowSlice_split $(numeral (bases.getD lvl 1)) (by decide +kernel)
                (by decide +kernel) $proof))
        let part := mkIdent (result.getId.str s!"block_{blockNo}")
        Lean.Elab.Command.elabCommand (← `(private theorem $part :
          SWTable.checkBlock (TableFile.table $file) $(numeral row) 1 = true :=
          IndexedFile.sliced_block (by decide +kernel) $(name [])))
        lengths := lengths.push (numeral 1)
        parts := parts.push part
        blockNo := blockNo + 1
        start := row + 1
      else if row < count then
        weight := weight + cost
    let mut proof ← `(True.intro)
    for part in parts.reverse do proof ← `(And.intro $part $proof)
    Lean.Elab.Command.elabCommand (← `(theorem $checked : SWTable.check (TableFile.table $file) = true :=
      IndexedFile.checkOfBlocks (s := $index) [$[$lengths],*] (by decide +kernel) $proof))
    Lean.Elab.Command.elabCommand (← `(theorem $result :
      SW.WWin (RootRef.whiteTurn (TableFile.rootRef $file)) (Rep.pos (TableFile.root $file)) :=
      TableFile.sound (f := $file) (Bool.and_eq_true_iff.mpr
          ⟨IndexedFile.root_checked (s := $index) (by decide +kernel),$checked⟩)))

end

end PairLeaf180.AllEven

/-- Run with lake env lean --run SWTableChecker.lean FILE.table [...]. -/
def main (files : List String) : IO UInt32 := do
  let mut result := 0
  for name in files do
    let start ← IO.monoMsNow
    match PairLeaf180.AllEven.prepareTable (← IO.FS.readFile name) with
    | .error e =>
      IO.eprintln s!"{name} rejected ({e})"
      result := 1
    | .ok f =>
      let ok := f.check
      let t := f.table
      IO.println s!"{name}  TB {t.nodes.size+t.leaves.size} ({t.leaves.size} leaves)  TW {t.whites.size}  check {ok}  {(← IO.monoMsNow)-start} ms"
      unless ok do result := 1
  return result

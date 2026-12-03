import SWTableChecker

namespace PairLeaf180.ForcedWindowCone
open SW AllEven
open Complete (posToBoard6)
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

-- These existing packed operations and their proofs belong to the pinned checker object.
open Lean Elab Command in
run_cmd
  for s in [`allowedRanksP,`allowedRanksP_eq,`warp_law,`fitsP,`fitsP_eq,`legalP,`legalP_iff,
    `leafPool,`indexedExpr,`selectCharts,`IndexedFile.row_eq,`RowTree.rows,`RowTree.size_rows,
    `RowTree.lookup_rows,`blackCheck,`whiteCheck,`blackCheckWithP_eq,`whiteCheckWithP_eq,
    `rep_ok,`array_all,`variant_stack,`zip_ok,`fourCheck_spec,`link_ok,`coneStacks,
    `pairOrients,`pairOrients_mem,`orientations_mem,`vector_val,`matchingCheck,`matchingCheckWithSpec,
    `matchingCheckP_eq,`pointCheckP_eq,`maskFour_spec,`full_bit,`candidate_bit,`force_bit,`line_bit,
    `lineCheck,`validHits,`lowBit,`lowBits,`forceMask,`candidateMask,`lineMask,`masks,`orientations,
    `finiteBoard_packed,`finiteBoard_eq,`boxEntry,`boxEntryAt,`boxSlice,`tightVectors,`packedBoxSlice_eq,
    `frame_series,`expand,`expand_length,`levels,`makeFrame,`chartValid,`chartValidP,`chartValidP_iff,
    `coversRanks,`coversRanks_iff,`repFitsDec,`chartLeafCheck,`checkCharts,`allowedCheckP,`allowedCheckP_iff,
    `IndexedFile.checkRow,`MatchBook.atIndex,`matchingCheckP,`pointCheckP,`packedBoxSlice,`airRank] do
    let n := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    if (← getEnv).contains n then modifyEnv fun env => addAlias env (`PairLeaf180.ForcedWindowCone ++ s) n
  for (short,field) in [(`warpLoc,`WarpLaw.location),(`warpGap,`WarpLaw.gap),(`warpOrig,`WarpLaw.original)] do
    modifyEnv fun env => addAlias env (`PairLeaf180.ForcedWindowCone ++ short)
      (mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ field))

private def bitset (f : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => 2 * bitset f xs + (f x).toNat

private theorem get_bitset (f : α → Bool) (ks : List α) (i : Fin ks.length) :
    (bitset f ks).testBit i.val = f (ks.get i) := by
  induction ks with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases i using Fin.cases with
    | zero => cases e : f a <;> simp [bitset,e,Nat.testBit_eq_decide_div_mod_eq]
    | succ j =>
      change (2*bitset f as+(f a).toNat).testBit (j.val+1) = _
      rw [Nat.testBit_succ]
      have h : (2*bitset f as+(f a).toNat)/2 = bitset f as := by cases f a <;> simp <;> omega
      rw [h]; exact ih j

structure Endpoint where
  base : Int
  mask : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

private def weight (world : List Nat) (m : Nat) := world.countP m.testBit
private def Endpoint.val (s : Endpoint) (w : List Nat) : Int := s.base + (weight w s.mask : Nat)
private def Endpoint.plus (s : Endpoint) (k : Int) : Endpoint := ⟨s.base+k,s.mask⟩
private theorem plus_val (s : Endpoint) (k) (w) : (s.plus k).val w = s.val w+k := by
  simp [Endpoint.plus,Endpoint.val]; omega

private def subset (a b : Nat) := (a &&& b) == a
private theorem weight_mono {a b} (h : subset a b = true) (w) : weight w a ≤ weight w b := by
  have eq := of_decide_eq_true (show decide ((a &&& b) = a) = true from h)
  have step (i : Nat) : a.testBit i = true → b.testBit i = true := by
    have bit := congrArg (fun x : Nat => x.testBit i) eq
    simp only [Nat.testBit_and] at bit
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  induction w with
  | nil => simp [weight]
  | cons x xs ih =>
    change (x::xs).countP _ ≤ (x::xs).countP _
    change xs.countP _ ≤ xs.countP _ at ih
    rw [List.countP_cons,List.countP_cons]
    cases ha : a.testBit x <;> cases hb : b.testBit x <;> simp_all <;> omega

private def epLE (a b : Endpoint) := decide (a.base ≤ b.base) && subset a.mask b.mask
private theorem epLE_ok {a b} (h : epLE a b = true) (w) : a.val w ≤ b.val w := by
  obtain ⟨base,coeff⟩ := Bool.and_eq_true_iff.mp h
  have := weight_mono coeff w
  have := of_decide_eq_true base
  unfold Endpoint.val
  omega

inductive Kind where | black | white | lower | upper | cross
  deriving DecidableEq, Repr, Inhabited

structure Span where
  kind : Kind
  lo : Endpoint
  hi : Endpoint
  deriving Repr, Inhabited

private def Span.atRow (s : Span) (w : List Nat) (y : Int) := s.lo.val w ≤ y ∧ y < s.hi.val w
private def InSpans (ss : List Span) (w : List Nat) (t : Kind) (y : Int) :=
  ∃ s ∈ ss, s.kind=t ∧ s.atRow w y

private def glue (s : Span) : List Span → List Span
  | [] => [s]
  | t::ts =>
    if s.kind=t.kind ∧ s.hi=t.lo ∧ epLE s.lo s.hi ∧ epLE t.lo t.hi then
      ⟨s.kind,s.lo,t.hi⟩::ts else s::t::ts

private theorem glue_ok (s) (ss) (w) (k) (y) :
    InSpans (glue s ss) w k y ↔ InSpans (s::ss) w k y := by
  cases ss with
  | nil => rfl
  | cons t ts =>
    simp only [glue]
    split
    next h =>
      obtain ⟨hk,he,hs,ht⟩ := h
      have ls := epLE_ok hs w
      have lt := epLE_ok ht w
      simp only [InSpans,List.mem_cons,exists_eq_or_imp,Span.atRow] at *
      rw [← he] at lt ⊢
      rw [← hk]
      grind
    next => rfl

private def compact (ss : List Span) := ss.foldr glue []
private theorem compact_ok (ss) (w) (k) (y) : InSpans (compact ss) w k y ↔ InSpans ss w k y := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change InSpans (glue s (compact ss)) _ _ _ ↔ _
    rw [glue_ok]
    simpa only [InSpans,List.mem_cons,exists_eq_or_imp] using
      (or_congr_right (a := s.kind=k ∧ s.atRow w y) ih)

private def cuts (ks : List Rank) (c : Col) (j : Nat) :=
  bitset (fun k : Rank => decide (k c ≤ j)) ks
private def stoneEdge (ks : List Rank) (c : Col) (e i : Nat) : Endpoint :=
  ⟨i,cuts ks c (2*i+e)⟩
private def stoneSlot (p : Rep) (ks : List Rank) (c : Col) (e i : Nat) : Span :=
  ⟨if (p.cols c).black.testBit (2*i+e) then .black else .white,
   stoneEdge ks c e i,stoneEdge ks c e (i+1)⟩
private def rawSpans (p : Rep) (ks : List Rank) (c : Col) (e : Nat) : List Span :=
  let n := (p.cols c).len
  let cap : Endpoint := ⟨p.h/2,bitset (fun _ => true) ks⟩
  let top := cuts ks c n
  let air : Span := ⟨if e=0 then .lower else .upper,⟨(n+1)/2,top⟩,cap⟩
  let xs := (List.range ((n+1-e)/2)).map (stoneSlot p ks c e)
  if e=1 ∧ n%2=1 then xs ++ [⟨.cross,⟨n/2,top⟩,⟨n/2+1,top⟩⟩,air] else xs ++ [air]

private def CellKind (H : Nat) (b : Board6) (c : Col) (y : Nat) : Kind → Prop
  | .black => isBlackStone b c y
  | .white => isWhiteStone b c y
  | .upper => isUpperVert H b c y
  | .lower => isLowerVert H b c y
  | .cross => isCrossCell b c y

private theorem count_bits (ks : List α) (f : α → Bool) (ix : List (Fin ks.length)) :
    weight (ix.map Fin.val) (bitset f ks) = (ix.map ks.get).countP f := by
  induction ix with
  | nil => rfl
  | cons i is ih =>
    unfold weight at *
    simp only [List.map_cons,List.countP_cons,get_bitset,ih]

private theorem loc (ks : List Rank) (ix : List (Fin ks.length)) (c : Col) (j : Nat) :
    (warp (profile c (ix.map ks.get))).push (j+1) =
      j+1+2*weight (ix.map Fin.val) (cuts ks c j) := by
  rw [warpLoc (warp_law _),cuts,count_bits]
  simp [profile,List.countP_map,Function.comp_def,Nat.lt_succ_iff]

private theorem atStone (ks : List Rank) (ix : List (Fin ks.length)) (c : Col)
    (e i y : Nat) (h : (stoneEdge ks c e i).val (ix.map Fin.val) ≤ (y : Int))
    (u : (y : Int) < (stoneEdge ks c e (i+1)).val (ix.map Fin.val)) :
    (warp (profile c (ix.map ks.get))).pull (2*y+e+1) = 2*i+e+1 := by
  let w := warp (profile c (ix.map ks.get))
  let j := 2*i+e
  let z := 2*y+e+1
  have law := warp_law (profile c (ix.map ks.get))
  have a := loc ks ix c j
  have b := loc ks ix c (2*(i+1)+e)
  have d := loc ks ix c (j+1)
  change w.push _ = _ at a b d
  simp only [stoneEdge,Endpoint.val] at h u
  have low : w.push (j+1) ≤ z := by dsimp [j,z] at *; omega
  have high : z < w.push (j+3) := by
    rw [show j+3=2*(i+1)+e+1 by dsimp [j]; omega,b]; dsimp [z]; omega
  change w.pull z = j+1
  rcases Nat.eq_or_lt_of_le low with eq | lt
  · rw [←eq]; exact warpOrig law _
  · by_cases l : z < w.push (j+2)
    · rw [warpGap law (j+1) z lt l,ite_eq_left (by dsimp [j,z]; omega)]
    · change w.push (j+2) = j+2+2*_ at d
      have neq : z ≠ w.push (j+2) := by rw [d]; dsimp [j,z]; omega
      have mid : w.push (j+2) < z := by omega
      rw [warpGap law (j+2) z mid high,ite_eq_right (by dsimp [j,z]; omega)]
      omega

private theorem findSlot (f : Nat → Nat) (zero : f 0=0) (grows : ∀ i, i≤f i) (y : Nat) :
    ∃ i, f i ≤ y ∧ y < f (i+1) := by
  suffices aux : ∀ k, y < f k → ∃ i, f i ≤ y ∧ y < f (i+1) from
    aux (y+1) (by have := grows (y+1); omega)
  intro k
  induction k with
  | zero => omega
  | succ k ih => intro h; by_cases lt : y < f k <;> first | exact ih lt | exact ⟨k,by omega,h⟩

private theorem chooseIndices (ks xs : List α) (h : ∀ k ∈ xs, k ∈ ks) :
    ∃ ix : List (Fin ks.length), ix.map ks.get = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons k xs ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (h k (by simp))
    obtain ⟨is,his⟩ := ih (fun a ha => h a (by simp [ha]))
    exact ⟨i::is,by change ks.get i :: is.map ks.get = k::xs; rw [hi,his]⟩

private theorem weight_all (ks : List α) (ix : List (Fin ks.length)) :
    weight (ix.map Fin.val) (bitset (fun _ => true) ks) = ix.length := by
  rw [count_bits]; simp

private theorem weight_threshold (ks : List Rank) (ix : List (Fin ks.length)) (c) {a b : Nat}
    (h : a ≤ b) : weight (ix.map Fin.val) (cuts ks c a) ≤ weight (ix.map Fin.val) (cuts ks c b) := by
  simp only [cuts,count_bits,List.countP_map]
  induction ix with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    simp only [List.countP_cons,Function.comp_apply,decide_eq_true_eq]
    split <;> split <;> omega

private def stoneCount (n e : Nat) := (n+1-e)/2

private theorem raw_ok (p : Rep) (ks : List Rank) (ix : List (Fin ks.length))
    (he : p.h%2=0) (valid : ∀ i ∈ ix, Allowed p.pos (ks.get i))
    (c : Col) (e y : Nat) (par : e<2) (k : Kind) :
    InSpans (rawSpans p ks c e) (ix.map Fin.val) k (y : Int) ↔
    CellKind (series p.pos (ix.map ks.get)).h (posToBoard6 (series p.pos (ix.map ks.get)))
      c (2*y+e) k := by
  let w := ix.map Fin.val
  let q := series p.pos (ix.map ks.get)
  let b := posToBoard6 q
  let n := (p.cols c).len
  let add := fun j => weight w (cuts ks c j)
  let edge := fun i => i + add (2*i+e)
  have height : q.h = p.h+2*ix.length := by simp [q,series,Rep.pos,Complete.board6ToPos]; rfl
  have top : b.ht c = n+2*add n := by
    change (warp (profile c (ix.map ks.get))).push (n+1)-1 = _
    rw [loc]; dsimp [add,w]; omega
  have zero : edge 0=0 := by
    have z : (ix.map ks.get).countP (fun x => decide (x c ≤ e))=0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,bd⟩ := valid i hi
      have := (bd.band c).2.1
      intro yes
      have small : ks.get i c ≤ e := of_decide_eq_true yes
      omega
    simpa [edge,add,w,cuts,count_bits] using z
  have path : Cone p.pos q := cone_series.mpr ⟨_,fun _ h => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact valid i hi,rfl⟩
  have stack := coneStacks path (Complete.board6ToPos_stacks _ _) c
  have info {i : Nat} (lt : 2*i+e<n) (bounds : edge i ≤ y ∧ y < edge (i+1)) :
      2*y+e < b.ht c ∧ b.stoneB c (2*y+e)=(p.cols c).black.testBit (2*i+e) := by
    have bds : (stoneEdge ks c e i).val w ≤ (y : Int) ∧ (y : Int) < (stoneEdge ks c e (i+1)).val w := by
      dsimp [edge,add,stoneEdge,Endpoint.val] at bounds ⊢; omega
    have pull := atStone ks ix c e i y bds.1 bds.2
    have read : (q.col c).read (2*y+e+1) = .stone (!(p.cols c).black.testBit (2*i+e)) := by
      change (p.pos.col c).read ((warp (profile c (ix.map ks.get))).pull _) = _
      rw [pull]
      change (if 2*i+e < (p.cols c).len then Cell.stone (!(p.cols c).black.testBit (2*i+e)) else Cell.air) = _
      rw [ite_eq_left lt]
    constructor
    · have : 2*y+e+1 < (q.col c).top := Nat.lt_of_not_ge fun big => by
        have := stack.air _ big; simp_all
      change _ < (q.col c).top-1
      omega
    · change decide ((q.col c).read _ = _) = _
      rw [read]; cases (p.cols c).black.testBit (2*i+e) <;> decide
  let stones := (List.range (stoneCount n e)).map (stoneSlot p ks c e)
  have material : InSpans stones w k y ↔
      (k=.black ∧ isBlackStone b c (2*y+e)) ∨ (k=.white ∧ isWhiteStone b c (2*y+e)) := by
    constructor
    · rintro ⟨s,hs,tag,bds⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      have hi := List.mem_range.mp hi
      have lt : 2*i+e<n := by unfold stoneCount at hi; omega
      have bb : edge i ≤ y ∧ y < edge (i+1) := by
        dsimp [edge,add,Span.atRow,stoneSlot,stoneEdge,Endpoint.val] at bds ⊢; omega
      have ⟨g,ink⟩ := info lt bb
      cases col : (p.cols c).black.testBit (2*i+e) <;> simp_all [stoneSlot,isWhiteStone,isBlackStone]
    · intro which
      have g : 2*y+e < b.ht c := which.elim (fun a => a.2.1) (fun a => a.2.1)
      obtain ⟨i,lo,hi⟩ := findSlot edge zero (fun _ => Nat.le_add_right ..) y
      have lt : 2*i+e<n := by
        apply Nat.lt_of_not_ge
        intro bad
        have := weight_threshold ks ix c bad
        change add n ≤ add (2*i+e) at this
        rw [top] at g; dsimp [edge] at lo; omega
      have ⟨_,ink⟩ := info lt ⟨lo,hi⟩
      refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold stoneCount; omega),rfl⟩,?_,?_⟩
      · cases col : (p.cols c).black.testBit (2*i+e) <;> simp_all [stoneSlot,isWhiteStone,isBlackStone]
      · dsimp [Span.atRow,stoneSlot,stoneEdge,Endpoint.val,edge,add] at lo hi ⊢; omega
  change InSpans _ w k y ↔ CellKind q.h b c (2*y+e) k
  have app (ss ts : List Span) : InSpans (ss++ts) w k y ↔ InSpans ss w k y ∨ InSpans ts w k y := by
    simp only [InSpans,List.mem_append]; grind
  simp only [rawSpans]
  change InSpans (if e=1 ∧ n%2=1 then stones ++ _ else stones ++ _) _ _ _ ↔ _
  split <;> rename_i h
  all_goals
    rw [app,material]
    simp only [InSpans,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
      Span.atRow,Endpoint.val]
    cases k <;> by_cases ev : e=0 <;> simp_all [CellKind,isUpperVert,isLowerVert,isCrossCell,
      isBlackStone,isWhiteStone,add,w,n,weight_all] <;> omega

private abbrev Slots := Fin 4
private def slots := List.finRange 4
private theorem inSlots (i : Slots) : i ∈ slots := List.mem_finRange i
private def quad (s t u v : α) (i : Slots) : α := match i.val with
  | 0 => s | 1 => t | 2 => u | _ => v
private theorem quad_eta (f : Slots → α) : quad (f 0) (f 1) (f 2) (f 3)=f := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => omega
private def products4 (v : Slots → List α) := (v 0).flatMap fun a =>
  (v 1).flatMap fun b => (v 2).flatMap fun c => (v 3).map fun d => quad a b c d
private theorem products4_mem (v : Slots → List α) (f : Slots → α) :
    f ∈ products4 v ↔ ∀ i, f i ∈ v i := by
  simp only [products4,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ ⟨i,hi⟩
    match i with
    | 0 => exact ha | 1 => exact hb | 2 => exact hc | 3 => exact hd | n+4 => omega
  · intro h; exact ⟨_,h 0,_,h 1,_,h 2,_,h 3,quad_eta f⟩

private structure Ray where
  line : Encoding.Line
  parity : Fin 2
  cell : Slots → Span

private def origin : Endpoint := ⟨0,0⟩
private theorem origin_val (w) : origin.val w=0 := by simp [origin,Endpoint.val,weight]
private def Ray.delta (r : Ray) (i) := (r.parity.val+r.line.dy i)/2
private def Ray.lows (r : Ray) := origin :: slots.map fun i => (r.cell i).lo.plus (-(r.delta i : Int))
private def Ray.highs (r : Ray) := slots.map fun i => (r.cell i).hi.plus (-(r.delta i : Int)-1)
private def Realized (ls us : List Endpoint) (w : List Nat) (t : Int) :=
  (∀ l ∈ ls, l.val w ≤ t) ∧ ∀ u ∈ us, t ≤ u.val w

private theorem realized_iff (r : Ray) (w t) : Realized r.lows r.highs w t ↔
    0 ≤ t ∧ ∀ i, (r.cell i).atRow w (t+(r.delta i : Int)) := by
  simp only [Realized,Ray.lows,Ray.highs,List.forall_mem_cons,List.forall_mem_map,origin_val,
    plus_val,Span.atRow,inSlots,true_implies]
  grind

private def possible (r : Ray) := !(r.lows.any fun l => r.highs.any fun u => epLE (u.plus 1) l)
private theorem possible_ok {r : Ray} {w t} (h : Realized r.lows r.highs w t) : possible r=true := by
  rw [possible,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro pos
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp pos
  obtain ⟨u,hu,hyp⟩ := List.any_eq_true.mp yes
  have a := epLE_ok hyp w
  rw [plus_val] at a
  have := h.1 l hl; have := h.2 u hu; omega

private def Book := Col → Nat → List Span
private def rays (book : Book) (allow : Kind → Bool) : List Ray :=
  Encoding.lines.xs.flatMap fun a => (List.finRange 2).flatMap fun e =>
    ((products4 fun i => (book (a.col i) ((e.val+a.dy i)%2)).filter (fun s => allow s.kind)).map
      (fun v => Ray.mk a e v)).filter possible
private theorem ray_mem (book : Book) (allow) (r : Ray) :
    r ∈ rays book allow ↔
    (∀ i, r.cell i ∈ book (r.line.col i) ((r.parity.val+r.line.dy i)%2) ∧ allow (r.cell i).kind=true) ∧ possible r=true := by
  simp only [rays,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_finRange,true_and,
    products4_mem]
  constructor
  · rintro ⟨a,_,e,⟨v,h,rfl⟩,p⟩
    exact ⟨h,p⟩
  · rintro ⟨h,p⟩
    exact ⟨r.line,Encoding.lines.mem _,r.parity,⟨r.cell,h,rfl⟩,p⟩

private def isDark : Kind → Bool | .black | .lower | .cross => true | _ => false
private def isLight : Kind → Bool | .white | .upper | .cross => true | _ => false
private def airCell (k : Kind) := k != .black
private def active (r : Ray) (o : Col → Bool) (white : Bool) := slots.all fun i =>
  (r.cell i).kind != .cross || o (r.line.col i) == white

private def relativeLE (a b : Endpoint) (ls us : List Endpoint) :=
  epLE a b || ls.any fun l => subset a.mask l.mask && us.any fun u =>
    subset u.mask b.mask && decide (a.base-l.base+u.base ≤ b.base)
private theorem relative_ok {a b ls us w t} (h : relativeLE a b ls us=true)
    (r : Realized ls us w t) : a.val w ≤ b.val w := by
  rcases Bool.or_eq_true_iff.mp h with direct | path
  · exact epLE_ok direct _
  · obtain ⟨l,hl,links⟩ := List.any_eq_true.mp path
    obtain ⟨al,us'⟩ := Bool.and_eq_true_iff.mp links
    obtain ⟨u,hu,hp⟩ := List.any_eq_true.mp us'
    obtain ⟨ub,d⟩ := Bool.and_eq_true_iff.mp hp
    have := weight_mono al w; have := weight_mono ub w
    have := of_decide_eq_true d; have := r.1 l hl; have := r.2 u hu
    unfold Endpoint.val at *; omega

private def meet (ls us : List Endpoint) :=
  ls.all fun l => us.all (epLE l)
private def meetWith (ls us bl bu : List Endpoint) :=
  ls.all fun l => us.all fun u => relativeLE l u bl bu
private def peak (w : List Nat) (ls : List Endpoint) := ls.foldr (fun l z => max (l.val w) z) 0
private theorem peak_spec (w ls) :
    (0 ≤ peak w ls ∧ ∀ l ∈ ls, l.val w ≤ peak w ls) ∧
    (∀ z, 0≤z → (∀ l ∈ ls, l.val w ≤ z) → peak w ls ≤ z) := by
  induction ls with
  | nil => simp [peak]
  | cons a ls ih =>
    change (0 ≤ max _ (peak w ls) ∧ _) ∧ _
    simp only [peak,List.foldr_cons,List.forall_mem_cons] at *
    grind

private theorem realized_peak {r : Ray} {w} (h : ∀ l ∈ r.lows, ∀ u ∈ r.highs, l.val w ≤ u.val w) :
    Realized r.lows r.highs w (peak w r.lows) := by
  have spec := peak_spec w r.lows
  exact ⟨spec.1.2,fun u hu => spec.2 _ (by simpa only [origin_val] using h origin (by simp [Ray.lows]) u hu)
    (fun l hl => h l hl u hu)⟩

private def gravity (b : Ray) (last : Slots) := airCell (b.cell last).kind &&
  slots.all fun i => !(airCell (b.cell i).kind && b.line.col i == b.line.col last &&
    decide (b.line.dy last < b.line.dy i))

private def before (ls bl : List Endpoint) (d : Int) :=
  ls.all fun l => bl.any fun a => epLE l (a.plus d)
private theorem before_ok {r : Ray} {bl bu w t d}
    (h : before r.lows bl d=true) (black : Realized bl bu w t) : peak w r.lows ≤ t+d := by
  have each (l) (hl : l ∈ r.lows) : l.val w ≤ t+d := by
    obtain ⟨a,ha,le⟩ := List.any_eq_true.mp (List.all_eq_true.mp h l hl)
    have bound := epLE_ok le w; rw [plus_val] at bound
    have := black.1 a ha; omega
  exact (peak_spec w r.lows).2 _ (by simpa only [origin_val] using each origin (by simp [Ray.lows])) each

private def limit (b r : Ray) (k i last : Slots) : Int :=
  ((b.parity.val : Int)+b.line.dy k+
    (if k != last && (b.cell k).kind == .lower then 1 else -1)-
    r.parity.val-r.line.dy i)/2

private def forcedSlot (m : Partners) (b r : Ray) (last i : Slots) : Bool :=
  let c := r.line.col i
  match (r.cell i).kind with
  | .white => true
  | .upper => slots.any fun k => b.line.col k == c && airCell (b.cell k).kind &&
      before r.lows b.lows (limit b r k i last)
  | .cross => slots.any fun k => (b.line.col k == c || b.line.col k == m c) &&
      ((b.cell k).kind == .lower || ((b.cell k).kind == .cross && k != last))
  | _ => false

private def answers (m : Partners) (b r : Ray) (last : Slots) :=
  meetWith r.lows r.highs b.lows b.highs && slots.all (forcedSlot m b r last)
private def orientationCheck (m : Partners) (dark white : List Ray) (o : Col → Bool) :=
  let ws := white.filter (fun r => active r o true)
  ws.any (fun r => meet r.lows r.highs) &&
    dark.all fun b => !active b o false ||
      (slots.any (fun i => airCell (b.cell i).kind) &&
       slots.all fun last => !gravity b last || ws.any fun r => answers m b r last)

private def Describes (book : Book) (w : List Nat) (H : Nat) (b : Board6) :=
  ∀ (c : Col) (e y : Nat) (k : Kind), e<2 →
    (InSpans (book c e) w k (y : Int) ↔ CellKind H b c (2*y+e) k)

private theorem ray_cells {r : Ray} {book allow w H b t} (desc : Describes book w H b)
    (mem : r ∈ rays book allow) (h : Realized r.lows r.highs w (t : Nat)) (i : Slots) :
    CellKind H b (r.line.col i) (2*t+r.parity.val+r.line.dy i) (r.cell i).kind := by
  have choices := ((ray_mem book allow r).mp mem).1 i
  have bounds := ((realized_iff r w _).mp h).2 i
  have cell := (desc (r.line.col i) ((r.parity.val+r.line.dy i)%2) (t+r.delta i)
    (r.cell i).kind (by omega)).mp ⟨_,choices.1,rfl,by simpa only [Int.natCast_add] using bounds⟩
  have eq : 2*(t+r.delta i)+(r.parity.val+r.line.dy i)%2=2*t+r.parity.val+r.line.dy i := by
    unfold Ray.delta; omega
  rwa [eq] at cell

private theorem cross_active {r o x} (h : active r o x=true) {i : Slots}
    (k : (r.cell i).kind=.cross) : o (r.line.col i)=x := by
  simpa [k] using List.all_eq_true.mp h i (inSlots i)

private theorem airHeight {r : Ray} {book w H b t} (desc : Describes book w H b)
    (mem : r ∈ rays book isDark) (h : Realized r.lows r.highs w (t : Nat)) {i : Slots}
    (air : airCell (r.cell i).kind=true) : b.ht (r.line.col i) ≤ 2*t+r.parity.val+r.line.dy i := by
  have kind := ray_cells desc mem h i
  have dark := ((ray_mem book _ r).mp mem).1 i |>.2
  cases tag : (r.cell i).kind <;> simp [tag,airCell,isDark,CellKind,isCrossCell,isLowerVert] at * <;> omega

private theorem gravity_ok {r : Ray} {book w H b t last} (desc : Describes book w H b)
    (mem : r ∈ rays book isDark) (h : Realized r.lows r.highs w (t : Nat))
    (vg : ValidGravityLast b (r.line.win (2*t+r.parity.val)) last) : gravity r last=true := by
  obtain ⟨atLast,highest⟩ := vg
  simp only [Encoding.win_col,Encoding.win_row] at atLast highest
  apply Bool.and_eq_true_iff.mpr
  constructor
  · have c := ray_cells desc mem h last
    cases e : (r.cell last).kind <;> simp [e,airCell,CellKind,isBlackStone] at * <;> omega
  · apply List.all_eq_true.mpr
    intro i _
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨⟨air,col⟩,dy⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
    have := highest i (airHeight desc mem h air) (beq_iff_eq.mp col)
    have := of_decide_eq_true dy; omega

private theorem full_ok {r : Ray} {book w H b} {o} (desc : Describes book w H b)
    (mem : r ∈ rays book isLight) (activeW : active r o true=true) (ok : meet r.lows r.highs=true) :
    hasFourProp (Wfull H b o) := by
  have real := realized_peak (r := r) (w := w) fun l hl u hu =>
    epLE_ok (List.all_eq_true.mp (List.all_eq_true.mp ok l hl) u hu) w
  let t := (peak w r.lows).toNat
  have et : (t : Int)=peak w r.lows := Int.toNat_of_nonneg (peak_spec w r.lows).1.1
  have real' : Realized r.lows r.highs w (t : Int) := et ▸ real
  apply (Encoding.four_iff _).mpr
  refine ⟨2*t+r.parity.val,r.line,fun i => ?_⟩
  have c := ray_cells desc mem real' i
  have light := ((ray_mem book _ r).mp mem).1 i |>.2
  cases tag : (r.cell i).kind <;> simp [tag,isLight,CellKind] at light c
  · exact .inl c
  · exact .inr (.inl c)
  · exact .inr (.inr ⟨c,cross_active activeW tag⟩)

private theorem response_ok {bb wr : Ray} {book w H b o} {t : Nat} {last : Slots}
    (M : CrossPairing b) (desc : Describes book w H b)
    (bm : bb ∈ rays book isDark) (wm : wr ∈ rays book isLight) (aw : active wr o true=true)
    (br : Realized bb.lows bb.highs w (t : Int)) (ok : answers M.partner bb wr last=true) :
    hasFourProp (forcedWhite H b M o (bb.line.win (2*t+bb.parity.val)) last) := by
  obtain ⟨meets,all⟩ := Bool.and_eq_true_iff.mp ok
  have real := realized_peak (r := wr) (w := w) fun l hl u hu =>
    relative_ok (List.all_eq_true.mp (List.all_eq_true.mp meets l hl) u hu) br
  let z := (peak w wr.lows).toNat
  have ez : (z : Int)=peak w wr.lows := Int.toNat_of_nonneg (peak_spec w wr.lows).1.1
  have rr : Realized wr.lows wr.highs w (z : Int) := ez ▸ real
  apply (Encoding.four_iff _).mpr
  refine ⟨2*z+wr.parity.val,wr.line,fun i => ?_⟩
  have wc := ray_cells desc wm rr i
  have f := List.all_eq_true.mp all i (inSlots i)
  cases tag : (wr.cell i).kind <;> simp only [forcedSlot,tag,CellKind] at f wc
  case black => contradiction
  case lower => contradiction
  case white => exact .inl wc
  case upper =>
    obtain ⟨k,_,kp⟩ := List.any_eq_true.mp f
    obtain ⟨⟨col,air⟩,bound⟩ := Bool.and_eq_true_iff.mp kp |>.imp_left Bool.and_eq_true_iff.mp
    have col := beq_iff_eq.mp col
    have cut := before_ok (r := wr) bound br
    rw [←ez] at cut
    have high := airHeight desc bm br air
    have bc := ray_cells desc bm br k
    simp only [forcedWhite,Encoding.win_col,Encoding.win_row]
    refine .inr (.inl ⟨wc,k,col,col ▸ high,?_⟩)
    by_cases near : k ≠ last ∧ (bb.cell k).kind=.lower
    · obtain ⟨ne,lo⟩ := near
      simp only [limit,bne_iff_ne.mpr ne,lo,beq_self_eq_true,Bool.and_self,↓reduceIte] at cut
      rw [lo] at bc
      exact .inr ⟨ne,col ▸ bc.1,by omega⟩
    · have off : (k != last && (bb.cell k).kind == .lower)=false := by simpa using near
      simp only [limit,off,Bool.false_eq_true,↓reduceIte] at cut
      exact .inl (by omega)
  case cross =>
    obtain ⟨k,_,kp⟩ := List.any_eq_true.mp f
    obtain ⟨side,why⟩ := Bool.and_eq_true_iff.mp kp
    have side : bb.line.col k=wr.line.col i ∨ bb.line.col k=M.partner (wr.line.col i) := by simpa using side
    have odd : b.ht (bb.line.col k)%2=1 := side.elim (fun e => e ▸ wc.1) (fun e => e ▸ M.partner_odd _ wc.1)
    have bc := ray_cells desc bm br k
    simp only [forcedWhite,Encoding.win_col,Encoding.win_row]
    refine .inr (.inr ⟨wc,cross_active aw tag,k,side,?_⟩)
    rcases Bool.or_eq_true_iff.mp why with lower | cross
    · rw [beq_iff_eq.mp lower] at bc; have := bc.1; exact .inl (by omega)
    · obtain ⟨x,ne⟩ := Bool.and_eq_true_iff.mp cross
      rw [beq_iff_eq.mp x] at bc; exact .inr ⟨bc.2,odd,bne_iff_ne.mp ne⟩

private theorem orientation_ok {book w H b} (M : CrossPairing b) (o) (desc : Describes book w H b)
    (ok : orientationCheck M.partner (rays book isDark) (rays book isLight) o=true) :
    hasFourProp (Wfull H b o) ∧ ∀ win : Window4, (∀ i, candB H b o (win.col i) (win.row i)) →
      (∃ i, b.ht (win.col i) ≤ win.row i) ∧
      ∀ last, ValidGravityLast b win last → hasFourProp (forcedWhite H b M o win last) := by
  obtain ⟨full,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨wr,mem,wins⟩ := List.any_eq_true.mp full
  obtain ⟨mem,aw⟩ := List.mem_filter.mp mem
  refine ⟨full_ok desc mem aw wins,?_⟩
  intro win cand
  obtain ⟨a,z,rfl⟩ := Encoding.covers_window win
  simp only [Encoding.win_col,Encoding.win_row] at cand ⊢
  let e : Fin 2 := ⟨z%2,by omega⟩
  let t := z/2
  have splitZ : 2*t+e.val=z := by dsimp [t,e]; omega
  have picks (i : Slots) : ∃ s ∈ book (a.col i) ((e.val+a.dy i)%2),
      (isDark s.kind=true ∧ (s.kind=.cross → o (a.col i)=false)) ∧
      s.atRow w ((t : Int)+((e.val+a.dy i)/2 : Nat)) := by
    have zrow : 2*(t+(e.val+a.dy i)/2)+(e.val+a.dy i)%2=z+a.dy i := by omega
    have chooseKind : ∃ k, CellKind H b (a.col i) (z+a.dy i) k ∧ isDark k=true ∧
        (k=.cross → o (a.col i)=false) := by
      rcases cand i with stone | lower | ⟨x,ox⟩
      · exact ⟨.black,stone,rfl,by simp⟩
      · exact ⟨.lower,lower,rfl,by simp⟩
      · exact ⟨.cross,x,rfl,fun _ => ox⟩
    obtain ⟨k,hk,dk,ox⟩ := chooseKind
    rw [←zrow] at hk
    obtain ⟨s,hs,eq,inside⟩ := (desc (a.col i) ((e.val+a.dy i)%2) (t+(e.val+a.dy i)/2) k (by omega)).mpr hk
    exact ⟨s,hs,eq ▸ ⟨dk,ox⟩,by simpa using inside⟩
  let cell := fun i => Classical.choose (picks i)
  have sc (i) := Classical.choose_spec (picks i)
  let bRay : Ray := ⟨a,e,cell⟩
  have br : Realized bRay.lows bRay.highs w (t : Nat) := (realized_iff _ _ _).mpr
    ⟨by omega,fun i => (sc i).2.2⟩
  have bm : bRay ∈ rays book isDark := (ray_mem ..).mpr
    ⟨fun i => ⟨(sc i).1,(sc i).2.1.1⟩,possible_ok br⟩
  have activeB : active bRay o false=true := List.all_eq_true.mpr fun i _ => by
    by_cases cr : (cell i).kind=.cross
    · have ox := (sc i).2.1.2 cr; simp [bRay,cr,ox]
    · simp [bRay,cr]
  have check := List.all_eq_true.mp checks bRay bm
  simp only [activeB,Bool.not_true,Bool.false_or,Bool.and_eq_true] at check
  obtain ⟨i,_,air⟩ := List.any_eq_true.mp check.1
  refine ⟨⟨i,by simpa only [bRay,splitZ] using airHeight desc bm br air⟩,?_⟩
  intro last vg
  have gv := gravity_ok desc bm br (last := last) (by simpa only [bRay,splitZ] using vg)
  have answer := List.all_eq_true.mp check.2 last (inSlots last)
  simp only [gv,Bool.not_true,Bool.false_or] at answer
  obtain ⟨r,hm,h⟩ := List.any_eq_true.mp answer
  obtain ⟨hm,aw⟩ := List.mem_filter.mp hm
  simpa only [bRay,splitZ] using response_ok M desc bm hm aw br h

private def spanTable (p : Rep) (ks : List Rank) :=
  Vector.ofFn fun c : Col => (compact (rawSpans p ks c 0),compact (rawSpans p ks c 1))

private def readSpans (table : Vector (List Span × List Span) 6) : Book :=
  fun c e => if e=0 then (table.get c).1 else (table.get c).2

private def spanBook (p : Rep) (ks : List Rank) := readSpans (spanTable p ks)

@[noinline] private def fromTable (table : Vector (List Span × List Span) 6) :=
  let book := readSpans table
  (rays book isDark,rays book isLight)

private def geometry (p : Rep) := fromTable (spanTable p (allowedRanksP p))

private def accepts (p : Rep) (g : List Ray × List Ray) (m : Partners) : Bool :=
  let ht := fun c => (p.cols c).len
  fitsP p.h ht && legalP ht m &&
    (pairOrients ht m).all (orientationCheck m g.1 g.2)

private def easy (m : Partners) (dark solid : List Ray) (takeB takeW : Ray → Bool) :=
  let ws := solid.filter takeW
  !ws.isEmpty && dark.all fun b => !takeB b ||
    (slots.any (fun i => airCell (b.cell i).kind) &&
      slots.all fun last => !gravity b last || ws.any fun r => slots.all (forcedSlot m b r last))

private def noCross (r : Ray) := slots.all fun i => (r.cell i).kind != .cross

private theorem easy_ok {m dark white takeB takeW o}
    (ok : easy m dark (white.filter (fun r => meet r.lows r.highs)) takeB takeW=true)
    (black : ∀ b, active b o false=true → takeB b=true)
    (light : ∀ r, takeW r=true → active r o true=true) : orientationCheck m dark white o=true := by
  obtain ⟨someW,all⟩ := Bool.and_eq_true_iff.mp ok
  let ws := (white.filter (fun r => meet r.lows r.highs)).filter takeW
  have get {r : Ray} (h : r ∈ ws) : r ∈ white.filter (fun r => active r o true) ∧ meet r.lows r.highs=true := by
    obtain ⟨ha,hb⟩ := List.mem_filter.mp h
    obtain ⟨hc,hd⟩ := List.mem_filter.mp ha
    exact ⟨List.mem_filter.mpr ⟨hc,light r hb⟩,hd⟩
  have ex : ∃ r, r ∈ ws := by
    cases eq : ws with
    | nil => change (!ws.isEmpty)=true at someW; simp [eq] at someW
    | cons r rs => exact ⟨r,by simp⟩
  obtain ⟨r,hr⟩ := ex
  refine Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨r,get hr⟩,List.all_eq_true.mpr ?_⟩
  intro b hb
  by_cases on : active b o false=true
  · have checked := List.all_eq_true.mp all b hb
    simp only [black b on,Bool.not_true,Bool.false_or,Bool.and_eq_true] at checked
    apply Bool.or_eq_true_iff.mpr; right
    refine Bool.and_eq_true_iff.mpr ⟨checked.1,List.all_eq_true.mpr ?_⟩
    intro i hi
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked.2 i hi) with skip | keep
    · exact Bool.or_eq_true_iff.mpr (.inl skip)
    · obtain ⟨r,hr,hrf⟩ := List.any_eq_true.mp keep
      have ⟨w,meets⟩ := get hr
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r,w,Bool.and_eq_true_iff.mpr ⟨?_,hrf⟩⟩))
      exact List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr fun u hu =>
        Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp (List.all_eq_true.mp meets l hl) u hu))
  · simp [on]

private def fastAccepts (p : Rep) (g : List Ray × List Ray) (m : Partners) :=
  let ht := fun c => (p.cols c).len
  let solid := g.2.filter fun r => meet r.lows r.highs
  fitsP p.h ht && legalP ht m && (easy m g.1 solid (fun _ => true) noCross ||
    (pairOrients ht m).all fun o => easy m g.1 solid (active · o false) (active · o true) ||
      orientationCheck m g.1 g.2 o)

private theorem toAccepts {p g m} (h : fastAccepts p g m=true) : accepts p g m=true := by
  obtain ⟨base,ok⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨base,List.all_eq_true.mpr ?_⟩
  intro o ho
  rcases Bool.or_eq_true_iff.mp ok with shared | localOK
  · exact easy_ok shared (fun _ _ => rfl) fun r lights =>
      List.all_eq_true.mpr fun i hi => Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp lights i hi))
  · exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp localOK o ho)).elim
      (fun e => easy_ok e (fun _ h => h) (fun _ h => h)) id

/-- Check one matching on all multiplicities of the original allowed ranks. -/
def check (p : Rep) (m : Partners) := fastAccepts p (geometry p) m

def findMatching? (p : Rep) : Option Partners :=
  let g := geometry p
  (leafPool p).find? (fastAccepts p g)

/-- The very same partner function intercepts every gravity-valid Black attack
    after any finite sequence of legal stretches. -/
theorem sound {p : Rep} {m : Partners} (pass : check p m=true) {r : Pos} (path : Cone p.pos r) :
    ∃ M : CrossPairing (posToBoard6 r), M.partner=m ∧ PairLeafProp r.h (posToBoard6 r) M := by
  obtain ⟨⟨fit,legal⟩,all⟩ := Bool.and_eq_true_iff.mp (toAccepts pass) |>.imp_left Bool.and_eq_true_iff.mp
  rw [fitsP_eq] at fit
  obtain ⟨even,cap⟩ := of_decide_eq_true fit
  have lm := (legalP_iff p.board m).mp legal
  let base : CrossPairing p.board := ⟨m,lm.1,lm.2.1,lm.2.2⟩
  obtain ⟨xs,allowed,rfl⟩ := cone_series.mp path
  let ks := allowedRanksP p
  have km (k) (h : k ∈ xs) : k ∈ ks := by rw [show ks=allowedRanks p.pos from allowedRanksP_eq p]; exact mem_allowedRanks.mpr (allowed k h)
  obtain ⟨ix,rfl⟩ := chooseIndices ks xs km
  let q := series p.pos (ix.map ks.get)
  let b := posToBoard6 q
  have height : q.h=p.h+2*ix.length := by simp [q,series,Rep.pos,Complete.board6ToPos]; rfl
  have top (c : Col) : b.ht c=(p.cols c).len+2*weight (ix.map Fin.val) (cuts ks c (p.cols c).len) := by
    change (warp (profile c (ix.map ks.get))).push ((p.cols c).len+1)-1=_
    rw [loc]; omega
  have odd (c : Col) : b.ht c%2=p.board.ht c%2 := by rw [top]; change _=(p.cols c).len%2; omega
  let M : CrossPairing b := ⟨m,fun c h => base.partner_invol c ((odd c) ▸ h),
    fun c h => base.partner_ne c ((odd c) ▸ h),fun c h => (odd (m c)).trans (base.partner_odd c ((odd c) ▸ h))⟩
  refine ⟨M,rfl,show q.h%2=0 by rw [height]; omega,fun c => ?_,?_⟩
  · change b.ht c ≤ q.h
    have bound := List.countP_le_length (p := (cuts ks c (p.cols c).len).testBit) (l := ix.map Fin.val)
    simp only [List.length_map] at bound
    rw [top,height]; unfold weight; have := cap c; omega
  · intro o vo
    let u := fun c => if p.board.ht c%2=1 then o c else false
    have vu : ValidOrient p.board base u := by
      intro c h
      have hc := base.partner_odd c h
      simpa [u,h,hc] using vo c ((odd c).trans h)
    have mem := (pairOrients_mem p.board base u).mpr (List.mem_filter.mpr
      ⟨(orientations_mem ..).mpr (fun c h => by simp [u,h]),decide_eq_true vu⟩)
    have desc : Describes (spanBook p ks) (ix.map Fin.val) q.h b := by
      intro c e y k he
      have v (i) (hi : i ∈ ix) := allowed (ks.get i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have raw := raw_ok p ks ix even v c e y he k
      rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
        simpa [spanBook,readSpans,spanTable,vector_val,compact_ok] using raw
    have ⟨hf,hr⟩ := orientation_ok M u desc (List.all_eq_true.mp all u mem)
    have ec (c y) (e : isCrossCell b c y) : u c=o c := by simp [u,←odd c,e.1]
    refine ⟨hasFour_mono (fun c y hw => ?_) hf,?_⟩
    · rcases hw with s | s | ⟨e,t⟩
      · exact .inl s
      · exact .inr (.inl s)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t⟩)
    · intro w hw
      have hh := hr w fun i => by
        rcases hw i with s | s | ⟨e,t⟩
        · exact .inl s
        · exact .inr (.inl s)
        · exact .inr (.inr ⟨e,(ec _ _ e).trans t⟩)
      refine ⟨hh.1,fun i hi => hasFour_mono (fun c y hw => ?_) (hh.2 i hi)⟩
      rcases hw with s | s | ⟨e,t,hk⟩
      · exact .inl s
      · exact .inr (.inl s)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t,hk⟩)

-- A semantic witness can also discharge the frozen checker's Boolean. Its
-- lowest-hit shortcut checks both the hit and the empty prefix of the mask.
private theorem lowest {x : Nat} (nz : x ≠ 0) :
    x.testBit (lowBit x) = true ∧ ∀ i < lowBit x, x.testBit i = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    let z := x ^^^ (x-1)
    have zo : z%2=1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have div : z/2=x/2 ^^^ ((x-1)/2) := Nat.xor_div_two
    change x.testBit z.log2=true ∧ _
    by_cases odd : x%2=1
    · rw [show (x-1)/2=x/2 by omega,Nat.xor_self] at div
      have one : z=1 := by omega
      have lb : lowBit x=0 := by change z.log2=0; rw [one]; decide
      rw [one]; exact ⟨by change x.testBit 0=true; simpa only [Nat.testBit_zero,decide_eq_true_eq] using odd,by omega⟩
    · let k := x/2
      have kn : k≠0 := by dsimp [k]; omega
      have ⟨hit,below⟩ := ih k (by dsimp [k]; omega) kn
      have d : z/2=k ^^^ (k-1) := by rw [div]; congr 1; dsimp [k]; omega
      have odd' : (k ^^^ (k-1))%2=1 := Nat.xor_mod_two_eq_one.mpr (by omega)
      have large : 2 ≤ z := by omega
      have lb : z.log2=lowBit k+1 := by rw [Nat.log2_def,ite_eq_left large,d]; rfl
      change x.testBit z.log2=true ∧ ∀ i<z.log2, x.testBit i=false
      rw [lb]
      exact ⟨by rw [Nat.testBit_succ]; exact hit,fun i hi => by
        cases i with
        | zero => simp [odd]
        | succ j => rw [Nat.testBit_succ]; exact below j (by omega)⟩

private theorem clearLowest {x : Nat} (nz : x≠0) : x &&& lowBits (lowBit x)=0 := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h : i<lowBit x <;> simp [lowBits,h,(lowest nz).2 i]

private theorem validOfBit {b : Board6} {a : Encoding.Line} {i : Slots} {hits y : Nat}
    (h : (validHits b a i hits).testBit y=true) :
    hits.testBit y=true ∧ ValidGravityLast b (a.win y) i := by
  let t := b.ht (a.col i)-a.dy i
  have reduced : ((hits >>> t) <<< t).testBit y=true ∧ (∀ c, a=.v c → i.val=3) := by
    cases a <;> simp only [validHits] at h
    case v c =>
      split at h
      next top => exact ⟨h,fun _ _ => top⟩
      next => simp at h
    all_goals exact ⟨h,by simp⟩
  have ⟨bits,top⟩ := reduced
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq] at bits
  have eq : t+(y-t)=y := by omega
  refine ⟨eq ▸ bits.2,?_⟩
  have room : b.ht (a.col i) ≤ y+a.dy i := by dsimp [t] at bits; omega
  simp only [ValidGravityLast,Encoding.win_col,Encoding.win_row]
  refine ⟨room,fun k _ col => ?_⟩
  cases a <;> simp only [Encoding.Line.col,Encoding.Line.win,Window4.col,Fin.mk.injEq] at col
  case v => have := top _ rfl; change y+k.val ≤ y+i.val; omega
  all_goals simp only [Encoding.Line.dy]; omega

private theorem matching_complete {H b} (M : CrossPairing b) (h : PairLeafProp H b M) :
    matchingCheck H b M.partner=true := by
  let legal : Encoding.legalMap b M.partner := ⟨M.partner_invol,M.partner_ne,M.partner_odd⟩
  simp only [matchingCheck,matchingCheckWithSpec,legal,↓reduceDIte,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ⟨h.1,h.2.1⟩,Bool.or_eq_true_iff.mpr (.inr ?_)⟩,?_⟩
  · apply List.all_eq_true.mpr; intro o ho
    have vo := of_decide_eq_true (List.mem_filter.mp ho).2
    exact (maskFour_spec _).mpr (hasFour_mono (fun c y => (full_bit H b o c y).mpr) ((h.2.2 o vo).1))
  · apply List.all_eq_true.mpr; intro a _
    apply Bool.or_eq_true_iff.mpr; right; apply List.all_eq_true.mpr; intro o ho
    have vo := of_decide_eq_true (List.mem_filter.mp ho).2
    let hits := lineMask (Vector.ofFn fun c => candidateMask ((masks H b).get c) (o c)).get a
    have candidate {y} (bit : hits.testBit y=true) (i : Slots) : candB H b o ((a.win y).col i) ((a.win y).row i) := by
      have q := (line_bit _ a y).mp bit i
      simpa only [vector_val,candidate_bit,Encoding.win_col,Encoding.win_row] using q
    change lineCheck b M o (masks H b) a hits=true
    by_cases z : hits=0
    · simp [lineCheck,z]
    · simp only [lineCheck,Bool.or_eq_true,beq_iff_eq,z,false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨⟨clearLowest z,((h.2.2 o vo).2 _ (candidate (lowest z).1)).1⟩,?_⟩
      intro i _
      by_cases iz : validHits b a i hits=0
      · exact .inl iz
      · have ⟨hit,vg⟩ := validOfBit (lowest iz).1
        refine .inr ⟨clearLowest iz,(maskFour_spec _).mpr ?_⟩
        exact hasFour_mono (fun c y => (force_bit H b M o _ i c y).mpr) (((h.2.2 o vo).2 _ (candidate hit)).2 i vg)

private def members : MatchBook → List Partners
  | .uniform m => [m]
  | .pool ms => ms
  | _ => []

private def hasPartner (book : MatchBook) (m : Partners) :=
  (members book).any fun n => (List.finRange 6).all fun c => n c == m c

private theorem members_ok {book m} (h : hasPartner book m=true) : m ∈ members book := by
  obtain ⟨n,hn,eq⟩ := List.any_eq_true.mp h
  have e : n=m := funext fun c => beq_iff_eq.mp (List.all_eq_true.mp eq c (List.mem_finRange c))
  exact e ▸ hn

private theorem tight_all {bnd k off} {f : (Fin k → Nat) → Bool} (h : ∀ v, f v=true) :
    tightVectors bnd k off [] f=true := by
  induction k generalizing off with
  | zero => exact h _
  | succ k ih => exact List.all_eq_true.mpr fun d _ => ih (fun _ => h _)

private theorem expand_allowed {p : Pos} (f : Nat → Rank) (n : Nat → Nat) (k : Nat)
    (ok : ∀ i < k, Allowed p (f i)) : ∀ v ∈ expand f n k, Allowed p v := by
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    intro v hv
    rcases List.mem_append.mp hv with old | new
    · exact ih (fun i hi => ok i (by omega)) v old
    · exact (List.eq_of_mem_replicate new) ▸ ok k (by omega)

private theorem chart_of_cone {p : Rep} {marks : List Rank} {book m}
    (pass : check p m=true) (member : m ∈ members book)
    (allowed : ∀ z ∈ marks, Allowed p.pos z) (hb hc) :
    packedBoxSlice p marks hb hc book []=true := by
  let g := makeFrame p marks hb hc
  rw [packedBoxSlice_eq]
  apply tight_all
  intro v
  let n := Encoding.pad v
  let xs := expand (levels g) n marks.length
  have valid : ∀ j < marks.length, Allowed p.pos (levels g j) := by
    intro i hi
    have eq : levels g i=marks[i] := funext fun c => by simp [levels,Encoding.levelAt,hi,g,makeFrame]
    rw [eq]; exact allowed _ (List.getElem_mem ..)
  have path : Cone p.pos (series p.pos xs) := cone_series.mpr ⟨_,expand_allowed _ n _ valid,rfl⟩
  have board := frame_series g n (fun j c => (hc.1 j c).1) (fun _ _ => rfl) (fun _ _ => rfl)
    (coneStacks path (Complete.board6ToPos_stacks _ _))
  change posToBoard6 (series p.pos xs)=g.board n at board
  have height : (series p.pos xs).h=Encoding.ceiling p.h marks.length n 0 := by
    change p.h+2*(expand _ _ _).length=_
    rw [expand_length]; simp [Encoding.ceiling]
  obtain ⟨M,eq,h⟩ := sound pass path
  have old := eq ▸ matching_complete M h
  change matchingCheck (series p.pos xs).h (posToBoard6 (series p.pos xs)) m=true at old
  rw [height,board,←finiteBoard_eq,finiteBoard_packed,←matchingCheckP_eq] at old
  cases book with
  | uniform u =>
    have e : m=u := by simpa [members] using member
    subst u; exact List.any_eq_true.mpr ⟨m,by simp [MatchBook.atIndex],old⟩
  | pool ms => exact List.any_eq_true.mpr ⟨m,member,old⟩
  | grid _ | cells _ => simp [members] at member

private def layout (p : Rep) (ks : List Rank) (m : Partners) (remaining : List Rank) : LeafCert → Bool
  | .point book => remaining.isEmpty && hasPartner book m
  | .chart marks book =>
    coversRanks marks remaining && chartValidP p marks && coversRanks ks marks && hasPartner book m
  | .fork a b l r => !decide (Below a b ∨ Below b a) &&
    layout p ks m (remaining.filter (· != a)) l && layout p ks m (remaining.filter (· != b)) r

private theorem layout_ok {p : Rep} {m} (pass : check p m=true) (hb remaining cert)
    (ok : layout p (allowedRanksP p) m remaining cert=true) : checkCharts p hb remaining cert=true := by
  induction cert generalizing remaining with
  | point book =>
    have ⟨emp,mem⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨M,eq,h⟩ := sound pass (Cone.base p.pos)
    have base := eq ▸ matching_complete M h
    change matchingCheck p.h (posToBoard6 p.pos) m=true at base
    rw [←pointCheckP_eq] at base
    refine Bool.and_eq_true_iff.mpr ⟨emp,List.any_eq_true.mpr ⟨m,?_,base⟩⟩
    have mem := members_ok mem
    cases book <;> simp_all [members,MatchBook.atIndex]
  | chart marks book =>
    obtain ⟨⟨⟨covers,hc⟩,ranks⟩,mem⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left
      (fun hp => Bool.and_eq_true_iff.mp hp |>.imp_left Bool.and_eq_true_iff.mp)
    have valid := (chartValidP_iff p marks).mp hc
    have allowed (z) (hz : z ∈ marks) : Allowed p.pos z := by
      have hr := (coversRanks_iff _ _).mp ranks z hz
      rw [allowedRanksP_eq] at hr
      exact mem_allowedRanks.mp hr
    simp only [checkCharts,covers,valid,↓reduceDIte,Bool.true_and]
    exact chart_of_cone pass (members_ok mem) allowed hb valid
  | fork a b l r il ir =>
    obtain ⟨⟨inc,hl⟩,hr⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨inc,il _ hl⟩,ir _ hr⟩

private def candidates : LeafCert → List Partners
  | .point book | .chart _ book => members book
  | .fork _ _ l _ => candidates l

/-- A successful test implies the original check on this exact certificate,
    including its point, chart or fork coverage obligations. -/
def certCheck (p : Rep) (cert : LeafCert) :=
  let ks := allowedRanksP p
  let remaining := ks.filter (· != airRank p.pos)
  let g := fromTable (spanTable p ks)
  (candidates cert).any fun m => fastAccepts p g m && layout p ks m remaining cert

theorem certCheck_sound {p cert} (pass : certCheck p cert=true) : leafCheck p cert=true := by
  obtain ⟨m,_,ok⟩ := List.any_eq_true.mp pass
  obtain ⟨test,shape⟩ := Bool.and_eq_true_iff.mp ok
  have test : check p m=true := test
  have fit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (toAccepts test)).1).1
  rw [fitsP_eq] at fit
  have hb := of_decide_eq_true fit
  apply Bool.or_eq_true_iff.mpr; right
  unfold chartLeafCheck
  simp only [hb]
  exact layout_ok test hb _ _ shape

private def leafPass (r : LeafRow) := repCheck r.rep && (certCheck r.rep r.cert || leafCheck r.rep r.cert)

private theorem leafPass_ok {r : LeafRow} (h : leafPass r=true) : repCheck r.rep && leafCheck r.rep r.cert := by
  have ⟨rep,b⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨rep,(Bool.or_eq_true_iff.mp b).elim certCheck_sound id⟩

def block (s : IndexedFile) (first count : Nat) :=
  (List.range' first count).all fun i =>
    if i<s.nl then (s.leaves.lookup i).any leafPass else IndexedFile.checkRow s i

theorem block_checked {s : IndexedFile} {first count} (pass : block s first count=true) :
    s.file.table.checkBlock first count=true := by
  apply IndexedFile.block_checked
  apply List.all_eq_true.mpr
  intro i hi
  have ok := List.all_eq_true.mp pass i hi
  split at ok
  next lt =>
    obtain ⟨r,hr,pass⟩ := (Option.any_eq_true ..).mp ok
    simp only [IndexedFile.checkRow,lt,↓reduceIte,hr,Option.any_some]
    exact leafPass_ok pass
  next => exact ok

private def verdict (r : LeafRow) : Nat :=
  if !repCheck r.rep then 0 else if certCheck r.rep r.cert then 2 else if leafCheck r.rep r.cert then 1 else 0

private theorem verdict_ok (r : LeafRow) (h : verdict r != 0) : repCheck r.rep && leafCheck r.rep r.cert := by
  unfold verdict at h
  split at h <;> simp_all
  split at h
  next yes => exact certCheck_sound yes
  next => split at h <;> simp_all

private def rest (f : TableFile) :=
  f.rootCheck && f.table.nodes.toList.all (blackCheck f.table) && f.table.whites.toList.all (whiteCheck f.table)

def fileCheck (f : TableFile) :=
  (f.table.leaves.toList.map verdict).all (· != 0) && rest f

theorem fileCheck_sound {f : TableFile} (pass : fileCheck f=true) : SW.WWin f.rootRef.whiteTurn f.root.pos := by
  obtain ⟨leaves,⟨⟨root,black⟩,white⟩⟩ := Bool.and_eq_true_iff.mp pass |>.imp_right
    (fun h => Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp)
  apply f.sound
  exact Bool.and_eq_true_iff.mpr ⟨root,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    List.all_eq_true.mpr (fun r hr => verdict_ok r (List.all_eq_true.mp leaves _ (List.mem_map.mpr ⟨r,hr,rfl⟩))),black⟩,white⟩⟩

-- Demanding the scalar at this call keeps pure work on the measured side
-- of the clock in both the interpreter and the compiled executable.
@[noinline] private def mark (value : Nat) : IO (Nat × Nat) := do
  return (value,← IO.monoMsNow)

/-- Direct executable verification with separate timings for links, leaves
    and the root and transition checks. -/
def main (paths : List String) : IO UInt32 := do
  let mut rc : UInt32 := 0
  for path in paths do
    let t ← IO.monoMsNow
    let raw ← IO.ofExcept (parseTable (← IO.FS.readFile path))
    let (_,read) ← mark raw.leaves.size
    let f ← IO.ofExcept raw.prepare
    let (_,prep) ← mark f.table.rowCount
    let vs := f.table.leaves.toList.map verdict
    let (hits,leaves) ← mark (vs.count 2)
    let ok := vs.all (· != 0) && rest f
    let (bit,finish) ← mark ok.toNat
    IO.println s!"{path} rows {f.table.rowCount} forced {hits}/{vs.length} fallback {vs.count 1} check {bit==1} parse_ms {read-t} prepare_ms {prep-read} leaves_ms {leaves-prep} nodes_root_ms {finish-leaves} total_ms {finish-t}"
    (← IO.getStdout).flush
    unless ok do rc := 1
  return rc

section
open Lean Elab Command

private def declareData (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl {
    name,levelParams := [],type,value,hints := .regular 1,safety := .safe
  })

-- Give each small subtree a checked definition of its own. A proof that
-- fetches a row only unfolds the branches on its binary search path.
private def dataTree (stem : Name) (f : TableFile) (kind : Nat) (rowType : Expr) :
    Nat → Nat → Nat → CommandElabM Expr
  | fuel, lo, width => do
    let name := stem.str s!"t{kind}_{lo}_{width}"
    let small := fun _ : Unit =>
      let t := f.table
      let part : SWTable := match kind with
        | 0 => ⟨t.leaves.extract lo (lo+width),#[],#[]⟩
        | 1 => ⟨#[],t.nodes.extract lo (lo+width),#[]⟩
        | _ => ⟨#[],#[],t.whites.extract lo (lo+width)⟩
      (indexedExpr {f with table := part}).getAppArgs[3+kind]!
    let value ← match fuel with
      | 0 => pure (small ())
      | n+1 => if width≤128 then pure (small ()) else do
        let left := width/2
        let a ← dataTree stem f kind rowType n lo left
        let b ← dataTree stem f kind rowType n (lo+left) (width-left)
        pure (mkApp5 (mkConst ``RowTree.fork) rowType (mkNatLit left) (mkNatLit (width-left)) a b)
    declareData name (mkApp2 (mkConst ``RowTree) rowType (mkNatLit width)) value
    return mkConst name

/-- Parse the original literal and keep its checked chart layouts and matching
    pools. Matching search and board expansion are unnecessary to quote data. -/
elab "forced_indexed_data " result:ident " from " input:str : command => do
  let f ← match prepareTable input.getString with
    | .error msg => throwErrorAt input "{msg}"
    | .ok f => pure f
  let ns := (← getCurrNamespace) ++ result.getId
  let nsizes := #[f.table.leaves.size,f.table.nodes.size,f.table.whites.size]
  let ts := #[mkConst ``LeafRow,mkConst ``BlackRow,mkConst ``WhiteRow]
  let mut trees := #[]
  for i in [:3] do
    let width := nsizes[i]!
    trees := trees.push (← dataTree ns f i ts[i]! (width.log2+2) 0 width)
  let shell := (indexedExpr {f with table := ⟨#[],#[],#[]⟩}).getAppArgs
  let args := nsizes.map mkNatLit ++ trees ++ shell.extract 6 8
  declareData ns (mkConst ``IndexedFile) (mkAppN (mkConst ``IndexedFile.mk) args)

end
end PairLeaf180.ForcedWindowCone

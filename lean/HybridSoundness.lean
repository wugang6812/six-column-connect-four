import HybridLeafLemmas

namespace PairLeaf180.AllEven

open SW

/-- Both modes describe concrete physical game positions, including the unstretched representative. -/
inductive HybridCone : Bool → Pos → Pos → Prop where
  | col {p r} (path : Cone p r) : HybridCone true p r
  | global {p d} (cap : ∀ c, (p.col c).top ≤ p.h+1) (path : GCone (posToGBoard p cap) d) :
      HybridCone false p (gBoardToPos d)

theorem HybridCone.colPath {p r} (h : HybridCone true p r) : Cone p r := by cases h; assumption

theorem HybridCone.globalPath {p r} (h : HybridCone false p r) (cap) :
    ∃ d, GCone (posToGBoard p cap) d ∧ gBoardToPos d = r := by
  cases h with | global _ g => exact ⟨_,g,rfl⟩

theorem HybridCone.toCone {m p r} (h : HybridCone m p r) (st : ∀ c, Stack (p.col c)) : Cone p r := by
  cases h with
  | col path => exact path
  | global cap path => simpa only [gBoardToPos_posToGBoard _ cap st] using gCone_to_swCone path

/-- Column, variant and destination indices start at zero. Replay the destination's
    cut list in its selected orientation, from that representative to the variant. -/
structure HybridEdge where
  move : Col
  vr : Nat
  dst : Nat
  mirrored : Bool := false
  cMarks : List Rank := []
  gCuts : List Nat := []

inductive HybridPayload where
  | whiteFour
  | pairLeaf (cert : LeafCert)
  | swTable (tblIdx : Nat) (isWhiteRow : Bool) (rowIdx : Nat) (mirrored : Bool) (marks : List Rank)
  | certExt (idx : Nat) (mirrored : Bool)
  | castCToG (dst : Nat) (mirrored : Bool) (cuts : List Nat)
  | whiteStep (move : Col) (edges : List HybridEdge)
  | blackStep (edges : List HybridEdge)

structure HybridNode where
  rep : Rep
  isC : Bool
  whiteTurn : Bool
  payload : HybridPayload

structure IndexedHybridFile where
  n : Nat
  nodes : RowTree HybridNode n
  tables : Array TableFile := #[]
  extCerts : Array (Bool × Rep) := #[]

abbrev ExtCertsSound (xs : Array (Bool × Rep)) : Prop :=
  ∀ (i : Nat) (e : Bool × Rep), xs[i]? = some e → ∀ (fit : e.2.Fits) d,
    GCone (e.2.gBoard fit) d → WWin e.1 (gBoardToPos d)

@[simp] theorem extCertsSound_empty : ExtCertsSound #[] := by
  intro i e h
  simp at h

private def orientG (b : GBoard) (mir : Bool) := if mir then mirrorGBoard b else b

def mirrorRep (p : Rep) : Rep :=
  ⟨p.h, fun c => p.cols (Complete.mirrorCol c)⟩

private def orientRep (p : Rep) (mir : Bool) := if mir then mirrorRep p else p

private theorem orientRep_pos (p : Rep) (mir : Bool) :
    (orientRep p mir).pos = oriented p.pos mir := by cases mir <;> rfl

private theorem orientG_pos (b : GBoard) (mir : Bool) :
    gBoardToPos (orientG b mir) = oriented (gBoardToPos b) mir := by cases mir <;> rfl

instance instDecidableEqRep : DecidableEq Rep := fun a b =>
  decidable_of_iff (a.h = b.h ∧ ∀ c, a.cols c = b.cols c) (by
    constructor
    · obtain ⟨ah,ac⟩ := a
      obtain ⟨bh,bc⟩ := b
      rintro ⟨h,cols⟩
      exact (congrArg (fun v => Rep.mk v ac) h).trans (congrArg (Rep.mk bh) (funext cols))
    · rintro rfl
      exact ⟨rfl,fun _ => rfl⟩)

private theorem oriented_win (t : Bool) (p : Pos) (mir : Bool) :
    WWin t (oriented p mir) ↔ WWin t p := by
  cases mir
  · exact Iff.rfl
  · exact Complete.mirror_wwin t p

private theorem oriented_holes (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let f (c : Col) := p.h+1-(p.col c).top
    change f 5 + f 4 + f 3 + f 2 + f 1 + f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    omega

private theorem gMirror_source {b v : GBoard} {m} (path : GCone (orientG b m) v) :
    GCone b (orientG v m) := by
  cases m
  · exact path
  · simpa only [orientG, ↓reduceIte, mirrorGBoard_invol] using mirror_gCone path

/-- A C destination uses its SW marks. A G destination uses global cuts, with the
    strict gate if the source must cover an entire SW cone. -/
private def routeCheck (srcC dstC : Bool) (q : Pos) (dst : Rep) (mir : Bool)
    (marks : List Rank) (cuts : List Nat) : Bool :=
  if dstC then walkCheck q (oriented dst.pos mir) marks
  else if hd : dst.Fits then
    if hq : ∀ c, (q.col c).top ≤ q.h+1 then
      (!srcC || strictGateAt q hq) &&
      (applyGCuts (orientG (dst.gBoard hd) mir) cuts).any (fun b => decide (b = posToGBoard q hq))
    else false
  else false

private theorem route_sound {srcC dstC q dst mir marks cuts r}
    (ok : routeCheck srcC dstC q dst mir marks cuts = true)
    (st : ∀ c, Stack (q.col c)) (path : HybridCone srcC q r) :
    HybridCone dstC dst.pos (oriented r mir) := by
  cases dstC with
  | true =>
    have tail := path.toCone st
    cases mir with
    | false =>
      exact .col (cone_trans (walk_ok st (Complete.board6ToPos_stacks _ _) ok) tail)
    | true =>
      have walk := walk_ok st (fun c => Complete.board6ToPos_stacks dst.h dst.board (Complete.mirrorCol c)) ok
      have both := cone_trans walk tail
      apply HybridCone.col
      simpa only [oriented, ↓reduceIte, Complete.mirror_invol] using (Complete.mirror_cone _ _).mpr both
  | false =>
    simp only [routeCheck, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i hd
    split at ok <;> try contradiction
    rename_i hq
    obtain ⟨gate, replay⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b, run, same⟩ := (Option.any_eq_true _ _).mp replay
    obtain rfl : b = posToGBoard q hq := of_decide_eq_true same
    have target : ∃ d, GCone (posToGBoard q hq) d ∧ gBoardToPos d = r := by
      cases srcC with
      | false => exact path.globalPath hq
      | true => exact strictGateAt_sound st (by simpa using gate) path.colPath
    obtain ⟨d, tail, rfl⟩ := target
    have whole := gMirror_source (gCone_trans (applyGCuts_sound run) tail)
    exact orientG_pos d mir ▸ HybridCone.global (dst.cap hd) whole

private def moveVariants (isC turn : Bool) (p : Rep) (c : Col) : List Pos :=
  if isC then variantsList p.pos c turn
  else if fit : p.Fits then (variantsG (p.gBoard fit) c (!turn)).map gBoardToPos else []

private theorem moveVariants_stack {m turn p c q} (hm : q ∈ moveVariants m turn p c) :
    ∀ j, Stack (q.col j) := by
  unfold moveVariants at hm
  split at hm
  · have st := Complete.board6ToPos_stacks p.h p.board
    rcases (mem_variantsList st).mp hm with rfl | ⟨k,hk,_,rfl,_⟩
    · exact play_preserves_stack st c turn
    · exact play_preserves_stack (stack_stretch hk st) c turn
  · split at hm <;> try contradiction
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact fun _ => colAxis_stack _

private theorem transfer_move {m turn p c r} (fit : m = false → Rep.Fits p)
    (path : HybridCone m p.pos r) (legal : Free r c) :
    ∃ q ∈ moveVariants m turn p c, HybridCone m q (play r c turn) := by
  cases m with
  | true =>
    have st := Complete.board6ToPos_stacks p.h p.board
    obtain ⟨v,hv,tail⟩ := move_transfer_bprime turn st path.colPath legal
    exact ⟨v,(mem_variantsList st).mpr hv,.col tail⟩
  | false =>
    have hp := fit rfl
    obtain ⟨b,g,rfl⟩ := path.globalPath (p.cap hp)
    obtain ⟨_,q,hq,tail⟩ := global_move_transfer g c (!turn) ((gFree_iff b c).mp legal)
    refine ⟨gBoardToPos q, ?_, ?_⟩
    · simpa only [moveVariants, Bool.false_eq_true, ↓reduceIte, dite_eq_left hp] using
        List.mem_map_of_mem (f := gBoardToPos) hq
    · have h : GCone (posToGBoard (gBoardToPos q) (gBoardToPos_cap q))
          (playColG b c (!turn) ((gFree_iff b c).mp legal)) := by
        rw [posToGBoard_gBoardToPos]; exact tail
      simpa only [gBoardToPos_play, Bool.not_not] using HybridCone.global (gBoardToPos_cap q) h

/-- Black row numbers use the table checker order, leaves followed by internal black rows. -/
private def blackRowIndex (t : SWTable) (i : Nat) : BlackIndex :=
  if i < t.leaves.size then .leaf i else .node (i-t.leaves.size)

private def tableLinkCheck (t : SWTable) (p : Rep) (white : Bool) (i : Nat) (mir : Bool)
    (marks : List Rank) : Bool :=
  if white then linkCheck t.whiteAt p.pos ⟨i,mir,marks⟩
  else linkCheck t.blackAt p.pos ⟨blackRowIndex t i,mir,marks⟩

private theorem tableLink_sound {t p w i mir marks r} (table : SWTable.check t = true)
    (ok : tableLinkCheck t p w i mir marks = true) (path : Cone p.pos r) : WWin w r := by
  have st := Complete.board6ToPos_stacks p.h p.board
  have extend {S} (h : Complete.Represented S p.pos) : Complete.Represented S r := by
    obtain ⟨b,hb,d | d⟩ := h
    · exact ⟨b,hb,.inl (cone_trans d path)⟩
    · exact ⟨b,hb,.inr (cone_trans d path)⟩
  cases w with
  | false =>
    apply represented_wins (SWTable.sound table).1 (extend ?_)
    apply link_ok (fetch := t.blackAt) _ st ok
    intro j b h
    cases j with
    | leaf i => exact .inl (fetch_ok h)
    | node i => exact .inr (fetch_ok h)
  | true =>
    exact represented_wins (SWTable.sound table).2
      (extend (link_ok (fetch := t.whiteAt) (fun _ _ h => fetch_ok h) st ok))

private def IndexedHybridFile.edgeCheck (f : IndexedHybridFile) (n : HybridNode) (q : Pos)
    (e : HybridEdge) : Bool :=
  (f.nodes.lookup e.dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) && routeCheck n.isC d.isC q d.rep e.mirrored e.cMarks e.gCuts

private def checkFan (test : Pos → HybridEdge → Bool) (c : Col) : Nat → List Pos → List HybridEdge → Bool
  | _, [], [] => true
  | vr, q :: qs, e :: es =>
    (e.move == c && e.vr == vr && test q e) && checkFan test c (vr+1) qs es
  | _, _, _ => false

private theorem checkFan_covered {test c vr qs es} (ok : checkFan test c vr qs es = true) :
    ∀ q ∈ qs, ∃ e, test q e = true := by
  induction qs generalizing vr es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨e,(Bool.and_eq_true_iff.mp one).2⟩
      · exact ih rest q later

/-- Structural insertion keeps the common, already numbered edge lists linear in kernel replay. -/
private def insertEdge (e : HybridEdge) : List HybridEdge → List HybridEdge
  | [] => [e]
  | a :: es => if e.vr ≤ a.vr then e :: a :: es else a :: insertEdge e es

private def IndexedHybridFile.checkMove (f : IndexedHybridFile) (n : HybridNode) (c : Col)
    (edges : List HybridEdge) : Bool :=
  checkFan (f.edgeCheck n) c 0 (moveVariants n.isC n.whiteTurn n.rep c)
    (edges.foldr insertEdge [])

private def IndexedHybridFile.blackColumn (f : IndexedHybridFile) (n : HybridNode)
    (edges : List HybridEdge) (c : Col) : Bool :=
  let es := edges.filter (fun e => e.move == c)
  if Free n.rep.pos c then f.checkMove n c es else es.isEmpty

private def IndexedHybridFile.checkPayload (f : IndexedHybridFile) (n : HybridNode) : HybridPayload → Bool
  | .whiteFour => !n.whiteTurn && hasWhiteFourBool n.rep && !repFour n.rep false
  | .pairLeaf cert => !n.whiteTurn && leafCheck n.rep cert
  | .swTable idx w i m ks =>
    (n.whiteTurn == w) && f.tables[idx]?.any (fun t => tableLinkCheck t.table n.rep w i m ks)
  | .certExt i m =>
    !n.isC && f.extCerts[i]?.any (fun e =>
      (n.whiteTurn == e.1) && decide e.2.Fits && decide (n.rep = orientRep e.2 m))
  | .castCToG j m cuts =>
    n.isC && !n.whiteTurn && strictCToGGateCheck n.rep &&
      (f.nodes.lookup j).any (fun d =>
        !d.isC && !d.whiteTurn && routeCheck false false n.rep.pos d.rep m [] cuts)
  | .whiteStep c edges =>
    n.whiteTurn && hybridLiveCheck n.rep && decide (Free n.rep.pos c) && f.checkMove n c edges
  | .blackStep edges =>
    !n.whiteTurn && hybridLiveCheck n.rep && decide (∀ c, f.blackColumn n edges c = true)

def IndexedHybridFile.checkNode (f : IndexedHybridFile) (n : HybridNode) : Bool :=
  (n.isC || decide n.rep.Fits) && f.checkPayload n n.payload

def IndexedHybridFile.checkRow (f : IndexedHybridFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNode

def IndexedHybridFile.checkBlock (f : IndexedHybridFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

/-- The shared SW tables are validated once, independently of the hybrid row blocks. -/
def IndexedHybridFile.tablesChecked (f : IndexedHybridFile) : Bool :=
  f.tables.all (fun t => t.table.check)

theorem IndexedHybridFile.tablesChecked_of {f : IndexedHybridFile}
    (checked : ∀ i : Fin f.tables.size, f.tables[i].table.check = true) : f.tablesChecked = true :=
  Array.all_eq_true.mpr fun i hi => checked ⟨i,hi⟩

def IndexedHybridFile.check (f : IndexedHybridFile) : Bool :=
  f.tablesChecked && f.checkBlock 0 f.n

def IndexedHybridFile.BlocksOK (f : IndexedHybridFile) (first : Nat) : List Nat → Prop
  | [] => True
  | n :: ns => f.checkBlock first n = true ∧ f.BlocksOK (first+n) ns

theorem IndexedHybridFile.block_checked {f : IndexedHybridFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i} (lo : first ≤ i) (hi : i < first+count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo,hi⟩)

theorem IndexedHybridFile.checkOfBlocks {f : IndexedHybridFile} (lengths : List Nat)
    (total : f.n ≤ lengths.sum) (parts : f.BlocksOK 0 lengths) (tables : f.tablesChecked = true) :
    f.check = true := by
  have rows {first ns} (blocks : f.BlocksOK first ns) {i} (lo : first ≤ i) (hi : i < first+ns.sum) :
      f.checkRow i = true := by
    induction ns generalizing first with
    | nil => simp at hi; omega
    | cons n ns ih =>
      by_cases here : i < first+n
      · exact block_checked _ _ blocks.1 lo here
      · simp only [List.sum_cons] at hi
        exact ih blocks.2 (by omega) (by omega)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨tables, List.all_eq_true.mpr fun i mem => ?_⟩
  have limits := List.mem_range'_1.mp mem
  exact rows parts (by omega) (by omega)

private theorem IndexedHybridFile.row_pass {f : IndexedHybridFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) : f.checkNode n = true := by
  have hi := RowTree.lookup_lt row
  have h := block_checked 0 f.n (Bool.and_eq_true_iff.mp ok).2 (i := i) (by omega) (by omega)
  simpa only [checkRow, row, Option.any_some] using h

theorem IndexedHybridFile.nodeFits {f : IndexedHybridFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) (g : n.isC = false) : n.rep.Fits := by
  have h := (Bool.and_eq_true_iff.mp (row_pass ok row)).1
  simpa only [g, Bool.false_or, decide_eq_true_eq] using h

private theorem IndexedHybridFile.move_child {f : IndexedHybridFile} {n c es r}
    (fit : n.isC = false → n.rep.Fits) (ok : f.checkMove n c es = true)
    (path : HybridCone n.isC n.rep.pos r) (legal : Free r c) :
    ∃ j d mir, f.nodes.lookup j = some d ∧ d.whiteTurn = !n.whiteTurn ∧
      HybridCone d.isC d.rep.pos (oriented (play r c n.whiteTurn) mir) := by
  obtain ⟨q, mem, tail⟩ := transfer_move fit path legal (turn := n.whiteTurn)
  obtain ⟨e, checked⟩ := checkFan_covered ok q mem
  obtain ⟨d, row, both⟩ := (Option.any_eq_true _ _).mp checked
  obtain ⟨turn, route⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨e.dst, d, e.mirrored, row, beq_iff_eq.mp turn, route_sound route (moveVariants_stack mem) tail⟩

/-- A move consumes one empty cell on the concrete board being played. A cast keeps
    that board (up to reflection) and changes its mode from C to G. -/
private def hybridMeasure (p : Pos) (isC : Bool) := 2 * holes p + (if isC then 1 else 0)

private theorem measure_move {r c} (free : Free r c) (t a b m : Bool) :
    hybridMeasure (oriented (play r c t) m) b < hybridMeasure r a := by
  have := holes_play free t
  simp only [hybridMeasure, oriented_holes]
  cases a <;> cases b <;> simp <;> omega

private theorem IndexedHybridFile.winAt {f : IndexedHybridFile} (ok : f.check = true)
    (ext : ExtCertsSound f.extCerts) (k : Nat) :
    ∀ i n, f.nodes.lookup i = some n → ∀ r, hybridMeasure r n.isC = k →
      HybridCone n.isC n.rep.pos r → WWin n.whiteTurn r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i n row r hk path
    have payload := (Bool.and_eq_true_iff.mp (row_pass ok row)).2
    have st := Complete.board6ToPos_stacks n.rep.h n.rep.board
    have sw := path.toCone st
    have child (c : Col) (es : List HybridEdge) (passed : f.checkMove n c es = true)
        (legal : Free r c) : WWin (!n.whiteTurn) (play r c n.whiteTurn) := by
      obtain ⟨j,d,m,hj,turn,link⟩ := move_child (nodeFits ok row) passed path legal
      have smaller := measure_move legal n.whiteTurn n.isC d.isC m
      have win := ih _ (hk ▸ smaller) j d hj _ rfl link
      exact (oriented_win _ _ m).mp (turn ▸ win)
    cases kind : n.payload with
    | whiteFour =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨_,hw⟩,hb⟩ := payload
      exact .terminal ((four_cone sw true).mpr ((hasWhiteFourBool_spec _).mp hw))
        (fun black => by simp [(repFour_spec _ _).mpr ((four_cone sw false).mp black)] at hb)
    | pairLeaf cert =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨turn,certified⟩ := payload
      rw [turn]
      exact hybridPairLeaf certified sw
    | swTable idx w j m ks =>
      obtain ⟨turn, link⟩ := Bool.and_eq_true_iff.mp (kind ▸ payload)
      obtain ⟨t, found, passed⟩ := (Option.any_eq_true _ _).mp link
      obtain ⟨inRange, eq⟩ := Array.getElem?_eq_some_iff.mp found
      have table := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 idx inRange
      rw [beq_iff_eq.mp turn]
      exact tableLink_sound (eq ▸ table) passed sw
    | certExt j m =>
      obtain ⟨mode, link⟩ := Bool.and_eq_true_iff.mp (kind ▸ payload)
      obtain ⟨e, found, both⟩ := (Option.any_eq_true _ _).mp link
      obtain ⟨⟨turn,fit⟩,same⟩ := Bool.and_eq_true_iff.mp both |>.imp_left Bool.and_eq_true_iff.mp
      have g : n.isC = false := by simpa only [Bool.not_eq_true'] using mode
      have sourceFit := nodeFits ok row g
      have extFit : e.2.Fits := of_decide_eq_true fit
      have repEq : n.rep = orientRep e.2 m := of_decide_eq_true same
      have base : n.rep.gBoard sourceFit = orientG (e.2.gBoard extFit) m := by
        apply gBoardToPos_inj
        rw [Rep.gBoard_pos, orientG_pos, Rep.gBoard_pos, repEq, orientRep_pos]
      have gp : HybridCone false n.rep.pos r := g ▸ path
      obtain ⟨d,gc,rfl⟩ := gp.globalPath (n.rep.cap sourceFit)
      have steps : GCone (orientG (e.2.gBoard extFit) m) d := base ▸ gc
      have win := ext j e found extFit _ (gMirror_source steps)
      rw [beq_iff_eq.mp turn]
      exact (oriented_win _ _ m).mp (orientG_pos d m ▸ win)
    | castCToG j m cuts =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨mode,turn⟩,gate⟩,link⟩ := payload
      obtain ⟨d, hj, flags⟩ := (Option.any_eq_true _ _).mp link
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
      obtain ⟨⟨g, dt⟩, route⟩ := flags
      have fit : n.rep.Fits := by
        unfold strictCToGGateCheck at gate
        split at gate <;> first | assumption | contradiction
      obtain ⟨b, steps, eq⟩ := strictCToGGate_sound fit gate sw
      have gp : HybridCone false n.rep.pos r := eq ▸ HybridCone.global (n.rep.cap fit) steps
      have hit := route_sound route st gp
      have smaller : hybridMeasure (oriented r m) d.isC < k := by
        rw [← hk, mode, g]
        simp [hybridMeasure, oriented_holes]
      have win := ih _ smaller j d hj _ rfl (g ▸ hit)
      rw [turn]
      exact (oriented_win _ _ m).mp (dt ▸ win)
    | whiteStep c edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, decide_eq_true_eq] at payload
      obtain ⟨⟨⟨turn,live⟩,free⟩,edgesOK⟩ := payload
      have legal := (free_cone sw c).mpr free
      rw [turn]
      apply WWin.white (hybrid_cone_live sw (hybridLiveCheck_sound live)) c legal
      simpa only [turn, Bool.not_true] using child c edges edgesOK legal
    | blackStep edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at payload
      obtain ⟨⟨turn,live⟩,allMoves⟩ := payload
      rw [turn]
      apply WWin.black (hybrid_cone_live sw (hybridLiveCheck_sound live))
      intro c legal
      have free := (free_cone sw c).mp legal
      have passed := allMoves c
      rw [blackColumn, ite_eq_left free] at passed
      simpa only [turn, Bool.not_false] using child c _ passed legal

theorem IndexedHybridFile.soundNode {f : IndexedHybridFile} (ok : f.check = true)
    (ext : ExtCertsSound f.extCerts) {i n} (row : f.nodes.lookup i = some n) {r}
    (path : HybridCone n.isC n.rep.pos r) : WWin n.whiteTurn r :=
  winAt ok ext _ i n row r rfl path

theorem IndexedHybridFile.soundC {f : IndexedHybridFile} (ok : f.check = true)
    (ext : ExtCertsSound f.extCerts) {i n} (row : f.nodes.lookup i = some n) (mode : n.isC = true)
    {r} (path : Cone n.rep.pos r) : WWin n.whiteTurn r :=
  soundNode ok ext row (mode ▸ HybridCone.col path)

/-- Taking `i = 0` gives the G-root theorem. External certificates are themselves full-cone results. -/
theorem IndexedHybridFile.sound {f : IndexedHybridFile} (ok : f.check = true)
    (ext : ExtCertsSound f.extCerts) {i n} (row : f.nodes.lookup i = some n) (mode : n.isC = false) :
    ∀ b', GCone (n.rep.gBoard (nodeFits ok row mode)) b' → WWin n.whiteTurn (gBoardToPos b') :=
  fun _ path => soundNode ok ext row (mode ▸ HybridCone.global _ path)

/- A height-nine column with three white stones has two G move variants. The direct
   move links to a G leaf. The repaired move links through one SW air rank to a
   reflected C leaf. Each replay block below can be decided independently. -/
namespace HybridPilot

private def tower (stones : Nat) : Rep :=
  ⟨9,fun c => if c = 0 then ⟨stones,0⟩ else ⟨0,0⟩⟩

private def direct : HybridEdge := ⟨0,0,1,false,[],[]⟩

private def repaired : HybridEdge :=
  ⟨0,1,2,true,[fun c => ((tower 4).cols c).len+2],[]⟩

private def file (edges : List HybridEdge) : IndexedHybridFile :=
  ⟨3,.fork (.single ⟨tower 3,false,true,.whiteStep 0 edges⟩)
    (.fork (.single ⟨tower 4,false,false,.whiteFour⟩)
      (.single ⟨mirrorRep (tower 4),true,false,.whiteFour⟩)),#[],#[]⟩

private theorem firstBlock : (file [repaired,direct]).checkBlock 0 1 = true := by decide +kernel
private theorem lastBlock : (file [repaired,direct]).checkBlock 1 2 = true := by decide +kernel

example : (file [repaired,direct]).check = true :=
  IndexedHybridFile.checkOfBlocks [1,2] (by decide +kernel)
    ⟨firstBlock,lastBlock,trivial⟩ (by decide +kernel)

example : (file [direct]).checkBlock 0 1 = false := by decide +kernel

end HybridPilot

end PairLeaf180.AllEven

#print axioms PairLeaf180.AllEven.IndexedHybridFile.sound

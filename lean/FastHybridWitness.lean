import HybridSoundness
import ForcedWindowCone

namespace PairLeaf180.AllEven.FastHybridWitness
open SW
open Lean Elab Command in
run_cmd
  for (mod, names) in [(`HybridSoundness, [`IndexedHybridFile.checkPayload, `tableLinkCheck, `blackRowIndex,
      `IndexedHybridFile.edgeCheck,`checkFan,`moveVariants,`insertEdge,`IndexedHybridFile.checkMove,
      `IndexedHybridFile.blackColumn,`routeCheck]),
      (`SWTableChecker, [`IndexedFile.whiteAt, `IndexedFile.blackAt, `IndexedFile.white_eq,
          `IndexedFile.black_eq, `RowTree.size_rows, `RowTree.rows, `leafWitness,`walkCheckP,`walkCheckP_eq,
          `orientedP,`oriented_pos,`variantsFromP,`variantsFromP_eq,`successorsP,`successorsP_eq,
          `allCols,`allCols_iff,`freeP,`freeP_eq])] do
    for short in names do
      let n := mkPrivateNameCore mod (`PairLeaf180.AllEven ++ short)
      unless (← getEnv).contains n do throwError "missing pinned checker declaration {n}"
      modifyEnv fun env => addAlias env (`PairLeaf180.AllEven.FastHybridWitness ++ short) n

/-- A sparse index of the SW rows actually mentioned by this witness. -/
inductive RefTree where
  | empty
  | branch (white : Bool) (row : Nat) (rep : Rep) (left right : RefTree)

private def rowKey (w : Bool) (i : Nat) := 2*i+w.toNat

def RefTree.fetch (w : Bool) (i : Nat) : RefTree → Option Rep
  | .empty => none
  | .branch v j p l r =>
    if w=v ∧ i=j then some p
    else if rowKey w i < rowKey v j then l.fetch w i else r.fetch w i

def RefTree.check (read : Bool → Nat → Option Rep) : RefTree → Bool
  | .empty => true
  | .branch w i p l r => decide (read w i = some p) && l.check read && r.check read

theorem RefTree.fetch_ok {read : Bool → Nat → Option Rep} {w i p} {t : RefTree} (ok : t.check read=true)
    (hit : t.fetch w i=some p) : read w i=some p := by
  induction t with
  | empty => contradiction
  | branch v j q l r hl hr =>
    have ⟨⟨one,left⟩,right⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    simp only [fetch] at hit
    split at hit
    next eq => obtain ⟨rfl,rfl⟩ := eq; cases hit; exact of_decide_eq_true one
    next =>
      split at hit
      · exact hl left hit
      · exact hr right hit

def readFile (t : TableFile) (w : Bool) (i : Nat) : Option Rep :=
  if w then t.table.whiteAt i else t.table.blackAt (blackRowIndex t.table i)

def readIndexed (s : IndexedFile) (w : Bool) (i : Nat) : Option Rep :=
  if w then (s.whites.lookup i).map WhiteRow.rep
  else if i<s.nl then (s.leaves.lookup i).map LeafRow.rep
  else (s.nodes.lookup (i-s.nl)).map BlackRow.rep

theorem readIndexed_eq (s : IndexedFile) : readIndexed s=readFile s.file := by
  funext w i
  cases w with
  | true => exact congrFun (IndexedFile.white_eq s) i
  | false =>
    have size : s.file.table.leaves.size=s.nl := RowTree.size_rows s.leaves
    simp only [readIndexed,readFile,Bool.false_eq_true,↓reduceIte,blackRowIndex,size]
    split
    · exact congrFun (IndexedFile.black_eq s) (.leaf i)
    · exact congrFun (IndexedFile.black_eq s) (.node (i-s.nl))

def Bound (v : Array RefTree) (ts : Array TableFile) :=
  ∀ (i : Nat) (t : RefTree), v[i]?=some t → ∃ f, ts[i]?=some f ∧ t.check (readFile f)=true

theorem boundOf {v : Array RefTree} {ts : Array TableFile}
    (size : v.size=ts.size)
    (each : ∀ i : Fin v.size, v[i.val].check (readFile ts[(i.cast size).val])=true) :
    Bound v ts := by
  intro i t hit
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp
    (show v.toList[i]?=some t by simpa using hit)
  have hv : i<v.size := by simpa using hi
  have hx : v[i]=t := by simpa using eq
  have ht : i<ts.size := size ▸ hv
  refine ⟨ts[i],by simp [ht],?_⟩
  simpa only [← hx,Fin.val_cast] using each ⟨i,hv⟩

private def packedEdge (f : IndexedHybridFile) (n : HybridNode) (q : Rep) (e : HybridEdge) :=
  (f.nodes.lookup e.dst).any fun d => (d.whiteTurn == !n.whiteTurn) &&
    (if d.isC then walkCheckP q (orientedP d.rep e.mirrored) e.cMarks
     else routeCheck n.isC false q.pos d.rep e.mirrored e.cMarks e.gCuts)

private theorem packedEdge_eq (f : IndexedHybridFile) (n : HybridNode) (q : Rep) (e : HybridEdge) :
    packedEdge f n q e=IndexedHybridFile.edgeCheck f n q.pos e := by
  unfold packedEdge IndexedHybridFile.edgeCheck
  congr 1; funext d
  cases h : d.isC <;> simp [h,routeCheck,walkCheckP_eq,oriented_pos]

private def packedFan (test : Rep → HybridEdge → Bool) (c : Col) : Nat → List Rep → List HybridEdge → Bool
  | _,[],[] => true
  | i,q::qs,e::es => (e.move==c && e.vr==i && test q e) && packedFan test c (i+1) qs es
  | _,_,_ => false

private theorem fan_eq (f : IndexedHybridFile) (n : HybridNode) (c : Col) (i qs es) :
    packedFan (packedEdge f n) c i qs es=checkFan (IndexedHybridFile.edgeCheck f n) c i (qs.map Rep.pos) es := by
  induction qs generalizing i es with
  | nil => cases es <;> rfl
  | cons q qs ih => cases es <;> simp [packedFan,checkFan,packedEdge_eq,ih]

private def packedMove (f : IndexedHybridFile) (n : HybridNode) (before : List Rep)
    (c : Col) (es : List HybridEdge) :=
  packedFan (packedEdge f n) c 0 (variantsFromP before n.rep c n.whiteTurn) (es.foldr insertEdge [])

private theorem move_eq (f : IndexedHybridFile) (n : HybridNode) (hc : n.isC=true) (c es) :
    packedMove f n (successorsP n.rep) c es=IndexedHybridFile.checkMove f n c es := by
  simp [packedMove,IndexedHybridFile.checkMove,moveVariants,hc,fan_eq,variantsFromP_eq,successorsP_eq,variantsList]

private def colBlack (f : IndexedHybridFile) (n : HybridNode) (es : List HybridEdge) :=
  let before := successorsP n.rep
  allCols fun c =>
    let col := es.filter fun e => e.move==c
    bif freeP n.rep c then packedMove f n before c col else col.isEmpty

private theorem black_eq (f : IndexedHybridFile) (n : HybridNode) (hc : n.isC=true) (es) :
    colBlack f n es=decide (∀ c,IndexedHybridFile.blackColumn f n es c=true) := by
  apply Bool.eq_iff_iff.mpr
  rw [colBlack,allCols_iff,decide_eq_true_iff]
  apply forall_congr'; intro c
  by_cases h : Free n.rep.pos c <;>
    simp [freeP_eq,h,IndexedHybridFile.blackColumn,move_eq f n hc]

def node (f : IndexedHybridFile) (views : Array RefTree) (n : HybridNode) : Bool :=
  match n.payload with
  | .pairLeaf cert => (n.isC || decide n.rep.Fits) && (!n.whiteTurn &&
      (ForcedWindowCone.certCheck n.rep cert || leafCheck n.rep cert))
  | .swTable t w i m ks => (n.isC || decide n.rep.Fits) && ((n.whiteTurn == w) &&
      (views[t]?.bind (fun map => map.fetch w i)).any (fun p => walkCheckP n.rep (orientedP p m) ks))
  | .blackStep es => if n.isC then !n.whiteTurn && hybridLiveCheck n.rep && colBlack f n es
    else ({f with tables := #[]} : IndexedHybridFile).checkNode n
  | .whiteStep c es => if n.isC then n.whiteTurn && hybridLiveCheck n.rep && freeP n.rep c &&
        packedMove f n (successorsP n.rep) c es
    else ({f with tables := #[]} : IndexedHybridFile).checkNode n
  | _ => ({f with tables := #[]} : IndexedHybridFile).checkNode n

theorem node_ok (f : IndexedHybridFile) {vs ts} (bound : Bound vs ts)
    (n : HybridNode) (ok : node f vs n = true) : ({f with tables := ts} : IndexedHybridFile).checkNode n=true := by
  obtain ⟨p,c,b,tag⟩ := n
  cases tag with
  | pairLeaf cert =>
    obtain ⟨fit,black,pass⟩ := Bool.and_eq_true_iff.mp ok |>.imp_right Bool.and_eq_true_iff.mp
    exact Bool.and_eq_true_iff.mpr ⟨fit,Bool.and_eq_true_iff.mpr
      ⟨black,(Bool.or_eq_true_iff.mp pass).elim ForcedWindowCone.certCheck_sound id⟩⟩
  | swTable j w i m ks =>
    obtain ⟨fit,turn,link⟩ := Bool.and_eq_true_iff.mp ok |>.imp_right Bool.and_eq_true_iff.mp
    obtain ⟨dest,h,walk⟩ := (Option.any_eq_true ..).mp link
    obtain ⟨map,hm,row⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,valid⟩ := bound j map hm
    have actual := RefTree.fetch_ok valid row
    apply Bool.and_eq_true_iff.mpr
    refine ⟨fit,Bool.and_eq_true_iff.mpr ⟨turn,?_⟩⟩
    change (ts[j]?).any (fun file => tableLinkCheck file.table p w i m ks)=true
    rw [ht]; simp only [Option.any_some]
    rw [walkCheckP_eq,← oriented_pos] at walk
    cases w <;> simp only [readFile,tableLinkCheck,Bool.false_eq_true,↓reduceIte,linkCheck] at actual ⊢ <;>
      rw [actual] <;> exact walk
  | blackStep es =>
    cases c with
    | false => exact ok
    | true =>
      change (!b && hybridLiveCheck p && colBlack f _ es)=true at ok
      rw [black_eq f _ rfl] at ok
      exact ok
  | whiteStep col es =>
    cases c with
    | false => exact ok
    | true =>
      change (b && hybridLiveCheck p && freeP p col && packedMove f _ (successorsP p) col es)=true at ok
      rw [freeP_eq,move_eq f _ rfl] at ok
      exact ok
  | _ => exact ok

def block (f : IndexedHybridFile) (vs : Array RefTree) (first count : Nat) :=
  (List.range' first count).all fun i => (f.nodes.lookup i).any (node f vs)

theorem block_checked {f vs ts first count} (h : block f vs first count=true) (bound : Bound vs ts) :
    ({f with tables := ts} : IndexedHybridFile).checkBlock first count=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨n,hn,ok⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp h i hi)
  exact (Option.any_eq_true ..).mpr ⟨n,hn,node_ok f bound n ok⟩

def parts (f : IndexedHybridFile) (vs : Array RefTree) (first : Nat) : List Nat → Prop
  | [] => True
  | n::ns => block f vs first n=true ∧ parts f vs (first+n) ns

theorem parts_join {f vs s mid a b m n}
    (ha : parts f vs s a ∧ a.sum=m) (hb : parts f vs mid b ∧ b.sum=n)
    (eq : s+m=mid) : parts f vs s (a++b) ∧ (a++b).sum=m+n := by
  have append {s : Nat} {a b : List Nat} (x : parts f vs s a) (y : parts f vs (s+a.sum) b) :
      parts f vs s (a++b) := by
    induction a generalizing s with
    | nil => simpa using y
    | cons n ns ih => exact ⟨x.1, ih x.2 (by simpa [List.sum_cons,Nat.add_assoc] using y)⟩
  exact ⟨append ha.1 (by simpa [ha.2,eq] using hb.1),by simp [List.sum_append,ha.2,hb.2]⟩

theorem checked {f vs ts lengths} (bounds : Bound vs ts)
    (total : f.n ≤ lengths.sum) (proof : parts f vs 0 lengths)
    (tables : ({f with tables := ts} : IndexedHybridFile).tablesChecked=true) :
    ({f with tables := ts} : IndexedHybridFile).check=true := by
  apply IndexedHybridFile.checkOfBlocks (f := {f with tables := ts}) lengths total _ tables
  have go (s : Nat) (ns : List Nat) (p : parts f vs s ns) :
      ({f with tables := ts} : IndexedHybridFile).BlocksOK s ns := by
    induction ns generalizing s with
    | nil => trivial
    | cons k ks ih => exact ⟨block_checked p.1 bounds,ih _ p.2⟩
  exact go 0 lengths proof


section
open Lean Elab Command

deriving instance ToExpr for HybridEdge
deriving instance ToExpr for HybridPayload
deriving instance ToExpr for HybridNode
deriving instance ToExpr for RefTree

private abbrev Reader := StateT (List Nat) (Except String)

private def word : Reader Nat := fun xs =>
  match xs with
  | [] => .error "truncated witness row"
  | n::ns => .ok (n,ns)

private def flag : Reader Bool := do
  match ← word with
  | 0 => pure false
  | 1 => pure true
  | _ => throw "invalid Boolean"

private def column : Reader Col := do
  let c ← word
  if h : c<6 then pure ⟨c,h⟩ else throw "column out of range"

private def packed : Reader PackedCol := do
  let n ← word
  if n=0 then throw "missing column sentinel"
  return ⟨n.log2,n-2^n.log2⟩

private def board : Reader Rep := do
  return ⟨← word,six (← packed) (← packed) (← packed) (← packed) (← packed) (← packed)⟩

private def rank : Reader Rank := do
  return six (← word) (← word) (← word) (← word) (← word) (← word)

private def many (item : Reader α) : Reader (List α) := do
  let n ← word
  (List.range n).mapM fun _ => item

private def edge : Reader HybridEdge := do
  return ⟨← column,← word,← word,← flag,← many rank,← many word⟩

private def hybridRow : Reader HybridNode := do
  let p ← board
  let c ← flag
  let w ← flag
  let data ← match ← word with
    | 0 => pure HybridPayload.whiteFour
    | 1 => pure (.pairLeaf (leafWitness p))
    | 2 => pure (.swTable (← word) w (← word) (← flag) [])
    | 3 => pure (.certExt (← word) (← flag))
    | 4 => pure (.castCToG (← word) (← flag) (← many word))
    | 5 => pure (.whiteStep (← column) (← many edge))
    | 6 => pure (.blackStep (← many edge))
    | _ => throw "unknown hybrid payload"
  return ⟨p,c,w,data⟩

private def decode (item : Reader α) (line : String) : Except String α := do
  let words ← (line.splitOn " ").mapM fun s => s.toNat?.elim (.error "expected decimal word") pure
  let (x, rest) ← item.run words
  if rest.isEmpty then return x else throw "extra witness fields"

private def declare (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl {
    name,levelParams := [],type,value,hints := .regular 1,safety := .safe
  })

private def rowTree (stem : Name) (xs : Array Expr) (fuel lo width : Nat) : CommandElabM Expr := do
  let ty := mkConst ``HybridNode
  if width=0 then return mkApp (mkConst ``RowTree.empty) ty
  if width=1 then return mkApp2 (mkConst ``RowTree.single) ty xs[lo]!
  match fuel with
  | 0 => throwError "invalid tree height"
  | h+1 =>
    let l := width/2
    let a ← rowTree stem xs h lo l
    let b ← rowTree stem xs h (lo+l) (width-l)
    let t := mkApp5 (mkConst ``RowTree.fork) ty (mkNatLit l) (mkNatLit (width-l)) a b
    if width<24 then return t
    let name := stem.str s!"branch_{lo}_{width}"
    declare name (mkApp2 (mkConst ``RowTree) ty (mkNatLit width)) t
    return mkConst name

elab "fast_nodes " result:ident " from " input:str : command => do
  let name := (← getCurrNamespace) ++ result.getId
  let mut rows := #[]
  for line in input.getString.splitOn "\n" do
    if line.isEmpty then continue
    match decode hybridRow line with
    | .error e => throwErrorAt input "row {rows.size}: {e}"
    | .ok n => rows := rows.push (toExpr n)
  let tree ← rowTree name rows (rows.size.log2+2) 0 rows.size
  declare name (mkApp2 (mkConst ``RowTree) (mkConst ``HybridNode) (mkNatLit rows.size)) tree

private def sparseTree (rows : Array (Bool × Nat × Rep)) : Nat → Nat → Nat → RefTree
  | 0,_,_ => .empty
  | fuel+1,lo,width =>
    if width=0 then .empty else
    let left := width/2
    match rows[lo+left]? with
    | none => .empty
    | some (w,i,p) => .branch w i p (sparseTree rows fuel lo left)
        (sparseTree rows fuel (lo+left+1) (width-left-1))

elab "fast_refs " result:ident " from " input:str : command => do
  let name := (← getCurrNamespace) ++ result.getId
  let mut rows := #[]
  for line in input.getString.splitOn "\n" do
    if line.isEmpty then continue
    match decode (do return (← flag,← word,← board)) line with
    | .error e => throwErrorAt input "{e}"
    | .ok r => rows := rows.push r
  declare name (mkConst ``RefTree) (toExpr (sparseTree rows (rows.size.log2+2) 0 rows.size))

end

#print axioms block_checked
#print axioms checked

end PairLeaf180.AllEven.FastHybridWitness


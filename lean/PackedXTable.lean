import PackedRows

namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut.XTable

structure XBook where
  ne : Nat
  nb : Nat
  nw : Nat
  exts : AllEven.RowTree XExtRow ne
  nodes : AllEven.RowTree XBlackRow nb
  whites : AllEven.RowTree XWhiteRow nw

def XBook.table (s : XBook) : XTable :=
  ⟨#[], RowTree.rows s.exts, RowTree.rows s.nodes, RowTree.rows s.whites⟩

def XBook.fetchW (s : XBook) (i : Nat) := (s.whites.lookup i).map XWhiteRow.rep
def XBook.fetchB (s : XBook) : XIndex → Option Rep
  | .ext i => (s.exts.lookup i).map XExtRow.rep
  | .node i => (s.nodes.lookup i).map XBlackRow.rep
  | .leaf _ => none

theorem XBook.fetchW_eq (s : XBook) : s.fetchW = s.table.whiteAt := by
  funext i
  simp only [XBook.fetchW,XTable.whiteAt,XBook.table,RowTree.lookup_rows]

theorem XBook.fetchB_eq (s : XBook) : s.fetchB = s.table.blackAt := by
  funext i
  cases i <;> simp [XBook.fetchB,XTable.blackAt,XBook.table,RowTree.lookup_rows]

def vars (p : Rep) (c : Col) (x : Bool) := variantsFromP (successorsP p) p c x
theorem vars_eq (p : Rep) (c : Col) (x : Bool) :
    (vars p c x).map Rep.pos = variantsList p.pos c x := by
  rw [vars, variantsFromP_eq, successorsP_eq]
  rfl

def bEdge (s : XBook) (p : Rep) (link : Link Nat) :=
  !repFour p false && anyFreeP p && linkCheckP s.fetchW p link
def wEdge (s : XBook) (p : Rep) : XReply → Bool
  | .win => repFour p true
  | .next link => anyFreeP p && linkCheckP s.fetchB p link

theorem bEdge_eq (s : XBook) (p : Rep) (l : Link Nat) :
    bEdge s p l = blackEdgeX s.table p.pos l := by
  simp only [bEdge,blackEdgeX,repFourEq,anyFreeP_eq,linkCheckP_eq,XBook.fetchW_eq]
theorem wEdge_eq (s : XBook) (p : Rep) (l : XReply) :
    wEdge s p l = whiteEdgeX s.table p.pos l := by
  cases l <;> simp only [wEdge,whiteEdgeX,repFourEq,anyFreeP_eq,linkCheckP_eq,XBook.fetchB_eq]

def checkB (s : XBook) (r : XBlackRow) := repCheck r.rep &&
  Check.allCols fun c => if freeP r.rep c then
    (vars r.rep c false).all fun v => r.edges.any (bEdge s v) else true
def checkW (s : XBook) (r : XWhiteRow) := repCheck r.rep && freeP r.rep r.reply &&
  (vars r.rep r.reply true).all fun v => r.edges.any (wEdge s v)

theorem checkB_eq (s : XBook) (r : XBlackRow) :
    checkB s r = blackCheckX s.table r := by
  simp only [checkB,blackCheckX,freeP_eq,decide_eq_true_eq,← vars_eq,List.all_map,Function.comp_def,
    show bEdge s = fun v l => blackEdgeX s.table v.pos l from funext fun v => funext (bEdge_eq s v)]
theorem checkW_eq (s : XBook) (r : XWhiteRow) :
    checkW s r = whiteCheckX s.table r := by
  simp only [checkW,whiteCheckX,freeP_eq,← vars_eq,List.all_map,Function.comp_def,
    show wEdge s = fun v l => whiteEdgeX s.table v.pos l from funext fun v => funext (wEdge_eq s v)]

def testTree {n} (t : AllEven.RowTree α n) (f : α → Bool) (i : Nat) :=
  (t.lookup i).any f

theorem allTree {n} {t : AllEven.RowTree α n} {f : α → Bool}
    (pass : RangeOK (testTree t f) 0 n) : (RowTree.rows t).toList.all f = true := by
  apply List.all_eq_true.mpr
  intro y mem
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  have h := pass i (Nat.zero_le _) (RowTree.size_rows t ▸ hi)
  have atI : t.lookup i = some y := by
    rw [RowTree.lookup_rows]
    exact Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
  simpa only [testTree,atI,Option.any_some] using h

def extWin (r : XExtRow) := ∀ q, Cone r.rep.pos q → WWin false q

def leafPass (p : Rep) :=
  repCheck p && (ForcedWindowCone.findMatching? p).isSome
theorem leafWin {p : Rep} (h : leafPass p = true) :
    ∀ r, Cone p.pos r → WWin false r := by
  obtain ⟨well,mat⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨even,stack,live⟩ := rep_ok' well
  cases hm : ForcedWindowCone.findMatching? p with
  | none => rw [hm] at mat; contradiction
  | some m =>
    have ck : ForcedWindowCone.check p m = true := List.find?_some hm
    intro r path
    obtain ⟨M,_,good⟩ := ForcedWindowCone.sound ck path
    exact Complete.pairleaf_implies_wwin (TableExt.cone_live' path live)
      (TableExt.cone_even' path even) (TableExt.cone_stacks' path stack) ⟨M,good⟩

def checkE (r : XExtRow) : Bool :=
  match r.proof with
  | .direct .paired => leafPass r.rep || proofOK r.rep.pos r.proof
  | _ => proofOK r.rep.pos r.proof

theorem checkE_sound {r : XExtRow} (pass : checkE r = true) : extWin r := by
  unfold checkE at pass
  split at pass
  · rcases Bool.or_eq_true_iff.mp pass with h | h
    · exact leafWin h
    · exact proofOK_sound (Complete.board6ToPos_stacks _ _) h
  · exact proofOK_sound (Complete.board6ToPos_stacks _ _) pass

theorem XBook.structOK (s : XBook)
    (nodes : RangeOK (testTree s.nodes (checkB s)) 0 s.nb)
    (whites : RangeOK (testTree s.whites (checkW s)) 0 s.nw) :
    s.table.checkStruct = true := by
  have b := allTree nodes
  have w := allTree whites
  have eb : checkB s = blackCheckX s.table := funext (checkB_eq s)
  have ew : checkW s = whiteCheckX s.table := funext (checkW_eq s)
  rw [eb] at b
  rw [ew] at w
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,b⟩,w⟩

theorem XBook.extOK (s : XBook) (exts : RangeOK (testTree s.exts checkE) 0 s.ne) :
    ∀ r ∈ s.table.exts, extWin r := fun r mem =>
  checkE_sound (List.all_eq_true.mp (allTree exts) r (Array.mem_toList_iff.mpr mem))

theorem treeMember {n} {t : AllEven.RowTree α n} {i : Nat} {v : α} (h : t.lookup i = some v) :
    v ∈ RowTree.rows t := by
  rw [RowTree.lookup_rows] at h
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp h
  exact eq ▸ Array.getElem_mem hi

def ExtRange (s : XBook) (a b : Nat) := ∀ i, a ≤ i → i < b →
  ∀ r, s.exts.lookup i = some r → extWin r
theorem extJoin {s a b c} (l : ExtRange s a b) (r : ExtRange s b c) : ExtRange s a c := by
  intro i hi hj
  by_cases h : i < b
  · exact l i hi h
  · exact r i (by omega) hj
theorem extDec {s a b} (ok : RangeOK (testTree s.exts checkE) a b) : ExtRange s a b := by
  intro i hi hj r hr
  apply checkE_sound
  simpa only [testTree,hr,Option.any_some] using ok i hi hj
theorem extBind {s : XBook} (i : Nat) {r : XExtRow} (bound : s.exts.lookup i = some r)
    (proof : extWin r) : ExtRange s i (i+1) := by
  intro j lo hi v hv
  obtain rfl : j=i := by omega
  rw [bound] at hv
  cases hv
  exact proof
theorem XBook.boundExts (s : XBook) (ok : ExtRange s 0 s.ne) : ∀ r ∈ s.table.exts, extWin r := by
  intro r mem
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem mem
  have sz : s.table.exts.size = s.ne := RowTree.size_rows s.exts
  apply ok i (Nat.zero_le _) (sz ▸ hi) r
  rw [RowTree.lookup_rows]
  exact Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩

theorem emptyRange (f : Nat → Bool) : RangeOK f 0 0 := by intro i lo hi; omega
theorem emptyExt (s : XBook) : ExtRange s 0 0 := by intro i lo hi; omega

#print axioms XBook.structOK
#print axioms XBook.extOK
end PairLeaf180.W5

import W13PackedX

namespace PairLeaf180.W14.X
open SW AllEven MidCut MidCut.Check MidCut.XTable W5
set_option maxHeartbeats 1000000

def looked {ι} (fetch : ι → Option Rep) (v : Rep) (l : Link ι) :=
  linkCheckP fetch v l

private theorem any_guard (b : Bool) (xs : List α) (f : α → Bool) :
    (b && xs.any f) = xs.any (fun l => b && f l) := by
  cases b <;> simp

def black (s : XBook) (r : XBlackRow) := withRep r.rep fun p =>
  let before := successorsP p
  repCheck p && Check.allCols fun c => if freeP p c then
    (variantsFromP before p c false).all fun v => withRep v fun z =>
      ((!repFour z false && anyFreeP z) && r.edges.any (looked s.fetchW z))
    else true
def white (s : XBook) (r : XWhiteRow) := withRep r.rep fun p =>
  repCheck p && freeP p r.reply &&
    (vars p r.reply true).all (fun v => withRep v fun z => r.edges.any (wEdge s z))
def ext (r : XExtRow) := withRep r.rep fun p => checkE ⟨p,r.proof⟩

theorem black_eq (s r) : black s r = checkB s r := by
  simp only [black,withRep_eq,any_guard,looked,checkB,vars]
  rfl
theorem white_eq (s r) : white s r = checkW s r := by simp only [white,withRep_eq,checkW]
theorem ext_eq (r) : ext r = checkE r := by simp only [ext,withRep_eq]

theorem bRange {s a b} (h : RangeOK (testTree s.nodes (black s)) a b) :
    RangeOK (testTree s.nodes (checkB s)) a b := by simpa only [funext (black_eq s)] using h
theorem wRange {s a b} (h : RangeOK (testTree s.whites (white s)) a b) :
    RangeOK (testTree s.whites (checkW s)) a b := by simpa only [funext (white_eq s)] using h
theorem eRange {s a b} (h : RangeOK (testTree s.exts ext) a b) : ExtRange s a b :=
  extDec (by simpa only [funext ext_eq] using h)

#print axioms bRange
#print axioms wRange
#print axioms eRange
end PairLeaf180.W14.X

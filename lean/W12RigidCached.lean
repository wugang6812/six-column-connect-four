import W12RigidFast

namespace PairLeaf180.W5.W12RigidCached
open SW AllEven MidCut.Check W12Rigid

def test {h n} (t : RowTree (Row h) n) (r : Row h) :=
  if r.leaf then cachedPoint r else
    withRep r.fixed.rep fun p => RigidTurbo.test (mapTree Row.fixed t) {r.fixed with rep := p}

theorem same {h n} (t : RowTree (Row h) n) : test t = W12RigidFast.test t := by
  funext r
  simp only [test,W12RigidFast.test,withRep_eq]

theorem original {h n lo hi} {t : RowTree (Row h) n}
    (v : RangeOK (testTree t (test t)) lo hi) :
    RangeOK (testTree (mapTree Row.fixed t) (fixedTest (mapTree Row.fixed t))) lo hi :=
  W12RigidFast.original (by simpa only [same] using v)

#print axioms original
end PairLeaf180.W5.W12RigidCached

import W12Rigid

namespace PairLeaf180.W5.W12RigidFast
open SW AllEven MidCut.Check W12Rigid

def test {h n} (t : RowTree (Row h) n) (r : Row h) :=
  if r.leaf then cachedPoint r else RigidTurbo.test (mapTree Row.fixed t) r.fixed

theorem original {h n lo hi} {t : RowTree (Row h) n}
    (v : RangeOK (testTree t (test t)) lo hi) :
    RangeOK (testTree (mapTree Row.fixed t) (fixedTest (mapTree Row.fixed t))) lo hi := by
  intro i l u
  obtain ⟨r,lk,ok⟩ := (Option.any_eq_true _ _).mp (v i l u)
  apply (Option.any_eq_true _ _).mpr
  refine ⟨r.fixed, ?_, ?_⟩
  · rw [map_lookup,lk]; rfl
  · by_cases lf : r.leaf = true
    · simpa only [test,lf,ite_true,fixedTest,Row.fixed,← point_eq] using ok
    · apply RigidTurbo.test_ok
      simpa [test,lf] using ok

#print axioms original
end PairLeaf180.W5.W12RigidFast

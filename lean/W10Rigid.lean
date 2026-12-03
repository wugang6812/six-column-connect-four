import PackedRigid
import CeilingAndTallCol

namespace PairLeaf180.W5.RigidTurbo
open SW AllEven MidCut.Check MidCut.XTable

open Lean Elab Command in
run_cmd
  let n := mkPrivateNameCore `CeilingAndTallCol `PairLeaf180.AllEven.other_before
  unless (← getEnv).contains n do throwError "Missing frozen four-before lemma"
  modifyEnv fun env => addAlias env `PairLeaf180.W5.RigidTurbo.fourBefore n

def step {n} (t : RowTree FixedRow n) (r : FixedRow) (c : Col) : Bool :=
  if freeP r.rep c then
    match r.reply c with
    | none => false
    | some e => withRep (playRep r.rep c false) fun q =>
      freeP q e && repCheck q && withRep (playRep q e true) fun v =>
        (t.lookup (r.next c)).any (fun x => samePosP x.rep v) || repFour v true
  else true

theorem step_ok {n} {t : RowTree FixedRow n} {r : FixedRow} {c}
    (ok : step t r c = true) : fixedStep t r c = true := by
  unfold step at ok
  unfold fixedStep
  split at ok <;> rename_i h
  · rw [ite_eq_left h]
    cases ans : r.reply c with
    | none => simp [ans] at ok
    | some e =>
      simp only [ans,withRep_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
      obtain ⟨⟨free,well⟩,last⟩ := ok
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
      refine ⟨⟨well,free⟩,?_⟩
      rcases last with hit | white
      · exact Or.inr hit
      · refine Or.inl ⟨?_,white⟩
        apply Bool.eq_false_iff.mpr
        intro black
        have bad := (repFour_spec ..).mp black
        rw [← play_pos] at bad
        exact ((rep_ok' well).2.2.1) (fourBefore (x := false) bad)
  · rw [ite_eq_right h]

def test {n} (t : RowTree FixedRow n) (r : FixedRow) :=
  if r.leaf then pointPass r.rep else repCheck r.rep && allCols (step t r)

theorem test_ok {n} {t : RowTree FixedRow n} {r} (ok : test t r = true) : fixedTest t r = true := by
  cases lf : r.leaf with
  | true => simpa [test,fixedTest,lf] using ok
  | false =>
    simp [test,lf,allCols_iff] at ok
    simp [fixedTest,lf,allCols_iff]
    exact ⟨ok.1, fun c => step_ok (ok.2 c)⟩

theorem original {n} {t : RowTree FixedRow n} {lo hi}
    (verified : RangeOK (testTree t (test t)) lo hi) : RangeOK (testTree t (fixedTest t)) lo hi := by
  intro i lower upper
  obtain ⟨r,atRow,ok⟩ := (Option.any_eq_true _ _).mp (verified i lower upper)
  exact (Option.any_eq_true _ _).mpr ⟨r,atRow,test_ok ok⟩

#print axioms original
end PairLeaf180.W5.RigidTurbo

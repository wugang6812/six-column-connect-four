import W14X
namespace PairLeaf180.W14.XLeaf
open SW AllEven MidCut MidCut.Check MidCut.XTable W5
set_option maxHeartbeats 1000000
open Lean Elab Command in
run_cmd
  for s in [`air_front,`airRank,`addAir] do
    let n := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    modifyEnv fun env => addAlias env (`PairLeaf180.W14.XLeaf ++ s) n

def airRanks (p : Rep) := (allowedRanksP p).all fun k =>
  Check.allCols (fun c => k c == (p.cols c).len+2)

private theorem constantList {a : α} (xs : List α) (h : ∀ v ∈ xs, v=a) :
    xs = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,h x (by simp),← ih (fun v hv => h v (by simp [hv]))]

theorem airLeaf {p : Rep} (a : airRanks p = true) (headroom : ∀ c, (p.cols c).len+2 ≤ p.h)
    (ok : pointPass p = true) : ConeWin p := by
  obtain ⟨m,_,hm⟩ := List.any_eq_true.mp ok
  obtain ⟨M,pl⟩ := matching_ok ((pointCheckP_eq p m).symm.trans hm)
  have ht (c : Col) : (Complete.posToBoard6 p.pos).ht c = (p.cols c).len := by
    change (p.cols c).len+1-1 = _; omega
  have lift (i : Nat) : PairLeafProp (p.h+2*i) (Complete.posToBoard6 p.pos) M := by
    induction i with
    | zero => simpa using pl
    | succ i ih =>
      have next := air_monotonicity (b := Complete.posToBoard6 p.pos) (M := M)
        (fun c => by rw [ht]; have := headroom c; omega) ih
      simpa [Nat.mul_succ,Nat.add_assoc] using next
  intro r path
  rw [cone_series] at path
  obtain ⟨xs,allowed,rfl⟩ := path
  have h : xs = List.replicate xs.length (airRank p.pos) := constantList xs (fun k hk => by
    have mem : k ∈ allowedRanksP p := allowedRanksP_eq p ▸ mem_allowedRanks.mpr (allowed k hk)
    have same := Check.allCols_iff.mp (List.all_eq_true.mp a k mem)
    exact funext fun c => of_decide_eq_true (same c))
  have stacked : ∀ c, Stack (p.pos.col c) := Complete.board6ToPos_stacks _ _
  have air := air_front p.pos stacked [] (by simp) xs.length
  simp only [List.append_nil] at air
  rw [h,air]
  exact Complete.pairleaf_cert_wwin stacked ⟨M,lift _⟩

def quick (p : Rep) :=
  ((allowedRanksP p).isEmpty || (decide (∀ c, (p.cols c).len+2 ≤ p.h) && airRanks p)) && pointPass p
theorem quickSound {p} (h : quick p = true) : ConeWin p := by
  obtain ⟨cases,point⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp cases with rigid | flat
  · exact rigidWin rigid (pointWin point)
  · obtain ⟨room,air⟩ := Bool.and_eq_true_iff.mp flat
    exact airLeaf air (of_decide_eq_true room) point

def test (r : XExtRow) := withRep r.rep fun p => quick p || checkE ⟨p,r.proof⟩
theorem extRange {s a b} (h : RangeOK (testTree s.exts test) a b) : ExtRange s a b := by
  intro j hj hi r atJ
  have ok := h j hj hi
  simp only [testTree,atJ,Option.any_some,test,withRep_eq,Bool.or_eq_true] at ok
  exact ok.elim quickSound (fun q => checkE_sound q)
#print axioms airLeaf
#print axioms quickSound
#print axioms extRange
end PairLeaf180.W14.XLeaf

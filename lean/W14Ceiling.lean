import W13Ceiling
import W10Turbo

namespace PairLeaf180.W14.Ceiling
open SW AllEven W5
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

open Lean Elab Command in
run_cmd
  for (mod, ns, names) in [
      (`CeilingAndTallCol, `PairLeaf180.AllEven, [`WinBelow, `FinitePL, `LeafOrientation,
        `leafCheck, `matching, `MapOK, `wordMask, `wordMask_test, `InWord, `color,
        `Model, `rowOKWith, `balance, `displacement, `checkLiftBlock]),
      (`SWTableChecker, `PairLeaf180.AllEven, [`matchingCheckP, `matchingCheckP_eq,
        `withNat, `withNat_eq, `withSix, `six_eta]),
      (`W10Turbo, `PairLeaf180.W5.Turbo, [`matchingWithPartner])] do
    for decl in names do
      let n := mkPrivateNameCore mod (ns ++ decl)
      unless (← getEnv).contains n do throwError "Missing imported constant {n}"
      modifyEnv fun env => addAlias env (`PairLeaf180.W14.Ceiling ++ decl) n

private theorem boundedFour {P : Col → Nat → Prop} {H : Nat}
    (bound : ∀ c y, P c y → y < H) (won : hasFourProp P) : WinBelow H P := by
  obtain ⟨r,a,win⟩ := (Encoding.four_iff P).mp won
  have hr := bound _ _ (win 0)
  exact ⟨⟨r,by omega⟩,a,fun i => ⟨bound _ _ (win i),win i⟩⟩

private theorem finiteOfPair {H b} {m : CrossPairing b} (s : PairLeafProp H b m) :
    FinitePL H b m := by
  have cap := s.2.1
  have cross {c y} : isCrossCell b c y → y < H := by
    rintro ⟨odd,rfl⟩
    have := cap c
    have := s.1
    omega
  refine ⟨s.1,cap,fun o ho => ⟨boundedFour ?_ (s.2.2 o ho).1,?_⟩⟩
  · rintro c y (w | u | ⟨cr,_⟩)
    · exact Nat.lt_of_lt_of_le w.1 (cap c)
    · exact u.2.1
    · exact cross cr
  · intro r a cand
    have win := (s.2.2 o ho).2 (a.win r) (by simpa only [Encoding.win_col,Encoding.win_row] using cand)
    simp only [Encoding.win_col,Encoding.win_row] at win
    refine ⟨win.1,fun last gravity => boundedFour ?_ (win.2 last gravity)⟩
    rintro c y (w | ⟨u,_⟩ | ⟨cr,_,_⟩)
    · exact Nat.lt_of_lt_of_le w.1 (cap c)
    · exact u.2.1
    · exact cross cr

private theorem boardBits (s : Columns) :
    (⟨fun c => (s c).length, fun c y => (wordMask false (s c)).testBit y⟩ : Board6) = toBoard6 10 s := by
  congr 1
  funext c y
  apply Bool.eq_iff_iff.mpr
  simp only [wordMask_test, InWord, toBoard6, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']

def fastLeaf (s : Columns) (p : Partners) :=
  matchingCheckP 12 (fun c => (s c).length) (fun c => wordMask false (s c)) p

theorem fastLeaf_sound {s p} (h : fastLeaf s p = true) : leafCheck 10 false s p = true := by
  rw [fastLeaf, matchingCheckP_eq, boardBits] at h
  obtain ⟨m,eq,ok⟩ := matchingWithPartner h
  subst p
  have legal : MapOK (toBoard6 10 s) m.partner := ⟨m.partner_invol,m.partner_ne,m.partner_odd⟩
  simp only [leafCheck,legal,↓reduceDIte,Bool.not_false,Bool.true_or,Bool.and_true,decide_eq_true_eq]
  exact finiteOfPair ok

def fastRow (rb : Int) (fetch : Nat → Option LiftCertNode) (nd : LiftCertNode) : Bool :=
  let s := decodeCeilingKey 10 nd.key
  match nd.instructions with
  | .replies _ => checkCeilingRow 10 false rb fetch nd
  | .pairLeaf p =>
    decide (ceilingKey 10 s = nd.key ∧ (∀ c, (s c).length ≤ 10) ∧
      nd.reserve = .unused ∧ balance s = rb) && fastLeaf s p

theorem fastRow_sound {rb fetch nd} (h : fastRow rb fetch nd = true) :
    checkCeilingRow 10 false rb fetch nd = true := by
  rcases nd with ⟨key,instr,o⟩
  cases instr with
  | replies => exact h
  | pairLeaf p =>
    obtain ⟨⟨eq,cap,rfl,bal⟩,leaf⟩ := (Bool.and_eq_true_iff.mp h).imp_left of_decide_eq_true
    simp only [checkCeilingRow,rowOKWith]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨eq,cap,by simp,by simp,?_⟩,fastLeaf_sound leaf⟩
    simpa [displacement] using bal

def block {n} (s : Columns) (t : LiftTree n) (i len : Nat) :=
  (List.range' i len).all fun j => (t.lookup j).any (fastRow (balance s) t.lookup)

theorem block_sound {n s} {t : LiftTree n} {i len} (h : block s t i len = true) :
    W13.Ceiling.Block 10 s t i len := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨nd,atJ,row⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp h j hj)
  exact (Option.any_eq_true _ _).mpr ⟨nd,atJ,fastRow_sound row⟩

#print axioms fastLeaf_sound
#print axioms fastRow_sound
#print axioms block_sound
end PairLeaf180.W14.Ceiling

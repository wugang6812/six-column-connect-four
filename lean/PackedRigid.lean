import PackedXTable

namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut.XTable

structure FixedRow where
  rep : Rep
  leaf : Bool
  reply : Col → Option Col
  next : Col → Nat

def pointPass (p : Rep) :=
  (pairingPool' 3 ((List.finRange 6).filter (fun c => (p.cols c).len % 2 == 1))).any
    (pointCheckP p)

theorem pointWin {p : Rep} (h : pointPass p = true) : WWin false p.pos := by
  obtain ⟨m,_,hm⟩ := List.any_eq_true.mp h
  exact Complete.pairleaf_cert_wwin (Complete.board6ToPos_stacks _ _)
    (matching_ok ((pointCheckP_eq p m).symm ▸ hm))

def fixedStep {n} (t : AllEven.RowTree FixedRow n) (r : FixedRow) (c : Col) : Bool :=
  if freeP r.rep c then
    match r.reply c with
    | none => false
    | some e =>
      let q := playRep r.rep c false
      let v := playRep q e true
      repCheck q && freeP q e &&
        ((!repFour v false && repFour v true) || (t.lookup (r.next c)).any (fun x => samePosP x.rep v))
  else true

def fixedTest {n} (t : AllEven.RowTree FixedRow n) (r : FixedRow) :=
  if r.leaf then pointPass r.rep else repCheck r.rep && Check.allCols (fixedStep t r)

theorem fixedSound {n} (t : AllEven.RowTree FixedRow n)
    (pass : RangeOK (testTree t (fixedTest t)) 0 n) :
    ∀ r ∈ RowTree.rows t, WWin false r.rep.pos := by
  have each (r : FixedRow) (mem : r ∈ RowTree.rows t) :=
    List.all_eq_true.mp (allTree pass) r (Array.mem_toList_iff.mpr mem)
  suffices ∀ k r, holes r.rep.pos = k → r ∈ RowTree.rows t → WWin false r.rep.pos by
    exact fun r hr => this _ _ rfl hr
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r measure mem
    have h := each r mem
    by_cases lf : r.leaf = true
    · exact pointWin (by simpa [fixedTest,lf] using h)
    simp [fixedTest,lf,Check.allCols_iff] at h
    apply WWin.black (rep_ok' h.1).2.2
    intro c fc
    have step := h.2 c
    have legal : freeP r.rep c = true := by rw [freeP_eq]; exact decide_eq_true fc
    simp only [fixedStep,legal,ite_true] at step
    cases ans : r.reply c with
    | none => simp [ans] at step
    | some e =>
      rw [ans] at step
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at step
      obtain ⟨⟨well,free⟩,last⟩ := step
      rw [play_pos]
      rw [freeP_eq] at free
      have fe := of_decide_eq_true free
      apply WWin.white (rep_ok' well).2.2 e fe
      rw [play_pos]
      rcases last with ⟨safe,four⟩ | hit
      · exact .terminal ((repFour_spec ..).mp four) (fun bad =>
          Bool.noConfusion (safe.symm.trans ((repFour_spec ..).mpr bad)))
      · obtain ⟨next,lk,same⟩ := (Option.any_eq_true _ _).mp hit
        rw [← samePosP_iff.mp same]
        apply ih _ _ next rfl (treeMember lk)
        rw [samePosP_iff.mp same, ← play_pos, ← measure]
        have d := holes_play fc false
        rw [play_pos] at d
        have e' := holes_play fe true
        omega

theorem rigidWin {p : Rep} (noRank : (allowedRanksP p).isEmpty = true)
    (base : WWin false p.pos) : ∀ r, Cone p.pos r → WWin false r := by
  rw [allowedRanksP_eq] at noRank
  intro r path
  exact cone_rigid noRank path ▸ base

#print axioms fixedSound
#print axioms rigidWin
end PairLeaf180.W5

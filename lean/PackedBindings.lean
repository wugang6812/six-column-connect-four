import PackedRigid
namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut.XTable

open Lean Elab Command in
run_cmd
  for s in [`stretchRep,`stretch_pos,`orientedP,`oriented_pos] do
    let key := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    modifyEnv fun env => addAlias env (`PairLeaf180.W5 ++ s) key

abbrev ConeWin (p : Rep) := ∀ q, Cone p.pos q → WWin false q
theorem bindFixed {p r : Rep} (w : WWin false r.pos) (h : samePosP r p = true) :
    WWin false p.pos := samePosP_iff.mp h ▸ w
theorem bindCone {p r : Rep} (w : ConeWin r) (h : samePosP r p = true) : ConeWin p := by
  intro q path
  exact w _ (samePosP_iff.mp h ▸ path)

theorem bindMirror {p r : Rep} (w : ConeWin r) (h : samePosP (orientedP r true) p = true) : ConeWin p := by
  have eq : Complete.mirrorPos r.pos = p.pos := (oriented_pos r true).trans (samePosP_iff.mp h)
  intro q path
  apply (Complete.mirror_wwin false q).mp
  apply w
  rw [← eq] at path
  have mirror := (Complete.mirror_cone _ _).mpr path
  simpa only [Complete.mirror_invol] using mirror

inductive Tail where
  | paired
  | ladder (h n : Nat)
  | proven (p : Rep) (win : ConeWin p)

def tailCheckRaw (p : Rep) : Tail → Bool
  | .paired => leafPass p || directOK p.pos .paired
  | .ladder h n => directOK p.pos (.ladder h n)
  | .proven r _ => samePosP r p || samePosP (orientedP r true) p
def tailCheck (p : Rep) (t : Tail) := withRep p fun v => tailCheckRaw v t
theorem tailSound {p t} (h : tailCheck p t = true) : ConeWin p := by
  rw [tailCheck, withRep_eq] at h
  cases t with
  | paired =>
    rcases Bool.or_eq_true_iff.mp h with a | b
    · exact leafWin a
    · exact directOK_sound (Complete.board6ToPos_stacks _ _) b
  | ladder hh n => exact directOK_sound (x := .ladder hh n) (Complete.board6ToPos_stacks _ _) h
  | proven r w =>
    rcases Bool.or_eq_true_iff.mp h with a | b
    · exact bindCone w a
    · exact bindMirror w b

def splitPass (p : Rep) (tails : List Tail) := (allowedRanksP p).all fun k =>
  tails.any (tailCheck (stretchRep p k))
theorem splitWin {p : Rep} {ts} (base : WWin false p.pos) (h : splitPass p ts = true) : ConeWin p := by
  apply cone_split_win base
  intro k hk
  unfold splitPass at h
  rw [allowedRanksP_eq] at h
  have atK := List.all_eq_true.mp h k hk
  obtain ⟨t,_,yes⟩ := List.any_eq_true.mp atK
  rw [stretch_pos (mem_allowedRanks.mp hk)]
  exact tailSound (t := t) yes

theorem swLeaf {s : IndexedFile} (h : s.file.table.check=true) (i : Nat) {row : LeafRow}
    (look : s.leaves.lookup i=some row) : ConeWin row.rep := fun q path =>
  (SWTable.sound h).1 _ q (.inl ⟨row,treeMember look,rfl⟩) path
theorem swNode {s : IndexedFile} (h : s.file.table.check=true) (i : Nat) {row : BlackRow}
    (look : s.nodes.lookup i=some row) : ConeWin row.rep := fun q path =>
  (SWTable.sound h).1 _ q (.inr ⟨row,treeMember look,rfl⟩) path

#print axioms splitWin
#print axioms swLeaf
#print axioms swNode
end PairLeaf180.W5

import PackedBindings

namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.XTable

theorem swLeafAt {s : IndexedFile} (ok : s.file.table.check = true) (i : Nat) (p : Rep)
    (found : (s.leaves.lookup i).any (fun r => samePosP r.rep p) = true) : ConeWin p := by
  obtain ⟨r,atI,eq⟩ := (Option.any_eq_true _ _).mp found
  exact bindCone (swLeaf ok i atI) eq

theorem swNodeAt {s : IndexedFile} (ok : s.file.table.check = true) (i : Nat) (p : Rep)
    (found : (s.nodes.lookup i).any (fun r => samePosP r.rep p) = true) : ConeWin p := by
  obtain ⟨r,atI,eq⟩ := (Option.any_eq_true _ _).mp found
  exact bindCone (swNode ok i atI) eq

theorem xNodeAt {s : XBook} (ok : s.table.checkStruct = true)
    (wins : ∀ r ∈ s.table.exts, extWin r) {i : Nat} {r : XBlackRow}
    (get : s.nodes.lookup i = some r) : ConeWin r.rep := fun q path =>
  (XTable.sound_assuming ok wins).1 _ q (.inr (.inr ⟨r,treeMember get,rfl⟩)) path

theorem xExtAt {s : XBook} (wins : ∀ r ∈ s.table.exts, extWin r)
    {i : Nat} {r : XExtRow} (get : s.exts.lookup i = some r) : ConeWin r.rep :=
  wins r (treeMember get)

theorem xWhiteAt {s : XBook} (ok : s.table.checkStruct = true)
    (wins : ∀ r ∈ s.table.exts, extWin r) {i : Nat} {r : XWhiteRow}
    (get : s.whites.lookup i = some r) : ∀ q, Cone r.rep.pos q → WWin true q :=
  fun q path => (XTable.sound_assuming ok wins).2 _ q ⟨r,treeMember get,rfl⟩ path

#print axioms xNodeAt
#print axioms xExtAt
#print axioms xWhiteAt
#print axioms swLeafAt
#print axioms swNodeAt
end PairLeaf180.W5

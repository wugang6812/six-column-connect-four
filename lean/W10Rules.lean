import PackedGrid
import PackedBindings
namespace PairLeaf180.W5.Rules
open SW AllEven MidCut MidCut.Check MidCut.XTable MidCut2

def freezeRow (s : Book) (S : Static2) (a b : Nat) := testTree s.tree fun n =>
  structureOK s n && W3.freezeEntry s.cert S a b n

theorem freezeChecked {s : Book} {S a b} (even : s.H % 2 = 0)
    (ok : RangeOK (freezeRow s S a b) 0 s.count) : W3.freezeCert s.cert S a b = true := by
  have h := List.all_eq_true.mp (allTree ok)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true even⟩,?_⟩
  · exact List.all_eq_true.mpr fun n mem => structureOK_eq s n ▸ (Bool.and_eq_true_iff.mp (h n mem)).1
  · exact List.all_eq_true.mpr fun n mem => (Bool.and_eq_true_iff.mp (h n mem)).2

theorem atRoot {s : Book} {i} (hi : i < s.count) : s.cert.entries[i]! = rootOf s i := by
  have h : i < s.cert.entries.size := (RowTree.size_rows s.tree) ▸ hi
  have lk : s.tree.lookup i = some s.cert.entries[i] := by
    rw [RowTree.lookup_rows]
    exact Array.getElem?_eq_some_iff.mpr ⟨h,rfl⟩
  rw [getElem!_pos s.cert.entries i h, rootOf, lk]
  rfl

theorem air {s : Book} {i j d} {p : Rep} (ck : certB2 s.cert j = true)
    (hi : i < s.count) (hj : 1 ≤ j) (nl : (rootOf s i).leaf = false)
    (flat : airCuts (rootOf s i) = true) (official : rootB (s.H+2*d) (noRootCuts (rootOf s i)) = true)
    (hp : samePosB (wordsPos (s.H+2*d) (rootOf s i).words) p.pos = true) : ConeWin p := by
  apply airOK_sound (f := ⟨s.cert,j,i⟩) (offset := d) (Complete.board6ToPos_stacks _ _)
  simp only [airOK,rootEntry,atRoot hi,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hj
      (show i < s.cert.entries.size from (RowTree.size_rows s.tree) ▸ hi)) nl) ck) flat) official) hp

def gridRest (p : Rep) (H : Nat) (n : Entry) (S : Static2) (a b : Nat) : Bool :=
  let q := wordsPos H n.words
  airCuts n && (allCols fun c => decide (S.sb c = none) && cutBelowB (S.sa c) (q.col c)) &&
  samePosB (shiftGrid S a b q) p.pos &&
    (gridRootB S p.pos || singleGridRootB p.pos S.sa || singleGridRootB p.pos (fun _ => none))

theorem grid {s : Book} {i ja jb a b} {S : Static2} {p : Rep} (ck : cert2B s.cert S ja jb = true)
    (hi : i < s.count) (nl : (rootOf s i).leaf = false) (rest : gridRest p s.H (rootOf s i) S a b = true) :
    ConeWin p := by
  apply gridOK_sound (f := ⟨s.cert,S,ja,jb,i⟩) (a := a) (b := b) (Complete.board6ToPos_stacks _ _)
  have hi' : i < s.cert.entries.size := (RowTree.size_rows s.tree) ▸ hi
  simp only [gridOK,atRoot hi,nl,ck,decide_eq_true hi',Bool.not_false,Bool.true_and]
  exact rest

#print axioms air
#print axioms grid
#print axioms freezeChecked
end PairLeaf180.W5.Rules

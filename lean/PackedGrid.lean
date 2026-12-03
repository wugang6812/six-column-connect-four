import PackedTwoParts
namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut2

theorem rangeAllOfOK {n : Nat} {f : Nat → Bool} (p : RangeOK f 0 (n+1)) :
    rangeAll n f = true :=
  List.all_eq_true.mpr fun i h => p i (Nat.zero_le i) (List.mem_range.mp h)

def leafCell (k : Cert) (S : Static2) (a b : Nat) (e : Entry) (i j : Nat) :=
  let q := img2 S i j (wordsPos k.H e.words) e.cuts zeroFill
  if i = a ∨ j = b then coneBP q else lowBP q

theorem twoLeafRow {s : Book} {S : Static2} {a b i : Nat} {n : Entry}
    (eq : s.tree.lookup i = some n) (lf : n.leaf=true)
    (cl : structureOK s n = true) (hd : twoHead s.cert S a b n = true)
    (chain : chain2BP S (wordsPos s.cert.H n.words) n.cuts false a b = true)
    (grid : rangeAll a (fun u => rangeAll b (leafCell s.cert S a b n u)) = true)
    (even : evenParkedB (wordsPos s.cert.H n.words) n.cuts = true) :
    row s (.two S a b) i = true := by
  apply twoRow eq cl hd
  apply Check.allCols_iff.mpr
  intro c
  have box : leafBoxBP S (wordsPos s.cert.H n.words) n.cuts a b = true := grid
  simp only [twoTail,lf,ite_true,Bool.and_eq_true]
  exact ⟨⟨chain,box⟩,even⟩
#print axioms twoLeafRow
end PairLeaf180.W5

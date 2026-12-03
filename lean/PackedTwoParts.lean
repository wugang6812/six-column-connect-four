import PackedRows
namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut2

def twoHead (k : Cert) (S : Static2) (a b : Nat) (n : Entry) :=
  let p := wordsPos k.H n.words
  wf2B S p n.cuts && chain2BP S p n.cuts true a b && noBlackBoxBP S p n.cuts a b

def twoTail (k : Cert) (S : Static2) (a b : Nat) (n : Entry) (c : Col) :=
  if n.leaf then
    let p := wordsPos k.H n.words
    chain2BP S p n.cuts false a b && leafBoxBP S p n.cuts a b && evenParkedB p n.cuts
  else if (n.words c).length < k.H then
    let w := push n.words c false
    let p := wordsPos k.H w
    let cs := afterMoveW k.H n.cuts w c
    wf2B S p cs && chain2BP S p cs true a b && noBlackBoxBP S p cs a b &&
    match n.reply c with
    | some (.move e) =>
      let v := push w e true
      let q := wordsPos k.H v
      let cuts := afterMoveW k.H cs v e
      !fastFour q true || (wf2B S q cuts && chain2BP S q cuts false a b && whiteBoxBP S q cuts a b)
    | _ => false
  else true

theorem allSix {f : Col → Bool} (a : f 0=true) (b : f 1=true) (c : f 2=true)
    (d : f 3=true) (e : f 4=true) (g : f 5=true) : Check.allCols f = true := by
  simp only [Check.allCols,a,b,c,d,e,g,Bool.and_self]

theorem twoRow {s : Book} {S : Static2} {a b i : Nat} {n : Entry}
    (eq : s.tree.lookup i = some n)
    (cl : structureOK s n = true) (hd : twoHead s.cert S a b n = true)
    (tail : Check.allCols (twoTail s.cert S a b n) = true) : row s (.two S a b) i = true := by
  simp only [row,eq,Option.any_some,cl,Bool.true_and,condition]
  unfold entry2BP
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hd,?_⟩
  cases lf : n.leaf with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    apply Check.allCols_iff.mpr
    intro c
    have pass := Check.allCols_iff.mp tail c
    cases ans : n.reply c with
    | none => simpa only [twoTail,lf,Bool.false_eq_true,ite_false,ans] using pass
    | some x =>
      cases x <;> simpa only [twoTail,lf,Bool.false_eq_true,ite_false,ans] using pass
  | true =>
    have one := Check.allCols_iff.mp tail 0
    simpa only [twoTail,lf,ite_true] using one

theorem oneRowRange {f : Nat → Bool} {i : Nat} (h : f i=true) : RangeOK f i (i+1) := by
  intro j lo hi
  obtain rfl : j=i := by omega
  exact h
#print axioms twoRow
end PairLeaf180.W5

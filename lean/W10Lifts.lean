import W10Turbo
import PackedTwoParts
namespace PairLeaf180.W5.Turbo
open SW AllEven MidCut MidCut.Check MidCut.XTable

/-- Data shared by all occurrences of one word and one cut in a policy. -/
structure LiftColumn where
  word : List Bool
  cut : Option (Nat × Bool × Bool)
  black : Nat → Nat
  zeroRep : Nat → PackedCol
  fl : Nat
  fu : Nat
  zl : Nat
  zu : Nat

def uniform (h : Nat) (t : LiftColumn) := wordsPos h (fun _ => t.word)
def cuts (t : LiftColumn) : CutState := fun _ => t.cut
def full (h j : Nat) (t : LiftColumn) := img j (uniform h t) (cuts t) (fullFill j)
def zero (h j : Nat) (t : LiftColumn) := img j (uniform h t) (cuts t) zeroFill
def ink (p : Pos) (c : Col) := maskRows (fun y => (p.col c).read (y+1) == .stone false) p.h
def copyAxis (a b : Axis) := decide (a.top = b.top) &&
  (List.range (a.top+1)).all (fun y => a.read y == b.read y)
def packCol (a : PackedCol) : Axis := ((⟨0,fun _ => a⟩ : Rep).pos.col 0)

def fullValid (h j : Nat) (t : LiftColumn) :=
  (List.range (j+1)).all (fun i => ink (full h i t) 0 == t.black i) &&
  decide (canonX j (uniform h t) (cuts t) 0 = t.fl) &&
  bandCheck (h+2*j) ((full h j t).col 0) t.fl t.fu

def zeroValid (h j : Nat) (t : LiftColumn) :=
  (List.range (j+1)).all (fun i =>
    decide ((repOfPos (zero h i t)).cols 0 = t.zeroRep i) &&
    copyAxis (packCol (t.zeroRep i)) ((zero h i t).col 0)) &&
  decide (zeroX j (uniform h t) (cuts t) 0 = t.zl) &&
  bandCheck (h+2*j) ((zero h j t).col 0) t.zl t.zu

abbrev Bundle := Col → LiftColumn
def ws (t : Bundle) := fun c => (t c).word
def cs (t : Bundle) := fun c => (t c).cut
def packedZero (h i : Nat) (t : Bundle) : Rep := ⟨h+2*i, fun c => (t c).zeroRep i⟩
def separated (l u : Col → Nat) := allCols fun i => allCols fun j =>
  decide (dist i j ≤ 3 → l i + need i j ≤ u j)
def safeFull (j : Nat) (t : Bundle) :=
  (List.range (j+1)).all (fun i => !maskFour (fun c => (t c).black i)) &&
  separated (fun c => (t c).fl) (fun c => (t c).fu)

theorem fullOK {h j : Nat} {t : Bundle} (v : ∀ c, fullValid h j (t c) = true)
    (pass : safeFull j t = true) :
    noBlackB 0 j (wordsPos h (ws t)) (cs t) = true ∧ chainB j (wordsPos h (ws t)) (cs t) = true := by
  simp only [fullValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  simp only [safeFull,separated,Bool.and_eq_true,List.all_eq_true,allCols_iff,decide_eq_true_eq] at pass
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    apply Bool.or_eq_true_iff.mpr
    right
    change (!fourB (img i (wordsPos h (ws t)) (cs t) (fullFill i)) false) = true
    rw [← fastFour_eq,fastFour,forceSix_eq]
    change (!maskFour (ink (img i (wordsPos h (ws t)) (cs t) (fullFill i)))) = true
    have eq : ink (img i (wordsPos h (ws t)) (cs t) (fullFill i)) = fun c => (t c).black i :=
      funext fun c => (v c).1.1 i hi
    rw [eq]
    exact pass.1 i hi
  · apply allowedCheck_spec.mpr
    let p := img j (wordsPos h (ws t)) (cs t) (fullFill j)
    let k := canonX j (wordsPos h (ws t)) (cs t)
    have e (c : Col) : k c = (t c).fl := (v c).1.2
    refine ⟨fun c => (t c).fu, fun c => ?_, fun i m lim => ?_⟩
    · change Band p.h (p.col c) (k c) (t c).fu
      rw [e]
      exact (bandCheck_spec.mp (v c).2).1
    · change k i + need i m ≤ _
      rw [e]
      exact pass.2 i m lim

theorem zeroChainOK {h j : Nat} {t : Bundle} (v : ∀ c, zeroValid h j (t c) = true)
    (pass : separated (fun c => (t c).zl) (fun c => (t c).zu) = true) :
    zeroChainB j (wordsPos h (ws t)) (cs t) = true := by
  simp only [zeroValid,Bool.and_eq_true,decide_eq_true_eq] at v
  simp only [separated,allCols_iff,decide_eq_true_eq] at pass
  apply allowedCheck_spec.mpr
  let k := zeroX j (wordsPos h (ws t)) (cs t)
  have e (c : Col) : k c = (t c).zl := (v c).1.2
  refine ⟨fun c => (t c).zu, fun c => ?_, fun i m lim => ?_⟩
  · change Band _ _ (k c) (t c).zu
    rw [e]
    exact (bandCheck_spec.mp (v c).2).1
  · change k i + need i m ≤ _
    rw [e]
    exact pass i m lim

theorem packedInfo {h j i : Nat} {t : Bundle} (v : ∀ c, zeroValid h j (t c) = true) (hi : i ≤ j) :
    let p := img i (wordsPos h (ws t)) (cs t) zeroFill
    repOfPos p = packedZero h i t ∧ samePosB (packedZero h i t).pos p = true := by
  have atCol (c : Col) := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (v c)).1).1 i
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at atCol
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,allCols_iff.mpr fun c => (atCol c).2⟩⟩
  exact (Rep.mk.injEq ..).mpr ⟨rfl,funext fun c => (atCol c).1⟩

def coneTest (r : Rep) := (ForcedWindowCone.findMatching? r).isSome
theorem coneTest_sound {p : Pos} {r : Rep} (info : repOfPos p = r ∧ samePosB r.pos p = true)
    (ok : coneTest r = true) : coneB p = true := by
  apply Bool.or_eq_true_iff.mpr
  left
  rw [← fastFwc_eq,fastFwc,withRep_eq,info.1,info.2]
  exact ok

theorem lowTest_sound {p : Pos} {r : Rep} (sp : ∀ c, Stack (p.col c))
    (info : repOfPos p = r ∧ samePosB r.pos p = true) (ok : (pointPass r || coneTest r) = true) :
    lowB p = true := by
  rcases Bool.or_eq_true_iff.mp ok with pt | cone
  · rw [← samePosB_spec (Complete.board6ToPos_stacks _ _) sp info.2]
    exact pointPass_low pt
  · rcases Bool.or_eq_true_iff.mp (coneTest_sound info cone) with fw | leaf
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl fw)))
    · exact Bool.or_eq_true_iff.mpr (.inr leaf)

theorem leafOK {s : Book} {j} {n : Entry} {t : Bundle} (w : n.words = ws t) (cutsEq : n.cuts = cs t)
    (good : goodB s.H n = true) (fullv : ∀ c, fullValid s.H j (t c) = true)
    (zerov : ∀ c, zeroValid s.H j (t c) = true) (fullPass : safeFull j t = true)
    (low : (List.range j).all (fun i => pointPass (packedZero s.H i t) || coneTest (packedZero s.H i t)) = true)
    (high : coneTest (packedZero s.H j t) = true)
    (zc : separated (fun c => (t c).zl) (fun c => (t c).zu) = true)
    (ep : evenParkB (wordsPos s.H n.words) n.cuts = true) : leafKB s.cert j n = true := by
  have g := goodB_spec good
  rw [w,cutsEq] at g ep
  simp only [leafKB,Book.cert,w,cutsEq,Bool.and_eq_true,List.all_eq_true] at low ⊢
  exact ⟨⟨⟨⟨fullOK fullv fullPass,fun i hi => lowTest_sound (img_stack g)
    (packedInfo zerov (Nat.le_of_lt (List.mem_range.mp hi))) (low i hi)⟩,
    coneTest_sound (packedInfo zerov (Nat.le_refl j)) high⟩,zeroChainOK zerov zc⟩,ep⟩

#print axioms fullOK
#print axioms leafOK

abbrev State (h j : Nat) (w : Col → List Bool) (k : CutState) :=
  noBlackB 0 j (wordsPos h w) k = true ∧ chainB j (wordsPos h w) k = true

theorem stateOf {h j t w k} (x : w = ws t) (y : k = cs t)
    (v : ∀ c, fullValid h j (t c) = true) (pass : safeFull j t = true) : State h j w k := by
  subst w k
  exact fullOK v pass

def finishTest (h : Nat) (n : Entry) (c : Col) :=
  if (n.words c).length < h then
    match n.reply c with
    | some (.move e) =>
      let w := push n.words c false
      let v := push w e true
      !fastFour (wordsPos h v) true || windowB (wordsPos h v) (afterMoveW h (afterMoveW h n.cuts w c) v e)
    | _ => true
  else true

theorem nodeOK {s : Book} {j} {n : Entry} (head : State s.H j n.words n.cuts)
    (tails : ∀ c, (n.words c).length < s.H →
       State s.H j (push n.words c false) (afterMoveW s.H n.cuts (push n.words c false) c))
    (win : allCols (finishTest s.H n) = true) : entryKB s.cert 0 j n = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr head,allCols_iff.mpr ?_⟩
  intro c
  have atC := allCols_iff.mp win c
  change finishTest s.H n c = true at atC
  split
  next h =>
    obtain ⟨safe,ch⟩ := tails c h
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨safe,ch⟩,?_⟩
    change (n.words c).length < s.H at h
    simp only [finishTest,if_pos h,fastFour_eq] at atC
    exact atC
  next => rfl

theorem byLeaf {s : Book} {j i n} (lk : s.tree.lookup i = some n) (lf : n.leaf = true)
    (st : structureOK s n = true) (leaf : leafKB s.cert j n = true)
    (nf : allCols (fun c => !decide (n.reply c = some .freeze)) = true) :
    RangeOK (row s (.one j)) i (i+1) := by
  apply oneRowRange
  simpa only [row,lk,Option.any_some,condition,lf,ite_true,leafKBP_eq,Bool.and_eq_true] using
    And.intro st (And.intro leaf nf)

theorem byNode {s : Book} {j i n} (lk : s.tree.lookup i = some n) (lf : n.leaf = false)
    (st : structureOK s n = true) (node : entryKB s.cert 0 j n = true)
    (nf : allCols (fun c => !decide (n.reply c = some .freeze)) = true) :
    RangeOK (row s (.one j)) i (i+1) := by
  apply oneRowRange
  simpa only [row,lk,Option.any_some,condition,lf,Bool.false_eq_true,ite_false,entryKBP_eq,Bool.and_eq_true] using
    And.intro st (And.intro node nf)

theorem onSix {P : Col → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) : ∀ k, P k :=
  fun k => match k with
    | ⟨0,_⟩ => a | ⟨1,_⟩ => b | ⟨2,_⟩ => c | ⟨3,_⟩ => d | ⟨4,_⟩ => e | ⟨5,_⟩ => f
#print axioms nodeOK
#print axioms byLeaf
#print axioms byNode
end PairLeaf180.W5.Turbo

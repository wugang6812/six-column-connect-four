import W10Lifts
import PackedGrid

namespace PairLeaf180.W5.GridLifts
open SW AllEven MidCut MidCut.Check MidCut2

structure Column where
  word : List Bool
  cut : Cut
  sa : Cut
  sb : Cut
  packed : Nat → Nat → PackedCol

abbrev Bundle := Col → Column
def ws (t : Bundle) := fun c => (t c).word
def cs (t : Bundle) := fun c => (t c).cut
def fixed (t : Bundle) : Static2 := ⟨fun c => (t c).sa, fun c => (t c).sb⟩
def image (h i j : Nat) (u : Column) :=
  img2 ⟨fun _ => u.sa,fun _ => u.sb⟩ i j (wordsPos h (fun _ => u.word)) (fun _ => u.cut) zeroFill
def literal (h i j : Nat) (t : Bundle) : Rep := ⟨h+2*(i+j), fun c => (t c).packed i j⟩

def valid (h a b : Nat) (u : Column) := rangeAll a fun i => rangeAll b fun j =>
  decide ((repOfPos (image h i j u)).cols 0 = u.packed i j) &&
  Turbo.copyAxis (Turbo.packCol (u.packed i j)) ((image h i j u).col 0)

theorem staticEq {S : Static2} {t : Bundle} (a : S.sa = fun c => (t c).sa) (b : S.sb = fun c => (t c).sb) :
    S = fixed t := by cases S; cases a; cases b; rfl

theorem info {h a b i j : Nat} {t : Bundle} (v : ∀ c, valid h a b (t c) = true) (hi : i ≤ a) (hj : j ≤ b) :
    let p := img2 (fixed t) i j (wordsPos h (ws t)) (cs t) zeroFill
    repOfPos p = literal h i j t ∧ samePosB (literal h i j t).pos p = true := by
  have col (c : Col) := rangeAll_spec (rangeAll_spec (v c) i hi) j hj
  simp only [Bool.and_eq_true,decide_eq_true_eq] at col
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,allCols_iff.mpr fun c => (col c).2⟩⟩
  exact (Rep.mk.injEq ..).mpr ⟨rfl,funext fun c => (col c).1⟩

def test (h a b i j : Nat) (t : Bundle) :=
  let r := literal h i j t
  if i = a ∨ j = b then Turbo.coneTest r else pointPass r || Turbo.coneTest r

theorem cell {k : Cert} {s : Static2} {a b i j} {e : Entry} {t : Bundle}
    (w : e.words = ws t) (cuts : e.cuts = cs t) (stat : s = fixed t)
    (good : goodB k.H e = true) (wf : wf2B s (wordsPos k.H e.words) e.cuts = true)
    (v : ∀ c, valid k.H a b (t c) = true) (hi : i ≤ a) (hj : j ≤ b)
    (ok : test k.H a b i j t = true) : leafCell k s a b e i j = true := by
  have g := goodB_spec good
  have st := (wf2B_spec wf).stat
  rw [w,cuts] at g
  rw [w,stat] at st
  unfold leafCell
  rw [w,cuts,stat]
  by_cases edge : i = a ∨ j = b
  · rw [if_pos edge,coneBP_eq]
    exact Turbo.coneTest_sound (info v hi hj) (by simpa [test,edge] using ok)
  · rw [if_neg edge,lowBP_eq]
    exact Turbo.lowTest_sound (img2_stack g st) (info v hi hj) (by simpa [test,edge] using ok)

#print axioms info
#print axioms cell
end PairLeaf180.W5.GridLifts

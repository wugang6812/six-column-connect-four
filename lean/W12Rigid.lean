import W10Rigid

namespace PairLeaf180.W5.W12Rigid
open SW AllEven MidCut.Check
open Lean Elab Command in
run_cmd
  for s in [`Masks,`Masks.mk,`ones,`masksAtP,`matchingCheckP,`matchingCheckWith,`withSix,`withMasks_eq] do
    let n := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    unless (← getEnv).contains n do throwError "Missing frozen declaration {n}"
    modifyEnv fun env => addAlias env (`PairLeaf180.W5.W12Rigid ++ s) n

def maskTuple (black white lower upper cross : Nat) : Masks := Masks.mk black white lower upper cross

/-- One literal mask tuple per distinct word. Each tuple carries its kernel equality. -/
structure Atom (h : Nat) where
  word : PackedCol
  masks : Masks
  correct : masksAtP h word.len (word.black &&& ones word.len) = masks

structure Row (h : Nat) where
  cols : Col → Atom h
  leaf : Bool
  replies : Nat
  links : Nat

def reply (bits : Nat) (c : Col) : Option Col :=
  let x := (bits >>> (3*c.val)) &&& 7
  if h : x < 6 then some ⟨x,h⟩ else none

def Row.fixed {h} (r : Row h) : FixedRow :=
  ⟨⟨h,fun c => (r.cols c).word⟩,r.leaf,reply r.replies,
    fun c => (r.links >>> (17*c.val)) &&& 131071⟩

def mapTree {n : Nat} (f : α → β) : RowTree α n → RowTree β n
  | .empty => .empty
  | .single a => .single (f a)
  | .fork l r => .fork (mapTree f l) (mapTree f r)

theorem map_lookup {n} (f : α → β) (t : RowTree α n) (i) :
    (mapTree f t).lookup i = (t.lookup i).map f := by
  induction t generalizing i with
  | empty => rfl
  | single a => simp only [mapTree,RowTree.lookup]; split <;> rfl
  | fork l r il ir => simp only [mapTree,RowTree.lookup]; split <;> simp_all

def cachedPoint {h} (r : Row h) :=
  let ht := fun c => (r.cols c).word.len
  (pairingPool' 3 ((List.finRange 6).filter fun c => ht c % 2 == 1)).any
    (fun m => matchingCheckWith h ht m fun c => (r.cols c).masks)

theorem point_eq {h} (r : Row h) : pointPass r.fixed.rep = cachedPoint r := by
  unfold pointPass cachedPoint
  apply congrArg (List.any _)
  funext m
  simp only [Row.fixed, pointCheckP, matchingCheckP, withNat_eq, withSix, withMasks_eq]
  rw [six_eta (fun c => (r.cols c).word.len)]
  simp only [Atom.correct]
  rw [six_eta (fun c => (r.cols c).masks)]

def test {h n} (t : RowTree (Row h) n) (r : Row h) :=
  if r.leaf then cachedPoint r else fixedTest (mapTree Row.fixed t) r.fixed

theorem original {h n lo hi} {t : RowTree (Row h) n}
    (v : RangeOK (testTree t (test t)) lo hi) :
    RangeOK (testTree (mapTree Row.fixed t) (fixedTest (mapTree Row.fixed t))) lo hi := by
  intro i a b
  obtain ⟨r,lk,ok⟩ := (Option.any_eq_true _ _).mp (v i a b)
  apply (Option.any_eq_true _ _).mpr
  refine ⟨r.fixed, ?_, ?_⟩
  · rw [map_lookup,lk]; rfl
  · by_cases lf : r.leaf = true
    · simpa only [test,lf,ite_true, fixedTest, Row.fixed, ← point_eq] using ok
    · simpa [test,lf] using ok

#print axioms original
end PairLeaf180.W5.W12Rigid

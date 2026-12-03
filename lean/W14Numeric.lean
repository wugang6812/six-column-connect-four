import W14Caps

namespace PairLeaf180.W14.Caps
open SW AllEven W5
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

open Lean Elab Command in
run_cmd
  for s in [`color_append,`color_last,`unword,`digit] do
    let n := mkPrivateNameCore `CeilingAndTallCol (`PairLeaf180.AllEven ++ s)
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    modifyEnv fun env => addAlias env (`PairLeaf180.W14.Caps ++ s) n

structure Stats where
  ht : Nat
  black : Nat
  white : Nat
  key : Nat
  deriving DecidableEq

def stats (w : List Bool) : Stats := ⟨w.length,wordMask false w,wordMask true w,wordBits w⟩
def snap (s : Columns) (c : Col) := stats (s c)
def add (v : Stats) (x : Bool) : Stats :=
  let bit := 2^v.ht
  ⟨v.ht+1,if x then v.black else v.black ||| bit,if x then v.white ||| bit else v.white,
    v.key + (if x then 2 else 1)*bit⟩
def push (t : Col → Stats) (c : Col) (x : Bool) (z : Col) :=
  if z=c then add (t c) x else t z

private theorem wordBits_append (w : List Bool) (x : Bool) :
    wordBits (w++[x]) = wordBits w + (if x then 2 else 1)*2^w.length := by
  induction w with
  | nil => cases x <;> rfl
  | cons a w ih => cases x <;> simp_all [wordBits,Nat.pow_succ] <;> omega

private theorem mask_append (w : List Bool) (v x : Bool) :
    wordMask v (w++[x]) = if x=v then wordMask v w ||| 2^w.length else wordMask v w := by
  apply Nat.eq_of_testBit_eq
  intro y
  apply Bool.eq_iff_iff.mpr
  by_cases low : y < w.length
  · have ne : w.length ≠ y := by omega
    by_cases eq : x=v <;> simp [eq,wordMask_test,InWord,low,color_append low,
      show y < w.length+1 by omega,Nat.testBit_or,ne]
  · by_cases last : y=w.length
    · subst y
      by_cases eq : x=v <;> simp [eq,wordMask_test,InWord,color_last,Nat.testBit_or]
    · by_cases eq : x=v <;> simp [eq,wordMask_test,InWord,low,
        show ¬y<w.length+1 by omega,Nat.testBit_or,Ne.symm last]

theorem snap_push (s c x) : snap (putWord s c x) = push (snap s) c x := by
  funext e
  by_cases eq : e=c
  · subst e
    cases x <;> simp [snap,putWord,push,stats,add,mask_append,wordBits_append]
  · simp [snap,putWord,push,eq]

def keyOf (t : Col → Stats) := packDigits 2048 6 fun c => (t c).key
theorem keyOf_snap (s) : keyOf (snap s) = ceilingKey 10 s := rfl

def blackMask (n : Bool) (t base : Col → Stats) (c : Col) :=
  (t c).black ||| (if (base c).ht = lim n c then ghost n c else 0)
theorem blackMask_snap (n s base) : blackMask n (snap s) (snap base) = dark n s base := rfl

/-- Each finite digit denotes its bottom-first colour word. The one-time
    enumeration proves the arithmetic decoder, including the zero digit. -/
def digitStats (d : Nat) : Stats :=
  if d = 0 then ⟨0,0,0,1⟩ else
    let h := d.log2
    let top := 2^h
    let w := d-top
    ⟨h,top-1-w,w,d⟩
def digitOK (i : Nat) := decide (digitStats i = stats (unword 10 i))

theorem digitSpec {v : Nat} (h : v < 2048) (all : RangeOK digitOK 0 2048) :
    digitStats v = stats (unword 10 v) := of_decide_eq_true (all v (Nat.zero_le _) h)

private theorem digit_lt (key j : Nat) : digit 2048 key j < 2048 := by
  induction j generalizing key with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ j ih => exact ih _

def lanes (key : Nat) (c : Col) := digitStats (digit 2048 key c.val)
theorem lanes_eq (all : RangeOK digitOK 0 2048) (key : Nat) :
    lanes key = snap (decodeCeilingKey 10 key) := by
  funext c
  simp only [lanes,snap,decodeCeilingKey,Vector.getElem_ofFn]
  exact digitSpec (digit_lt key c.val) all

def withStats {α : Type} (t : Col → Stats) (k : (Col → Stats) → α) :=
  forceSix (fun c => (t c).ht) fun ht => forceSix (fun c => (t c).black) fun b =>
  forceSix (fun c => (t c).white) fun w => forceSix (fun c => (t c).key) fun key =>
  k (fun c => ⟨ht c,b c,w c,key c⟩)
theorem withStats_eq {α} (t : Col → Stats) (k : (Col → Stats) → α) :
    withStats t k = k t := by simp only [withStats,forceSix_eq]

#print axioms snap_push
#print axioms lanes_eq
#print axioms withStats_eq
end PairLeaf180.W14.Caps

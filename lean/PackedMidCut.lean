import MidCutXTable

namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut.XTable

-- Reuse the declarations at their pinned kernel names, as ForcedWindowCone does.
open Lean Elab Command in
run_cmd
  for s in [`fourCheck,`fourCheck_spec,`Rep,`allowedRanksP,`allowedRanksP_eq,
    `playRep,`play_pos,`freeP,`freeP_eq,`samePosP,`samePosP_iff,`pointCheckP,
    `pointCheckP_eq,`matching_ok,`variantsFromP,`variantsFromP_eq,`successorsP,
    `successorsP_eq,`anyFreeP,`anyFreeP_eq,`linkCheckP,`linkCheckP_eq,
    `RowTree.rows,`RowTree.lookup_rows,`RowTree.size_rows,`withNat,`withNat_eq,`six_eta,
    `maskRows,`maskFour,`markFrom,`bandCheck,`bandCheck_spec,`band_upper] do
    let n := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    if (← getEnv).contains n then modifyEnv fun env => addAlias env (`PairLeaf180.W5 ++ s) n

theorem fourEq (p : Pos) (x : Bool) : fourCheck p x = fourB p x :=
  Bool.eq_iff_iff.mpr ((fourCheck_spec p x).trans (fourB_spec p x).symm)

theorem repFourEq (p : Rep) (x : Bool) : repFour p x = fourB p.pos x :=
  Bool.eq_iff_iff.mpr ((repFour_spec p x).trans (fourB_spec p.pos x).symm)

def forceSix {α : Type} (f : Col → Nat) (k : (Col → Nat) → α) : α :=
  withNat (f 0) fun a => withNat (f 1) fun b => withNat (f 2) fun c =>
  withNat (f 3) fun d => withNat (f 4) fun e => withNat (f 5) fun g =>
  k (six a b c d e g)

theorem forceSix_eq {α : Type} (f : Col → Nat) (k : (Col → Nat) → α) :
    forceSix f k = k f := by simp only [forceSix, withNat_eq, six_eta]

def fastFour (p : Pos) (x : Bool) := forceSix
  (fun c => maskRows (fun y => (p.col c).read (y+1) == .stone x) p.h) maskFour
theorem fastFour_eq (p : Pos) (x : Bool) : fastFour p x = fourB p x := by
  rw [fastFour, forceSix_eq]
  exact fourEq p x

def atRank (p : Pos) (k : Rank) :=
  forceSix k fun l => forceSix (fun c => markFrom p.h (p.col c).read (p.h+1) (l c+1)) fun u =>
  Check.allCols (fun c => bandCheck p.h (p.col c) (l c) (u c)) &&
  Check.allCols (fun i => Check.allCols fun j => decide (dist i j ≤ 3 → l i + need i j ≤ u j))

theorem atRank_eq (p : Pos) (k : Rank) : atRank p k = allowedCheck p k := by
  apply Bool.eq_iff_iff.mpr
  simp only [atRank, forceSix_eq, Bool.and_eq_true, Check.allCols_iff, decide_eq_true_eq, allowedCheck_spec]
  constructor
  · rintro ⟨band, sep⟩
    exact ⟨_, fun c => (bandCheck_spec.mp (band c)).1, sep⟩
  · rintro ⟨u, good⟩
    have eq (c : Col) := band_upper (good.band c)
    exact ⟨fun c => by rw [eq c]; exact bandCheck_spec.mpr ⟨good.band c, width good c⟩,
      fun i j h => by rw [eq j]; exact good.sep i j h⟩

def withRep {α : Type} (p : Rep) (act : Rep → α) :=
  forceSix (fun c => (p.cols c).len) fun ht =>
  forceSix (fun c => (p.cols c).black) fun ink => act ⟨p.h, fun c => ⟨ht c,ink c⟩⟩
theorem withRep_eq {α : Type} (p : Rep) (act : Rep → α) : withRep p act = act p := by
  simp only [withRep,forceSix_eq]

def fastFwc (p : Pos) : Bool := withRep (repOfPos p) fun r =>
  samePosB r.pos p && (ForcedWindowCone.findMatching? r).isSome

theorem fastFwc_eq (p : Pos) : fastFwc p = fwcB p := by
  simp only [fastFwc, withRep_eq, fwcB]
  congr 1
  cases h : ForcedWindowCone.findMatching? (repOfPos p) with
  | none => rfl
  | some m =>
    have hh := List.find?_some h
    exact hh.symm

def maskWord : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * maskWord bs + (!b).toNat

def wordRep (H : Nat) (w : Col → List Bool) : Rep :=
  ⟨H, fun c => ⟨(w c).length, maskWord (w c)⟩⟩

def RangeOK (test : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i = true

theorem rangeDec {test : Nat → Bool} {lo n : Nat}
    (pass : (List.range n).all (fun j => test (lo+j)) = true) : RangeOK test lo (lo+n) := by
  intro i hl hr
  have mem : i-lo ∈ List.range n := List.mem_range.mpr (by omega)
  simpa [show lo+(i-lo)=i by omega] using List.all_eq_true.mp pass (i-lo) mem

theorem rangeJoin {f : Nat → Bool} {a b c : Nat}
    (l : RangeOK f a b) (r : RangeOK f b c) : RangeOK f a c := by
  intro i h1 h2
  by_cases h : i < b
  · exact l _ h1 h
  · exact r _ (by omega) h2

structure Book where
  H : Nat
  count : Nat
  tree : AllEven.RowTree Entry count

def Book.cert (s : Book) : Cert := ⟨s.H, RowTree.rows s.tree⟩

abbrev Fetch := Nat → Option Entry
def lookup (f : Fetch) (i : Nat) (w : Col → List Bool) (cs : CutState) : Bool :=
  match f i with
  | some m => colsEq m.words w && colsEq m.cuts cs
  | none => false

theorem lookup_eq (s : Book) (i w cs) :
    lookup s.tree.lookup i w cs = lookupOK s.cert i w cs := by
  simp only [lookup, lookupOK, Book.cert, RowTree.lookup_rows]
  cases h : (RowTree.rows s.tree)[i]? <;> rfl

inductive Mode where
  | fixed
  | one (J : Nat)
  | freeze (J : Nat)
  | two (S : MidCut2.Static2) (a b : Nat)

def Mode.accept (m : Mode) (k : Cert) : Bool := match m with
  | .fixed => certB0 k
  | .one j => certB2 k j
  | .freeze j => certB3 k j
  | .two s a b => MidCut2.cert2B k s a b

end PairLeaf180.W5

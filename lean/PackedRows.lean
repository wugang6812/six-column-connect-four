import PackedMidCut

namespace PairLeaf180.W5
open SW AllEven MidCut MidCut.Check MidCut.XTable MidCut2

def lowBP (p : Pos) : Bool := fastFwc p || pointB p || leafB p

theorem lowBP_eq  (p : Pos) : lowBP p = lowB p := by
  simp only [lowBP, lowB, fastFwc_eq]

def coneBP (p : Pos) : Bool := fastFwc p || leafB p

theorem coneBP_eq  (p : Pos) : coneBP p = coneB p := by
  simp only [coneBP, coneB, fastFwc_eq]

def noBlackBP (lo J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  levelsB lo J fun j => !fastFour (img j Q cs (fullFill j)) false

theorem noBlackBP_eq  (lo J : Nat) (Q : Pos) (cs : CutState) : noBlackBP lo J Q cs = noBlackB lo J Q cs := by
  simp only [noBlackBP, noBlackB, fastFour_eq]

def chainBP (J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  atRank (img J Q cs (fullFill J)) (canonX J Q cs)

theorem chainBP_eq  (J : Nat) (Q : Pos) (cs : CutState) : chainBP J Q cs = chainB J Q cs := by
  simp only [chainBP, chainB, atRank_eq]

def zeroChainBP (J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  atRank (img J Q cs zeroFill) (zeroX J Q cs)

theorem zeroChainBP_eq  (J : Nat) (Q : Pos) (cs : CutState) : zeroChainBP J Q cs = zeroChainB J Q cs := by
  simp only [zeroChainBP, zeroChainB, atRank_eq]

def entryKBP (k : Cert) (lo J : Nat) (n : Entry) : Bool :=
  noBlackBP lo J (wordsPos k.H n.words) n.cuts && chainBP J (wordsPos k.H n.words) n.cuts &&
  allCols fun c =>
    if (n.words c).length < k.H then
      noBlackBP lo J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      chainBP J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      (match n.reply c with
       | some (.move e) =>
           !fastFour (wordsPos k.H (push (push n.words c false) e true)) true ||
           windowB (wordsPos k.H (push (push n.words c false) e true))
             (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
       | _ => true)
    else true

theorem entryKBP_eq  (k : Cert) (lo J : Nat) (n : Entry) : entryKBP k lo J n = entryKB k lo J n := by
  simp only [entryKBP, entryKB, fastFour_eq, noBlackBP_eq, chainBP_eq]
  congr 1

def leafKBP (k : Cert) (J : Nat) (n : Entry) : Bool :=
  let Q := wordsPos k.H n.words
  noBlackBP 0 J Q n.cuts && chainBP J Q n.cuts &&
  (List.range J).all (fun j => lowBP (img j Q n.cuts zeroFill)) && coneBP (img J Q n.cuts zeroFill) &&
  zeroChainBP J Q n.cuts && evenParkB Q n.cuts

theorem leafKBP_eq  (k : Cert) (J : Nat) (n : Entry) : leafKBP k J n = leafKB k J n := by
  simp only [leafKBP, leafKB, lowBP_eq, coneBP_eq, noBlackBP_eq, chainBP_eq, zeroChainBP_eq]

def entry0BP (k : Cert) (n : Entry) : Bool :=
  noBlackBP 0 0 (wordsPos k.H n.words) n.cuts &&
  (if n.leaf then lowBP (img 0 (wordsPos k.H n.words) n.cuts zeroFill) else
    allCols fun c => if (n.words c).length < k.H then
      noBlackBP 0 0 (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c)
    else true) &&
  allCols fun c => !decide (n.reply c = some .freeze)

theorem entry0BP_eq  (k : Cert) (n : Entry) : entry0BP k n = entry0B k n := by
  simp only [entry0BP, entry0B, lowBP_eq, noBlackBP_eq]

def noBlackBoxBP (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j => !fastFour (img2 S i j Q cs (full2 S i j)) false

theorem noBlackBoxBP_eq  (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : noBlackBoxBP S Q cs Ja Jb = noBlackBoxB S Q cs Ja Jb := by
  simp only [noBlackBoxBP, noBlackBoxB, fastFour_eq]

def whiteBoxBP (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j => fastFour (img2 S i j Q cs zeroFill) true

theorem whiteBoxBP_eq  (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : whiteBoxBP S Q cs Ja Jb = whiteBoxB S Q cs Ja Jb := by
  simp only [whiteBoxBP, whiteBoxB, fastFour_eq]

def leafBoxBP (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : Bool :=
  rangeAll Ja fun i => rangeAll Jb fun j =>
    if i = Ja ∨ j = Jb then coneBP (img2 S i j Q cs zeroFill) else lowBP (img2 S i j Q cs zeroFill)

theorem leafBoxBP_eq  (S : Static2) (Q : Pos) (cs : CutState) (Ja Jb : Nat) : leafBoxBP S Q cs Ja Jb = leafBoxB S Q cs Ja Jb := by
  simp only [leafBoxBP, leafBoxB, lowBP_eq, coneBP_eq]

def chain2BP (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja Jb : Nat) : Bool :=
  decide (1 ≤ Ja) && decide (1 ≤ Jb) &&
  rangeAll Jb (fun j => atRank (F2 S Q cs full Ja j) (xaOf S Q cs full Ja)) &&
  rangeAll Ja (fun i => atRank (F2 S Q cs full i Jb) (xbOf S Q cs full Jb i)) &&
  allCols (fun c => shiftB ((F2 S Q cs full Ja 0).col c) (canonA S Q cs c)) &&
  rangeAll Ja (fun i => allCols fun c => shiftB ((F2 S Q cs full i Jb).col c) (canonB S i Q cs c)) &&
  allCols (fun c => decide (xaOf S Q cs full Ja c ≤ xbOf S Q cs full Jb Ja c))

theorem chain2BP_eq  (S : Static2) (Q : Pos) (cs : CutState) (full : Bool) (Ja Jb : Nat) : chain2BP S Q cs full Ja Jb = chain2B S Q cs full Ja Jb := by
  simp only [chain2BP, chain2B, atRank_eq]

def entry2BP (k : Cert) (S : Static2) (Ja Jb : Nat) (n : Entry) : Bool :=
  wf2B S (wordsPos k.H n.words) n.cuts && chain2BP S (wordsPos k.H n.words) n.cuts true Ja Jb &&
  noBlackBoxBP S (wordsPos k.H n.words) n.cuts Ja Jb &&
  (if n.leaf then
    chain2BP S (wordsPos k.H n.words) n.cuts false Ja Jb && leafBoxBP S (wordsPos k.H n.words) n.cuts Ja Jb &&
      evenParkedB (wordsPos k.H n.words) n.cuts
  else allCols fun c =>
    if (n.words c).length < k.H then
      wf2B S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      chain2BP S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) true Ja Jb &&
      noBlackBoxBP S (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) Ja Jb &&
      (match n.reply c with
       | some (.move e) =>
           !fastFour (wordsPos k.H (push (push n.words c false) e true)) true ||
           (wf2B S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e) &&
            chain2BP S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
              false Ja Jb &&
            whiteBoxBP S (wordsPos k.H (push (push n.words c false) e true))
              (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
              Ja Jb)
       | _ => false)
    else true)

theorem entry2BP_eq  (k : Cert) (S : Static2) (Ja Jb : Nat) (n : Entry) : entry2BP k S Ja Jb n = entry2B k S Ja Jb n := by
  simp only [entry2BP, entry2B, fastFour_eq, noBlackBoxBP_eq, whiteBoxBP_eq, leafBoxBP_eq, chain2BP_eq]
  congr 1

def edge (s : Book) (n : Entry) (c : Col) : Bool :=
  if (n.words c).length < s.H then
    match n.reply c with
    | none => false
    | some (.move e) =>
        decide ((push n.words c false e).length < s.H) &&
        !(parkedW (push n.words c false) (afterMoveW s.H n.cuts (push n.words c false) c) e) &&
        (fastFour (wordsPos s.H (push (push n.words c false) e true)) true ||
          lookup s.tree.lookup (n.next c) (push (push n.words c false) e true)
            (afterMoveW s.H (afterMoveW s.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e))
    | some .freeze =>
        decide (n.cuts c = none) && decide ((n.words c).length + 1 ≠ s.H) &&
          lookup s.tree.lookup (n.next c) n.words (upd n.cuts c (some ((n.words c).length, false, true)))
  else true
theorem edge_eq (s : Book) (n : Entry) (c : Col) : edge s n c = edgeOK s.cert n c := by
  simp only [edge, edgeOK, fastFour_eq, lookup_eq, Book.cert]
  cases h : n.reply c with
  | none => rfl
  | some x => cases x <;> rfl

def structureOK (s : Book) (n : Entry) := goodB s.H n && roomB s.H n &&
  (n.leaf || Check.allCols fun c => edge s n c)
theorem structureOK_eq (s : Book) (n : Entry) : structureOK s n = entryOK s.cert n := by
  simp only [structureOK, entryOK, edge_eq, Book.cert]

def condition (m : Mode) (k : Cert) (n : Entry) : Bool := match m with
  | .fixed => entry0BP k n
  | .one j => (if n.leaf then leafKBP k j n else entryKBP k 0 j n) &&
    Check.allCols fun c => !decide (n.reply c = some .freeze)
  | .freeze j => if n.leaf then leafKBP k j n else entryKBP k 0 j n
  | .two s a b => entry2BP k s a b n

def row (s : Book) (m : Mode) (i : Nat) : Bool :=
  (s.tree.lookup i).any fun n => structureOK s n && condition m s.cert n

theorem accepted (s : Book) (m : Mode) (even : s.H % 2 = 0)
    (ok : RangeOK (row s m) 0 s.count) : m.accept s.cert = true := by
  have every (n : Entry) (mem : n ∈ s.cert.entries.toList) :
      entryOK s.cert n = true ∧ condition m s.cert n = true := by
    obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    have size : s.cert.entries.size = s.count := RowTree.size_rows s.tree
    have pass := ok i (Nat.zero_le _) (size ▸ hi)
    have lk : s.tree.lookup i = some n := by
      rw [RowTree.lookup_rows]
      exact Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
    simpa only [row,lk,Option.any_some,structureOK_eq,Bool.and_eq_true] using pass
  have cl : closedB s.cert = true := List.all_eq_true.mpr fun n hn => (every n hn).1
  have h : s.cert.H % 2 = 0 := even
  cases m <;> simp only [Mode.accept,certB0,certB2,certB3,cert2B,cl,h,decide_true,
    Bool.true_and,List.all_eq_true] <;> intro n hn <;>
    simpa only [condition,entry0BP_eq,leafKBP_eq,entryKBP_eq,entry2BP_eq] using (every n hn).2

def rootOf (s : Book) (idx : Nat) : Entry := (s.tree.lookup idx).getD default
theorem rootMem (s : Book) (idx : Nat) (within : idx < s.count) :
    rootOf s idx ∈ s.cert.entries.toList := by
  have sz : s.cert.entries.size = s.count := RowTree.size_rows s.tree
  have hi : idx < s.cert.entries.size := sz ▸ within
  have lk : s.tree.lookup idx = some (s.cert.entries[idx]) := by
    rw [RowTree.lookup_rows]
    exact Array.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  simp only [rootOf,lk,Option.getD_some]
  exact Array.getElem_mem_toList hi
#print axioms accepted
end PairLeaf180.W5

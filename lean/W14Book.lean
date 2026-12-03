import W14Numeric
namespace PairLeaf180.W14.Caps
open SW AllEven W5 MidCut MidCut.Check MidCut.XTable
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

inductive Bank where
  | chunk (data : Nat)
  | fork (leftSize : Nat) (left right : Bank)

def Bank.get (width : Nat) : Bank → Nat → Nat
  | .chunk data, i => (data >>> (width*i)) &&& (2^width-1)
  | .fork size l r, i => if i < size then l.get width i else r.get width (i-size)
structure Book where
  count : Nat
  keys : Bank
  codes : Bank
def Book.key (b : Book) := b.keys.get 66
def Book.ins (b : Book) (i : Nat) :=
  let code := b.codes.get 121 i
  let col := fun x => (⟨x%6,Nat.mod_lt _ (by decide)⟩ : Col)
  let field := fun (c : Col) => (code >>> (1+20*c.val)) &&& 1048575
  if code.testBit 0 then Instructions.pairLeaf (fun c => col (field c))
  else Instructions.replies fun c =>
    let f := field c
    if f = 0 then none else
      let x := f-1
      let d := x >>> 3
      some (col (x &&& 7), if d = 0 then .win else .node (d-1))

def edge (b : Book) (n : Bool) (t : Col → Stats) (c : Col)
    (entry : Option (Col × Destination)) : Bool :=
  if (t c).ht < lim n c then
    match entry with
    | none => false
    | some (e,z) =>
      let mid := push t c false
      let next := push mid e true
      decide ((mid e).ht < lim n e) && !maskFour (blackMask n mid t) &&
        match z with
        | .win => maskFour (fun k => (next k).white)
        | .node j => decide (j < b.count ∧ b.key j = keyOf next)
  else true
def row (b : Book) (n : Bool) (i : Nat) := withStats (lanes (b.key i)) fun t =>
  decide (∀ c, (t c).ht ≤ lim n c) &&
    match b.ins i with
    | .pairLeaf p => Ceiling.matchingCheckP 12 (fun c => (t c).ht) (fun c => (t c).black) p
    | .replies f => decide (∃ c, (t c).ht < lim n c) && !maskFour (blackMask n t t) &&
        Check.allCols (fun c => edge b n t c (f c))

def wordsAt (b : Book) (i : Nat) := decodeCeilingKey 10 (b.key i)
private theorem caps10 {n : Bool} {s : Columns} (cap : ∀ c, (s c).length ≤ lim n c) (c) :
    (s c).length ≤ 10 := Nat.le_trans (cap c) (lim_le' n c)
where lim_le' (n c) : lim n c ≤ 10 := by unfold lim; split <;> decide
private theorem fitsAfter {n s c x} (cap : ∀ z, (s z).length ≤ lim n z)
    (legal : (s c).length < lim n c) : ∀ z, (putWord s c x z).length ≤ lim n z := by
  intro z
  by_cases eq : z=c
  · subst z; simp [putWord]; omega
  · simpa [putWord,eq] using cap z

theorem sound (b : Book) (n : Bool) (root : Columns) (H : Nat)
    (digits : RangeOK digitOK 0 2048) (rows : RangeOK (row b n) 0 b.count)
    (even : H%2=0) (size : 12 ≤ H) (nonempty : 0 < b.count)
    (key : b.key 0 = ceilingKey 10 root) (room : ∀ c, (root c).length ≤ 10)
    (initial : maskFour (dark n root root) = false) : WWin false (pureAirPos H root) := by
  let I := fun p : Pos => p.h = H ∧ ∃ i, i < b.count ∧ Ready n (wordsAt b i) p
  have strategy := round_induction I (by
    intro p mem nb nw
    obtain ⟨height,i,hi,v⟩ := mem
    let s := wordsAt b i
    have ok := rows i (Nat.zero_le _) hi
    rw [row,withStats_eq,lanes_eq digits] at ok
    obtain ⟨cap0,rule⟩ := Bool.and_eq_true_iff.mp ok
    have cap : ∀ c, (s c).length ≤ lim n c := of_decide_eq_true cap0
    have evp : p.h%2=0 := height ▸ even
    have big : 12 ≤ p.h := height ▸ size
    cases ins : b.ins i with
    | pairLeaf partner =>
      rw [ins] at rule
      exact .inl (leaf v (caps10 cap) evp big nb rule)
    | replies f =>
      rw [ins] at rule
      obtain ⟨⟨can,safe0⟩,edges⟩ := (Bool.and_eq_true_iff.mp rule).imp_left Bool.and_eq_true_iff.mp
      obtain ⟨c₀,first⟩ := of_decide_eq_true can
      have existsFree := (playExplicit (x := false) v (by omega) first).1
      right
      refine ⟨⟨c₀,existsFree⟩,fun c legal => ?_⟩
      by_cases active : (s c).length < lim n c
      · obtain ⟨_,mid,old⟩ := playExplicit (x := false) v (by omega) active
        have br := Check.allCols_iff.mp edges c
        change edge b n (snap s) c (f c) = true at br
        have small : (snap s c).ht < lim n c := active
        simp only [edge,small,↓reduceIte] at br
        cases h : f c with
        | none => simp [h] at br
        | some action =>
          obtain ⟨e,z⟩ := action
          rw [h] at br
          simp only [← snap_push,blackMask_snap,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at br
          obtain ⟨⟨nextFree,midSafe⟩,dest⟩ := br
          have capB := fitsAfter (x := false) cap active
          obtain ⟨canW,nxt,_⟩ := playExplicit (x := true) mid (by change 10 ≤ p.h; omega) nextFree
          refine ⟨e,canW,safe old (caps10 capB) midSafe,?_⟩
          cases z with
          | win => exact .inl (white nxt dest)
          | node j =>
            obtain ⟨hj,k⟩ := of_decide_eq_true dest
            right
            refine ⟨height,j,hj,?_⟩
            rw [wordsAt,k,keyOf_snap,decode_ceilingKey 10 _ (caps10 (fitsAfter capB nextFree))]
            exact nxt
      · have full : (s c).length = lim n c := by have := cap c; omega
        obtain ⟨roomW,mid,nxt⟩ := playPark v evp legal full
        exact ⟨c,roomW,safe mid (caps10 cap) (by simpa only [s,wordsAt,blackMask_snap,Bool.not_eq_true'] using safe0),
          .inr ⟨height,i,hi,nxt⟩⟩)
  have atRoot : wordsAt b 0 = root := by rw [wordsAt,key,decode_ceilingKey 10 root room]
  have ready : Ready n root (pureAirPos H root) := ⟨fun c => by
    change (root c).length+1 ≤ H+1
    have := room c
    omega,fun c => ord_at_base _ _⟩
  exact strategy _ ⟨rfl,0,nonempty,atRoot.symm ▸ ready⟩
    (safe (fun c => OrdReady.toOrdView (ready.col c)) room initial)

theorem cone {b n root} {p : Rep}
    (digits : RangeOK digitOK 0 2048) (rows : RangeOK (row b n) 0 b.count)
    (nonempty : 0 < b.count) (key : b.key 0 = ceilingKey 10 root)
    (room : ∀ c, (root c).length ≤ 10) (initial : maskFour (dark n root root) = false)
    (ev : p.pos.h%2=0) (size : 12 ≤ p.pos.h) (ranks : rootB p.pos.h (W13.Ceiling.flatEntry root) = true)
    (same : samePosB (wordsPos p.pos.h root) p.pos = true) : ConeWin p := by
  let e := W13.Ceiling.flatEntry root
  have bound : wordsPos p.pos.h e.words = p.pos :=
    samePosB_spec (wordsPos_stack _ _) (Complete.board6ToPos_stacks _ _) same
  obtain ⟨_,uniq,init⟩ := rootB_spec ranks
  intro q path
  obtain ⟨j,eq⟩ := leaf_cone_eq (wordsPos_stack _ _) uniq init q (bound.symm ▸ path)
  have flat : airCuts e = true := by apply Check.allCols_iff.mpr; intro c; rfl
  rw [eq,air_image flat,← W13.Ceiling.pureAir_words]
  exact sound b n root _ digits rows (by omega) (by omega) nonempty key room initial

#print axioms sound
#print axioms cone
end PairLeaf180.W14.Caps

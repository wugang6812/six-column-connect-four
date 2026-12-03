import W14Ceiling

namespace PairLeaf180.W14.Caps
open SW AllEven W5
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

open Lean Elab Command in
run_cmd
  for (mod, names) in [
      (`CeilingAndTallCol, [`axis,`axis_cell,`axis_stack,`ordPaint,`color,`wordMask,`wordMask_test,
        `InWord,`OrdView,`OrdReady,`OrdReady.short,`OrdView.read,`ord_stutter,`ord_at_base,
        `OrdReady.toOrdView,`OrdReady.paired,`OrdView.base,`OrdView.extra,`OrdView.image,`OrdView.mk,
        `ord_play_base,`four_lines,`leaf_height,`putWord,`round_induction,`wordBits,`packDigits]),
      (`SWTableChecker, [`maskFour,`maskFour_spec,`withNat,`withNat_eq,`withSix,`six_eta])] do
    for s in names do
      let n := mkPrivateNameCore mod (`PairLeaf180.AllEven ++ s)
      unless (← getEnv).contains n do throwError "Missing declaration {n}"
      modifyEnv fun env => addAlias env (`PairLeaf180.W14.Caps ++ s) n

def short (narrow : Bool) (c : Col) := narrow && (c == 0)
def lim (narrow : Bool) (c : Col) := if short narrow c then 2 else 10
def ghost (narrow : Bool) (c : Col) := if short narrow c then 21844 else 21504
private theorem lim_le (n : Bool) (c : Col) : lim n c ≤ 10 := by unfold lim; split <;> decide
private theorem lim_even (n : Bool) (c : Col) : lim n c % 2 = 0 := by unfold lim; split <;> decide
private theorem ghost_ok {n c y} (hy : y < 15) :
    (ghost n c).testBit y = decide (lim n c ≤ y ∧ y%2=0) := by
  cases h : short n c
  · simpa only [ghost,lim,h,Bool.false_eq_true,↓reduceIte] using
      (show ∀ i : Fin 15, (21504:Nat).testBit i.val = decide (10 ≤ i.val ∧ i.val%2=0) by decide) ⟨y,hy⟩
  · simpa only [ghost,lim,h,↓reduceIte] using
      (show ∀ i : Fin 15, (21844:Nat).testBit i.val = decide (2 ≤ i.val ∧ i.val%2=0) by decide) ⟨y,hy⟩

structure Ready (n : Bool) (s : Columns) (p : Pos) : Prop where
  cap : ∀ c, (p.col c).top ≤ p.h+1
  col : ∀ c, OrdReady (lim n c) (s c) (p.col c)

abbrev View (n : Bool) (s : Columns) (full : Col → Prop) (p : Pos) :=
  ∀ c, OrdView (lim n c) (s c) (full c) (p.col c)
abbrev Full (n : Bool) (s : Columns) (c : Col) := (s c).length = lim n c

theorem playExplicit {n s p c x} (v : Ready n s p) (fits : 10 ≤ p.h)
    (lt : (s c).length < lim n c) :
    Free p c ∧ Ready n (putWord s c x) (play p c x) ∧
      View n (putWord s c x) (Full n s) (play p c x) := by
  have u := v.col c
  have base : p.col c = axis (s c).length (ordPaint (s c)) := by
    have h := OrdView.image (OrdReady.toOrdView u)
    rwa [OrdReady.short u lt] at h
  have legal : Free p c := by
    unfold Free
    rw [base]
    change (s c).length+1 ≤ _
    have := lim_le n c
    omega
  have changed : (play p c x).col c = axis ((s c)++[x]).length (ordPaint ((s c)++[x])) := by
    simpa only [play,↓reduceIte,base] using ord_play_base (s c) x
  have after : Ready n (putWord s c x) (play p c x) := by
    refine ⟨play_preserves_cap legal v.cap x,fun z => ?_⟩
    by_cases eq : z = c
    · subst z; rw [changed]; simpa [putWord] using ord_at_base (lim n c) ((s c)++[x])
    · simpa [putWord,play,eq] using v.col z
  refine ⟨legal,after,fun z => ?_⟩
  by_cases eq : z = c
  · subst z
    have curr := after.col c
    refine OrdView.mk (OrdView.base (OrdReady.toOrdView curr)) ?_ (OrdView.image (OrdReady.toOrdView curr))
    simp [putWord,changed,axis]
  · simpa [putWord,play,eq,Full] using OrdReady.toOrdView (v.col z)

theorem playPark {n s p c} (v : Ready n s p) (even : p.h%2=0)
    (legal : Free p c) (eq : (s c).length = lim n c) :
    Free (play p c false) c ∧ View n s (Full n s) (play p c false) ∧
      Ready n s (play (play p c false) c true) := by
  obtain ⟨room,mid,last⟩ := ord_stutter (v.col c) eq (lim_even n c) even legal
  have free : Free (play p c false) c := by simpa [Free,play] using room
  refine ⟨free,fun z => ?_,⟨play_preserves_cap free (play_preserves_cap legal v.cap false) true,fun z => ?_⟩⟩
  · by_cases e : z=c
    · subst z; simpa [play,Full] using mid
    · simpa [play,e,Full] using OrdReady.toOrdView (v.col z)
  · by_cases e : z=c
    · subst z; simpa [play] using last
    · simpa [play,e] using v.col z

def dark (n : Bool) (s base : Columns) (c : Col) :=
  wordMask false (s c) ||| (if Full n base c then ghost n c else 0)

theorem safe {n s base p} (v : View n s (Full n base) p) (cap : ∀ c, (s c).length ≤ 10)
    (ok : maskFour (dark n s base) = false) : ¬ Four p false := by
  intro won
  obtain ⟨a,r,cells⟩ := (four_lines ..).mp won
  let r' := if r < 10 then r else 10+r%2
  have lt' : r' ≤ 11 := by dsimp [r']; split <;> omega
  have par : r'%2 = r%2 := by dsimp [r']; split <;> omega
  have yes := (maskFour_spec (dark n s base)).mpr ((Encoding.four_iff _).mpr ⟨r',a,?_⟩)
  · simp [ok] at yes
  · intro i
    let c := a.col i
    let d := a.dy i
    have dy : d ≤ 3 := Encoding.dy_le a i
    obtain ⟨_,stone⟩ := cells i
    obtain ⟨under,paint⟩ := OrdView.read (v c) stone
    change ordPaint (s c) (r+d) = false at paint
    change r+d < (p.col c).top-1 at under
    change (dark n s base c).testBit (r'+d) = true
    rw [dark,Nat.testBit_or,Bool.or_eq_true]
    by_cases old : r+d < (s c).length
    · left
      have small : r < 10 := by have := cap c; omega
      simp only [r',small,↓reduceIte]
      exact (wordMask_test ..).mpr ⟨old,by simpa [ordPaint,old] using paint⟩
    · right
      obtain ⟨full,eq⟩ := OrdView.extra (v c) (by omega)
      rw [ite_eq_left full,ghost_ok (by omega),decide_eq_true_eq]
      have odd : (r+d)%2 ≠ 1 := by simpa [ordPaint,old] using paint
      have low : lim n c ≤ r'+d := by
        by_cases small : r < 10
        · simp [r',small]; omega
        · have := lim_le n c; simp [r',small]; omega
      exact ⟨low, by omega⟩

theorem white {n s p} (v : Ready n s p) (ok : maskFour (fun c => wordMask true (s c)) = true) :
    Four p true := by
  obtain ⟨r,a,win⟩ := (Encoding.four_iff _).mp ((maskFour_spec _).mp ok)
  apply (four_lines ..).mpr
  refine ⟨a,r,fun i => ?_⟩
  obtain ⟨lo,col⟩ := (wordMask_test ..).mp (win i)
  have u := v.col (a.col i)
  have ht := OrdView.base (OrdReady.toOrdView u)
  have upper := v.cap (a.col i)
  refine ⟨by omega,?_⟩
  rw [OrdView.image (OrdReady.toOrdView u)]
  apply axis_cell.mpr
  exact ⟨by omega,by simpa [ordPaint,lo] using col⟩

theorem leaf {n s p partner} (v : Ready n s p) (cap : ∀ c, (s c).length ≤ 10)
    (ev : p.h%2=0) (size : 12 ≤ p.h) (nb : ¬ Four p false) (pass : Ceiling.fastLeaf s partner = true) :
    WWin false p := by
  obtain ⟨m,pl⟩ := leaf_height (Ceiling.fastLeaf_sound pass) cap (by decide) ev size
  apply pairLeaf_with_completed_tails pl _ _ v.cap nb
  · refine ⟨fun c => OrdView.base (OrdReady.toOrdView (v.col c)),?_,?_,?_⟩
    · intro c lt
      change (s c).length < (p.col c).top-1 at lt
      have eq := (OrdView.extra (OrdReady.toOrdView (v.col c)) lt).2
      exact ⟨by change (s c).length%2=0; rw [eq]; exact lim_even n c,
        (OrdReady.paired (v.col c)).resolve_left (by omega)⟩
    · intro c y lt
      change y < (s c).length at lt
      change decide ((p.col c).read (y+1) = .stone false) = (decide (y < (s c).length) && !color (s c) y)
      have base := OrdView.base (OrdReady.toOrdView (v.col c))
      rw [OrdView.image (OrdReady.toOrdView (v.col c))]; simp [axis,ordPaint,lt,show y < (p.col c).top-1 by omega]
    · intro c y lo hi
      change (s c).length ≤ y at lo
      change y < (p.col c).top-1 at hi
      change decide ((p.col c).read (y+1) = .stone false) = _
      rw [OrdView.image (OrdReady.toOrdView (v.col c))]; simp [axis,hi,ordPaint,Nat.not_lt.mpr lo]
  · intro c; rw [OrdView.image (OrdReady.toOrdView (v.col c))]; apply axis_stack

#print axioms safe
#print axioms white
#print axioms leaf
#print axioms playExplicit
#print axioms playPark
end PairLeaf180.W14.Caps

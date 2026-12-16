import TheoryEven.LocalPlans
import TheoryEven.Projection

/-! ## FastLT -/

/- Adapted from odd_2m1/lean/FastLT.lean. Here White is true. -/

/- A sparse implementation of the LT timing rule. Iterate only over
   start bits of enemy fours, then over their possible final attacks.
   The support mask at each such attack contains precisely the old own
   stones and the paired own stones already due in those columns. -/
namespace C4EvenTheory.Bits
open Book

namespace LT

def scan (f : Nat → Bool) : Nat → Nat → Bool
  | 0, z => z == 0
  | n+1, z => z == 0 || (f z.log2 && scan f n (z % (2^z.log2)))

theorem scan_ok {f : Nat → Bool} {n z i : Nat} (ok : scan f n z = true)
    (bit : z.testBit i = true) : f i = true := by
  induction n generalizing z with
  | zero =>
    have zero := beq_iff_eq.mp ok
    simp [zero] at bit
  | succ n ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with rfl | ⟨last,rest⟩
    · simp at bit
    rcases Nat.lt_trichotomy i z.log2 with low|rfl|high
    · exact ih rest (by simp [Nat.testBit_mod_two_pow,low,bit])
    · exact last
    · have bad := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := z))
        (Nat.pow_le_pow_right (by decide : 0 < 2) high))
      simp [bad] at bit

private theorem startBit {z d k : Nat}
    (bits : ∀ i : Fin 4, z.testBit (k+d*i.val) = true) :
    (run z d).testBit k = true := by
  simp only [run,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  refine ⟨⟨bits 0,?_⟩,?_,?_⟩
  · rw [show d+k = k+d*(1 : Fin 4).val by change _=k+d*1;omega]; exact bits 1
  · rw [show d+d+k = k+d*(2 : Fin 4).val by change _=k+d*2;omega]; exact bits 2
  · rw [show d+(d+d+k) = k+d*(3 : Fin 4).val by change _=k+d*3;omega]; exact bits 3

/-- A smaller mask suffices when finding a line. Unselected stones are
    erased only for the bit test. -/
theorem subFour {w z : Nat} {b : Board w}
    (sub : ∀ i, z.testBit i = true → ∃ c : Fin w, ∃ y, i = ix b.h c y ∧
      y < b.h ∧ y < b.ht c ∧ b.stone c y = true)
    (hit : four b.h z = true) : Four b true := by
  let q : Board w := ⟨b.h,b.ht,fun c y => z.testBit (ix b.h c y)⟩
  have m : Mask q true z := by
    intro i
    constructor
    · intro bit
      obtain ⟨c,y,eq,h,l,_⟩ := sub _ bit
      exact ⟨c,y,eq,h,l,by rw [eq] at bit;exact bit⟩
    · rintro ⟨c,y,rfl,_,_,bit⟩
      exact bit
  obtain ⟨cs,o,r,pat,cells⟩ := (four_iff m).mp hit
  refine ⟨cs,o,r,pat,fun i => ?_⟩
  obtain ⟨h,l,bit⟩ := cells i
  obtain ⟨c,y,e,lt,_,p⟩ := sub _ bit
  obtain ⟨col,row⟩ := unique (Nat.le_of_lt h) (Nat.le_of_lt lt) e
  exact ⟨h,l,by rw [Fin.ext col,row];exact p⟩

/-- If a fresh cell is the final attack, only the stones below it are
    available. Otherwise the answering stone above it is also present. -/
def support (h A last r : Nat) : Nat :=
  if A.testBit r then 0 else
    file h (r / (h+1)) &&& (2^(if r == last then r else r+2) - 1)

def supports (h A last k d : Nat) : Nat :=
  support h A last k ||| support h A last (k+d) |||
  support h A last (k+d*2) ||| support h A last (k+d*3)

def answer (h A W F k d last : Nat) :=
  A.testBit last || four h (W ||| (F &&& supports h A last k d))

def line (h A W F d k : Nat) :=
  eachFile (fun j => answer h A W F k d (k+d*j)) 4

def direction (h A W D F d : Nat) :=
  scan (line h A W F d) (6*(h+1)) (run D d)

def timing (h B W D F : Nat) :=
  let test := direction h (B ||| W) W D F
  test 1 && test (h+1) && test h && test (h+2)

private theorem supports_spec {h A last k d m : Nat}
    (hit : (supports h A last k d).testBit m = true) :
    ∃ i : Fin 4, (support h A last (k+d*i.val)).testBit m = true := by
  simp only [supports,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with (((a|a)|a)|a)
  · exact ⟨0,a⟩
  · exact ⟨1,by simpa only [Fin.val_one,Nat.mul_one] using a⟩
  · exact ⟨2,a⟩
  · exact ⟨3,a⟩

variable {w : Nat} {b : Board w} {B W D F : Nat} {u : Fin w → Nat}

private theorem support_cell (p : Rep b B W)
    {c e j : Fin w} {y r z : Nat} (lim : r < b.h) (hy : y < b.h)
    (need : r < b.ht e ∨ (if e = j ∧ r = z then r else r+2) ≤ u e)
    (hit : (support b.h (B ||| W) (ix b.h j z) (ix b.h e r)).testBit (ix b.h c y) = true) :
    y < u c := by
  have col : ix b.h e r / (b.h+1) = e.val := by
    rw [ix,Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (by omega),Nat.add_zero]
  unfold support at hit
  split at hit
  · simp at hit
  next fresh =>
    have l := need.resolve_left (fun old => fresh ((p.occ e r (Nat.le_of_lt lim)).mpr old))
    rw [col,Nat.testBit_and,Bool.and_eq_true,file_bit,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at hit
    obtain ⟨⟨a,eq,ha⟩,bound⟩ := hit
    have same : c = e := Fin.ext (unique (Nat.le_of_lt hy) (Nat.le_of_lt ha) eq).1
    subst c
    by_cases same : e = j ∧ r = z
    · rw [ite_eq_left same] at l
      rw [ite_eq_left (beq_iff_eq.mpr (show ix b.h e r = ix b.h j z by rw [same.1,same.2]))] at bound
      unfold ix at bound
      omega
    · rw [ite_eq_right same] at l
      split at bound <;> unfold ix at bound <;> omega

theorem timing_ok (p : Rep b B W) {K : Fin w → Nat}
    (dark : Mask (capped b K) false D)
    (light : Mask (capped b K) true F)
    (test : timing b.h B W D F = true) : Timing b K := by
  intro cs off z pat occ last fresh t lo needs
  simp only [timing,Bool.and_eq_true] at test
  have place (d k : Nat) (pass : direction b.h (B ||| W) W D F d = true)
      (eq : ∀ i : Fin 4, k+d*i.val = ix b.h (cs i) (z+off i)) :
      Four (capped b t) true := by
    have bit : (run D d).testBit k = true :=
      startBit fun i => (dark _).mpr ⟨cs i,_,eq i,occ i⟩
    unfold direction at pass
    have passed := scan_ok pass bit
    unfold line at passed
    have checked := each_spec passed last
    simp only [answer,eq,Bool.or_eq_true] at checked
    have new : ¬(B ||| W).testBit (ix b.h (cs last) (z+off last)) = true :=
      fun e => (Nat.not_lt.mpr fresh) ((p.occ _ _ (Nat.le_of_lt (occ last).1)).mp e)
    refine subFour ?_ (checked.resolve_left new)
    intro m hm
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hm
    rcases hm with old|⟨cell,mask⟩
    · obtain ⟨c,y,id,h,l,s⟩ := (p.white _).mp old
      exact ⟨c,y,id,h,Nat.lt_of_lt_of_le l (lo c),by simp [capped,l,s]⟩
    · obtain ⟨c,y,rfl,h,_,s⟩ := (light _).mp cell
      obtain ⟨i,hi⟩ := supports_spec mask
      rw [eq] at hi
      exact ⟨c,y,rfl,h,support_cell p (occ i).1 h (needs i) hi,s⟩
  rcases pat with ⟨c,f⟩|⟨c,f|f|f⟩
  · refine place _ (ix b.h (cs 0) z) test.1.1.1 ?_
    intro j; simp [ix,c j,f j,Nat.add_assoc]
  · refine place _ (ix b.h (cs 0) z) test.1.1.2 ?_
    intro j; unfold ix; rw [c j,f j,Nat.mul_add]; omega
  · refine place _ (ix b.h (cs 0) z) test.2 ?_
    intro j; unfold ix; rw [c j,f j,Nat.mul_add,Nat.succ_mul (b.h+1)]; omega
  · refine place _ (ix b.h (cs 0) (z+3)) test.1.2 ?_
    intro j; unfold ix; rw [c j,f j,Nat.mul_add,Nat.succ_mul b.h j.val]; omega

end LT

def fastLT (tall : Bool) (h B W caps : Nat) : Bool :=
  let add := completion h B W caps
  (!tall || all6 (fun i => landing h (B ||| W) i != 0)) &&
  !four h B && planCheck h B W caps &&
  LT.timing h B W (B ||| add) (W ||| (add <<< 1))

theorem fastLT_ok {b : Board 6} {B W caps H : Nat} {tall : Bool}
    (roof : Roof tall b.h H) (rep : Rep b B W)
    (ok : fastLT tall b.h B W caps = true) : WinFor false (raise b H) := by
  simp only [fastLT,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨air,clear⟩,base⟩,pass⟩ := ok
  obtain ⟨bd,x,y,hit,stop⟩ := plan_data rep base
  have safe : ¬Four b false := fun h => Bool.eq_false_iff.mp clear ((four_iff rep.black).mpr h)
  have time := LT.timing_ok rep x y pass
  rcases (Bool.or_eq_true ..).mp air with finite|space
  · rw [roof.fixed ((Bool.not_eq_true' _).mp finite)]
    exact oplLT b _ bd safe time hit stop
  · exact oplLTLift b _ bd safe time hit stop H
      (fun i => (rep.legal i).mp (bne_iff_ne.mp (all6_ok space i))) roof.high roof.parity

end C4EvenTheory.Bits

/-! ## FastExchange -/

/- Adapted from odd_2m1/lean/FastExchange.lean. Here White is true. -/

/- Timed exchanges. A dormant pair does not own either prospective
   response yet. Before first contact, freeze the remaining active files,
   permit one local pair in the attacked file and test the passive files
   to their stops. Only the safety of the first move of that extra pair
   is used. After contact, transfer all earlier passive moves to the
   appropriate successor. -/
namespace C4EvenTheory.Bits.TimedMatch
open Matching Book
variable {w H : Nat} {b q : Board w} {k r : Fin w → Nat}

structure Stage (b : Board w) (k : Fin w → Nat) : Prop where
  lo : ∀ c, b.ht c ≤ k c
  clear : ¬ Four b false
  resume : ∀ {a : Board w}, Phase b k a → ¬ Four a false → WinFor false a

theorem Stage.win (s : Stage b k) : WinFor false b :=
  s.resume ⟨Below.refl b, below_capped s.lo, fun _ => rfl⟩ s.clear

structure Ready (b : Board w) (k : Fin w → Nat) : Prop where
  bounds : Bounds b k
  clear : ¬ Four b false
  time : Timing b k
  hit : Four (capped b k) true
  urgent : ∀ c, k c < b.h →
    Four (capped b (fun d => if d = c then k c else b.ht d)) true

private theorem readyStage (s : Ready b k) : Stage b k := by
  refine ⟨fun c => (s.bounds c).1, s.clear, ?_⟩
  intro a start safe
  have fit (i : Fin w) : a.ht i ≤ k i ∧ k i ≤ a.h ∧ k i % 2 = a.ht i % 2 :=
    ⟨start.high.le i, start.low.height ▸ (s.bounds i).2.1,
      (s.bounds i).2.2.trans (start.parity i).symm⟩
  have full : Below (capped b k) (capped a k) :=
    ⟨start.low.height,fun _ => Nat.le_refl _,fun i y _ => (start.ink i y).symm⟩
  exact oplLT a k fit safe (s.time.resume start) (full.four s.hit)
    (fun c lt => (start.one c).four (s.urgent c (by rw [start.low.height];exact lt)))

private theorem raiseLocal {c : Fin w} (s : Local b k c)
    (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    Local (raise b H) (raiseCut b k H) c := by
  obtain ⟨lo, hi, even, urgent⟩ := s
  by_cases e : k c = b.h
  · simp only [Local, raiseCut, e, ite_true, raise]
    exact ⟨by omega, Nat.le_refl _, by omega, fun h => (Nat.lt_irrefl _ h).elim⟩
  · simp only [Local, raiseCut, ite_eq_right e]
    exact ⟨lo, Nat.le_trans hi le, even,
      fun _ => growFour le (fun _ => Nat.le_refl _) (urgent (Nat.lt_of_le_of_ne hi e))⟩

private theorem localStep {c : Fin w} (s : Local b k c)
    (phase : Phase b k q) (live : ¬ Four q true) (free : Free q c) :
    Free (play q c false) c ∧ q.ht c + 1 < k c := by
  obtain ⟨_, hi, even, urgent⟩ := s
  have upper : q.ht c ≤ k c := phase.high.le c
  have h := phase.low.height
  have par := phase.parity c
  unfold Free at free
  by_cases stop : q.ht c = k c
  · exact (live (phase.stop stop (urgent (by omega)))).elim
  exact ⟨by simp only [Free, play, ite_true]; omega, by omega⟩

private theorem raiseTime (time : Timing b k) (bd : Bounds b k)
    (le : b.h ≤ H) (room : H ≠ b.h → ∀ c, b.ht c < b.h) :
    Timing (raise b H) (raiseCut b k H) := by
  by_cases e : H = b.h
  · subst H
    have kEq : raiseCut b k b.h = k := by
      funext i
      unfold raiseCut
      split <;> simp_all
    rw [kEq]
    exact time
  exact time.lift (room e) (fun c => (bd c).2) le

private theorem ofReady (s : Ready b k) (le : b.h ≤ H) (par : H % 2 = b.h % 2)
    (room : H ≠ b.h → ∀ c, b.ht c < b.h) : Stage (raise b H) (raiseCut b k H) := by
  have inc (i : Fin w) : k i ≤ raiseCut b k H i := by
    unfold raiseCut
    split <;> omega
  have steps (c : Fin w) : Local (raise b H) (raiseCut b k H) c :=
    raiseLocal ⟨(s.bounds c).1, (s.bounds c).2.1, (s.bounds c).2.2, s.urgent c⟩ le par
  refine readyStage ⟨fun i => ⟨(steps i).1,(steps i).2.1,(steps i).2.2.1⟩,
    ?_,raiseTime s.time s.bounds le room,growFour le inc s.hit,fun c => (steps c).2.2.2⟩
  rintro ⟨cs, off, z, pat, cells⟩
  exact s.clear ⟨cs, off, z, pat, fun i =>
    ⟨Nat.lt_of_lt_of_le (cells i).2.1
      (Nat.le_trans (s.bounds _).1 (s.bounds _).2.1), (cells i).2⟩⟩

def Screen (b : Board w) (k : Fin w → Nat) (i : Fin w) : Prop :=
  ∃ r, Timing b r ∧ (∀ c, k c ≤ r c) ∧ k i < r i

def Join (b : Board w) (A : Fin w → Bool) (k : Fin w → Nat) (i : Fin w) : Prop :=
  ∃ j, A j = true ∧ i ≠ j ∧ Free b i ∧ Free b j ∧
    ∃ r, Stage (exchange b i j) r ∧ ∀ c, c ≠ i → c ≠ j → k c ≤ r c

theorem compose (A : Fin w → Bool) (k : Fin w → Nat)
    (some : ∃ i, A i = true)
    (fixed : ∀ c, A c = false → Local b k c)
    (screen : ∀ i, A i = true → Screen b (waitCut b A k) i)
    (next : ∀ i, A i = true → Join b A (waitCut b A k) i) :
    Stage b (waitCut b A k) := by
  let K := waitCut b A k
  have lo (c : Fin w) : b.ht c ≤ K c := by
    cases e : A c
    · simpa only [K, waitCut, e, Bool.false_eq_true, ite_false] using (fixed c e).1
    · simp [K,waitCut,e]
  have same {a : Board w} (s : Phase b K a) (i : Fin w) (e : A i = true) :
      a.ht i = b.ht i :=
    Nat.le_antisymm (by simpa only [K,waitCut,capped,e,ite_true] using s.high.le i)
      (s.low.le i)
  obtain ⟨u, eu⟩ := some
  obtain ⟨v, _, _, fu, _, _, child, _⟩ := next u eu
  have clear : ¬ Four b false := fun win =>
    child.clear (((below_play ..).trans (below_play ..)).four win)
  refine ⟨lo,clear,?_⟩
  intro a start safe
  refine forceWhite (Phase b K) start safe ?_
  intro q s quiet live
  have h := s.low.height
  refine ⟨⟨u, by simpa only [Free, same s u eu, ← h] using fu⟩, fun c f => ?_⟩
  cases e : A c
  · have stop : Local b K c := by
      simpa only [Local,K,waitCut,e,Bool.false_eq_true,ite_false] using fixed c e
    obtain ⟨g, more⟩ := localStep stop s live f
    obtain ⟨_,time,le,_⟩ := screen u eu
    have guard := time.guard (s.extend le) quiet live (Nat.lt_of_lt_of_le
      (Nat.lt_of_succ_lt more) (le c))
    exact ⟨guard,c,g,.inl (s.pair more)⟩
  · obtain ⟨j, ej, ne, _, fj, _, post, fit⟩ := next c e
    have back := s.exchange ne (same s c e) (same s j ej) fit post.lo
    obtain ⟨_,time,le,more⟩ := screen c e
    have guard := time.guard (s.extend le) quiet live (Nat.lt_of_le_of_lt (s.high.le c) more)
    exact ⟨guard,j,by simpa only [Free, play, ite_eq_right (Ne.symm ne), same s j ej, ← h]
      using fj,.inr (post.resume back (whiteClear guard))⟩

end C4EvenTheory.Bits.TimedMatch

namespace C4EvenTheory.Bits.TimedMatch
open Matching Book LineTest
variable {b : Board 6} {B W H caps : Nat} {tall : Bool} {k : Fin 6 → Nat}

/- The pre-contact cap vector has no terminal obligation in the unopened
   files. The same low-bit formula as DualBitLeaf determines its colors. -/
private theorem mod_three (k : Nat) : 2^k % 3 = k % 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; by_cases e : k % 2 = 0 <;> omega

private theorem strip (k y : Nat) :
    (2^k / 3).testBit y = true ↔ y < k ∧ y % 2 = k % 2 := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    cases y with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_eq, Nat.pow_succ]
      have := mod_three k
      omega
    | succ y =>
      rw [Nat.testBit_succ, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _
        (by decide : 0 < 2), ih]
      omega

def band (t k : Nat) (x : Bool) :=
  let u := 2^k / 3 ^^^ 2^t / 3
  if x then u <<< 1 else u

private theorem band_bit {t k : Nat} (ord : t ≤ k) (par : t % 2 = k % 2) (y : Nat) (x : Bool) :
    (band t k x).testBit y = true ↔ t ≤ y ∧ y < k ∧ decide (y % 2 ≠ t % 2) = x := by
  have diff (i : Nat) : (2^k / 3 ^^^ 2^t / 3).testBit i = true ↔
      t ≤ i ∧ i < k ∧ i % 2 = t % 2 := by
    rw [Nat.testBit_xor]
    have h := strip k i
    have g := strip t i
    cases e : (2^k / 3).testBit i <;> cases d : (2^t / 3).testBit i <;>
      simp [e,d] at h g ⊢ <;> omega
  cases x <;> simp only [band,ite_true,Bool.false_eq_true,ite_false,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,diff,decide_eq_false_iff_not,Decidable.not_not] <;> omega

def join (f : Fin 6 → Nat) : Nat :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5

private theorem join_bit (f : Fin 6 → Nat) (i : Nat) :
    (join f).testBit i = true ↔ ∃ c, (f c).testBit i = true := by
  simp only [join,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro (((((e|e)|e)|e)|e)|e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
    · exact ⟨3,e⟩
    · exact ⟨4,e⟩
    · exact ⟨5,e⟩
  · rintro ⟨c,e⟩
    have cases6 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [e]

def paint (h : Nat) (t k : Fin 6 → Nat) (x : Bool) : Nat :=
  join (fun c => band (t c) (k c) x <<< ((h+1)*c.val))

private theorem paint_ok {x : Bool} {a : Nat} (old : Mask b x a)
    (bd : Bounds b k) : Mask (capped b k) x (a ||| paint b.h b.ht k x) := by
  intro i
  rw [Nat.testBit_or,Bool.or_eq_true,old]
  simp only [paint,join_bit,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,capped]
  constructor
  · rintro (⟨c,y,e,h,t,v⟩ | ⟨c,ge,bit⟩)
    · exact ⟨c,y,e,h,Nat.lt_of_lt_of_le t (bd c).1, by rw [ite_eq_left t,v]⟩
    obtain ⟨lo,hi,col⟩ := (band_bit (bd c).1 (bd c).2.2.symm _ x).mp bit
    exact ⟨c,_,(Nat.add_sub_of_le ge).symm,Nat.lt_of_lt_of_le hi (bd c).2.1,hi,
      by rw [ite_eq_right (Nat.not_lt.mpr lo),col]⟩
  · rintro ⟨c,y,rfl,h,t,v⟩
    split at v
    · next prior => exact .inl ⟨c,y,rfl,h,prior,v⟩
    · next fresh =>
      refine .inr ⟨c,Nat.le_add_right ..,?_⟩
      rw [ix,Nat.add_sub_cancel_left]
      exact (band_bit (bd c).1 (bd c).2.2.symm _ x).mpr ⟨Nat.le_of_not_lt fresh,t,v⟩

def fence (t : Fin 6 → Nat) (A : Fin 6 → Bool) (caps : Nat) (i c : Fin 6) :=
  if A c then if c = i then t c + 2 else t c else capAt caps c

def pre (tall : Bool) (h B W caps : Nat) (A : Fin 6 → Bool) (i : Fin 6) :=
  let t := (decode h B W).ht
  let k := fence t A caps i
  decide (t i + 2 ≤ h) && (!tall || room (decode h B W) 1) &&
    LT.timing h B W (B ||| paint h t k false) (W ||| paint h t k true)

def check (tall : Bool) (h B W caps : Nat) (A : Fin 6 → Bool) :=
  (List.finRange 6).all (fun c => !A c || pre tall h B W caps A c)

private theorem screens {A : Fin 6 → Bool} (roof : Roof tall b.h H) (p : Rep b B W)
    (fixed : ∀ c, A c = false → Local b (fun d => capAt caps d) c)
    (ok : check tall b.h B W caps A = true)
    (i : Fin 6) (active : A i = true) :
    Screen (raise b H) (waitCut (raise b H) A (raiseCut b (fun d => capAt caps d) H)) i := by
  have tested := List.all_eq_true.mp ok i (List.mem_finRange _)
  have ht : (decode b.h B W).ht = b.ht := funext (decode_ht p)
  simp only [active,Bool.not_true,Bool.false_or,pre,ht,Bool.and_eq_true,decide_eq_true_eq] at tested
  obtain ⟨⟨openI,space⟩,pass⟩ := tested
  let K := fence b.ht A caps i
  have bd : Bounds b K := by
    intro c
    cases f : A c
    · obtain ⟨l,h,e,_⟩ := fixed c f
      simpa only [K,fence,f,Bool.false_eq_true,ite_false] using And.intro l (And.intro h e)
    · by_cases eq : c = i
      · subst c; simp [K,fence,active];omega
      simp [K,fence,f,eq,p.bound]
  have enough (diff : H ≠ b.h) (c : Fin 6) : b.ht c < b.h := by
    rcases (Bool.or_eq_true ..).mp space with no|yes
    · exact (diff (roof.fixed ((Bool.not_eq_true' _).mp no))).elim
    have e := room_ok yes c
    rw [decode_ht p] at e
    exact e
  have time := LT.timing_ok p (paint_ok p.black bd) (paint_ok p.white bd) pass
  refine ⟨_,raiseTime time bd roof.high enough,?_,?_⟩
  · intro c
    cases f : A c
    · simp [waitCut,K,fence,raiseCut,f]
    · have fit := (bd c).1
      have high := roof.high
      simp only [waitCut,f,ite_true,raiseCut,raise]
      split <;> omega
  · have high := roof.high
    simp [waitCut,K,fence,active,raiseCut,raise]
    split <;> omega

def finish (h B W caps : Nat) :=
  let add := completion h B W caps
  !four h B && planCheck h B W caps &&
    LT.timing h B W (B ||| add) (W ||| (add <<< 1))

private theorem finish_ok (p : Rep b B W)
    (ok : finish b.h B W caps = true) : Ready b (fun c => capAt caps c) := by
  simp only [finish,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨safe,plan⟩,pass⟩ := ok
  obtain ⟨bd,x,y,hit,stop⟩ := plan_data p plan
  exact ⟨bd,fun h => Bool.eq_false_iff.mp safe ((four_iff p.black).mpr h),
    LT.timing_ok p x y pass,hit,stop⟩

theorem finishStage (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : fastLT tall b.h B W caps = true) :
    Stage (raise b H) (raiseCut b (fun c => capAt caps c) H) := by
  simp only [fastLT,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨air,safe⟩,plan⟩,test⟩ := ok
  have ready : Ready b (fun c => capAt caps c) :=
    finish_ok p ((Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨safe,plan⟩,test⟩)
  refine ofReady ready roof.high roof.parity fun diff c => ?_
  rcases (Bool.or_eq_true ..).mp air with f | room
  · exact (diff (roof.fixed ((Bool.not_eq_true' _).mp f))).elim
  exact (p.legal c).mp (bne_iff_ne.mp (all6_ok room c))

end C4EvenTheory.Bits.TimedMatch

/- Keep the compact DualFourExchange encoding for the two orientations
   and the four mixed contacts. Add a screen at every internal stage. -/
namespace C4EvenTheory.Bits.TimedMatch
open Matching Book

variable {b : Board 6} {B W caps H : Nat} {tall : Bool}

def active2 (caps c : Nat) : Bool :=
  c == leftFile caps || c == rightFile caps

private structure Layer (b : Board 6) (caps H : Nat) : Prop where
  plan : Stage (raise b H) (waitCut (raise b H) (fun c => active2 caps c)
    (raiseCut b (fun c => capAt caps c) H))
  fixed : ∀ c : Fin 6, active2 caps c = false → Local b (fun d => capAt caps d) c

private theorem two (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : crossBy finish b.h B W caps = true)
    (space : (!tall || roomAfter b.h B W caps) = true)
    (preOK : check tall b.h B W caps (fun c => active2 caps c) = true) : Layer b caps H := by
  obtain ⟨i, j, ei, ej, ne, fi, fj, passive, left, right⟩ :=
    crossBy_data (F := Ready) (test := finish)
      (fun q e => finish_ok q e) (fun a => a.bounds) p ok
  have room (diff : H ≠ b.h) (c : Fin 6) : (exchange b i j).ht c < b.h := by
    rcases (Bool.or_eq_true ..).mp space with fixed | free
    · exact (diff (roof.fixed ((Bool.not_eq_true' _).mp fixed))).elim
    · have u := p.exchange_mask i j ne fi fj
      unfold roomAfter at free
      simp only [← ei,← ej] at free
      exact (u.legal c).mp (bne_iff_ne.mp (all6_ok free c))
  have room' (diff : H ≠ b.h) (c : Fin 6) : (exchange b j i).ht c < b.h := by
    have h := room diff c
    simp only [exchange,play] at h ⊢
    by_cases a : c = i <;> by_cases d : c = j <;> simp [a,d,ne,Ne.symm ne] at h ⊢ <;> omega
  let A := fun c : Fin 6 => active2 caps c
  let k := fun c : Fin 6 => capAt caps c
  have eq (c : Fin 6) : A c = true ↔ c = i ∨ c = j := by
    simp only [A,active2,Bool.or_eq_true,beq_iff_eq,←ei,←ej,Fin.ext_iff]
  have fixed (c : Fin 6) (f : A c = false) : Local b k c := by
    have neg : ¬ (c = i ∨ c = j) := fun e => Bool.noConfusion (f.symm.trans ((eq c).mpr e))
    obtain ⟨lo,hi,par,_,_,win⟩ := passive c (fun e => neg (.inl e)) (fun e => neg (.inr e))
    exact ⟨lo,hi,par,win⟩
  have ai := (eq i).mpr (.inl rfl)
  have aj := (eq j).mpr (.inr rfl)
  have hi : Free (raise b H) i := Nat.lt_of_lt_of_le fi roof.high
  have hj : Free (raise b H) j := Nat.lt_of_lt_of_le fj roof.high
  refine ⟨compose A (raiseCut b k H) ⟨i,ai⟩
    (fun c f => raiseLocal (fixed c f) roof.high roof.parity) (screens roof p fixed preOK) ?_, fixed⟩
  intro d active
  rcases (eq d).mp active with rfl|rfl
  · refine ⟨j, aj, ne, hi, hj, _, ofReady left roof.high roof.parity room, ?_⟩
    intro c ci cj
    have no : A c = false := Bool.eq_false_iff.mpr fun a => ((eq c).mp a).elim ci cj
    simp only [waitCut,no,Bool.false_eq_true,ite_false]
    exact Nat.le_refl _
  · refine ⟨i, ai, Ne.symm ne, hj, hi, _, ofReady right roof.high roof.parity room', ?_⟩
    intro c cj ci
    have no : A c = false := Bool.eq_false_iff.mpr fun a => ((eq c).mp a).elim ci cj
    have cmp : capAt caps c ≤ capAt (caps >>> 24) c := (passive c ci cj).2.2.2.2.1
    have hi' : capAt (caps >>> 24) c ≤ b.h := (right.bounds c).2.1
    have := roof.high
    simp only [waitCut,no,Bool.false_eq_true,ite_false,raiseCut,k,exchange,play]
    by_cases u : capAt caps c = b.h <;> by_cases v : capAt (caps >>> 24) c = b.h <;>
      simp only [u,v,raise,ite_true,ite_false] <;> omega

def twoCheck (tall : Bool) (h B W caps : Nat) :=
  crossBy finish h B W caps && (!tall || roomAfter h B W caps) &&
    check tall h B W caps (fun c => active2 caps c)

theorem twoStage (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : twoCheck tall b.h B W caps = true) :
    Stage (raise b H) (waitCut (raise b H) (fun c => active2 caps c)
      (raiseCut b (fun c => capAt caps c) H)) := by
  obtain ⟨pair,preOK⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨test,space⟩ := (Bool.and_eq_true ..).mp pair
  exact (two roof p test space preOK).plan

/-- The last four 3-bit fields of the payload give the two pairs. -/
private def third (caps : Nat) := (caps >>> 54) % 8
private def fourth (caps : Nat) := (caps >>> 57) % 8
def active4 (caps c : Nat) : Bool :=
  c == leftFile caps || c == rightFile caps || c == third caps || c == fourth caps

private def waiting (h B W caps next c : Nat) : Bool :=
  active4 caps c || (!active2 next c && capAt caps c == capAt next c &&
    (capAt caps c == h || four h (W ||| (extraB h (B ||| W) caps c <<< 1))))

private def firstCheck (tall : Bool) (h B W caps i j next : Nat) : Bool :=
  let x := landing h (B ||| W) i
  let y := landing h (B ||| W) j
  decide (i < 6) && decide (j < 6) && active4 caps i && active4 caps j &&
    i != j && x != 0 && y != 0 &&
    crossBy finish h (B ||| x) (W ||| y) next &&
    (!tall || roomAfter h (B ||| x) (W ||| y) next) &&
    check tall h (B ||| x) (W ||| y) next (fun c => active2 next c) &&
    eachFile (waiting h B W caps next) 6

private theorem first_sound {a d next : Nat} (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : firstCheck tall b.h B W caps a d next = true) :
    let A := fun c : Fin 6 => active4 caps c
    let k := fun c : Fin 6 => capAt caps c
    (∀ c : Fin 6, A c = false → Local b k c) ∧
      ∃ i : Fin 6, i.val = a ∧ A i = true ∧
        Join (raise b H) A (waitCut (raise b H) A (raiseCut b k H)) i := by
  simp only [firstCheck,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨li,lj⟩,ai⟩,aj⟩,distinct⟩,x⟩,y⟩,post⟩,space⟩,preOK⟩,files⟩ := ok
  let i : Fin 6 := ⟨a,li⟩
  let j : Fin 6 := ⟨d,lj⟩
  have ne : i ≠ j := fun h => distinct (congrArg Fin.val h)
  have fi := (p.legal i).mp x
  have fj := (p.legal j).mp y
  have u := p.exchange_mask i j ne fi fj
  have layer := two (b := exchange b i j) roof u post space preOK
  have test (c : Fin 6) (f : active4 caps c = false) :
      active2 next c = false ∧ capAt caps c = capAt next c ∧
      (capAt caps c = b.h ∨ four b.h (W ||| (extraB b.h (B ||| W) caps c <<< 1)) = true) := by
    have s := each_spec files c
    simp only [waiting,f,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
      Bool.or_eq_true,beq_iff_eq] at s
    exact ⟨s.1.1,s.1.2,s.2⟩
  constructor
  · intro c f
    have ci : c ≠ i := fun e => Bool.noConfusion (f.symm.trans (show active4 caps c = true from (congrArg (fun x : Fin 6 => active4 caps x) e).trans ai))
    have cj : c ≠ j := fun e => Bool.noConfusion (f.symm.trans (show active4 caps c = true from (congrArg (fun x : Fin 6 => active4 caps x) e).trans aj))
    obtain ⟨passive,cap,urgent⟩ := test c f
    have lo := layer.fixed c passive
    simp only [Local,exchange,play,ite_eq_right ci,ite_eq_right cj,←cap] at lo
    exact ⟨lo.1,lo.2.1,lo.2.2.1,fun lt =>
      one_hit p c lo.1 lo.2.1 lo.2.2.1 (urgent.resolve_left (Nat.ne_of_lt lt))⟩
  refine ⟨i,rfl,ai,j,aj,ne,Nat.lt_of_lt_of_le fi roof.high,
    Nat.lt_of_lt_of_le fj roof.high,_,layer.plan,?_⟩
  intro c ci cj
  cases f : active4 caps c
  · obtain ⟨passive,cap,_⟩ := test c f
    simp only [waitCut,f,passive,Bool.false_eq_true,ite_false,raiseCut,cap,exchange,play]
    exact Nat.le_refl _
  · simp only [waitCut,f,ite_true]
    have lo := layer.plan.lo c
    simpa only [waitCut,exchange,play,raise,ite_eq_right ci,ite_eq_right cj] using lo


private def pack2 (lo hi i j : Nat) :=
  lo ||| (hi <<< 24) ||| (i <<< 48) ||| (j <<< 51)

/-- Bits 0–23 and 24–47 store the two cap vectors for both pairs
    forward and both reversed. Swapping the fields of the second pair
    produces the mixed orientations. Bits 48–59 store i, j, u, v. -/
def multiCheck (tall : Bool) (h B W caps : Nat) : Bool :=
  let i := leftFile caps
  let j := rightFile caps
  let u := third caps
  let v := fourth caps
  let a := caps % 16777216
  let d := (caps >>> 24) % 16777216
  let swap := (a ^^^ d) &&& ((15 <<< (4*u)) ||| (15 <<< (4*v)))
  let b := a ^^^ swap
  let c := d ^^^ swap
  (i != u && i != v && j != u && j != v) &&
    check tall h B W caps (fun c => active4 caps c) &&
    firstCheck tall h B W caps i j (pack2 a b u v) &&
    firstCheck tall h B W caps j i (pack2 c d u v) &&
    firstCheck tall h B W caps u v (pack2 a c i j) &&
    firstCheck tall h B W caps v u (pack2 b d i j)


theorem multiStage (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : multiCheck tall b.h B W caps = true) :
    Stage (raise b H) (waitCut (raise b H) (fun c => active4 caps c)
      (raiseCut b (fun c => capAt caps c) H)) := by
  simp only [multiCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_,preOK⟩,a⟩,d⟩,u⟩,v⟩ := ok
  obtain ⟨fixed,i,ei,act,ci⟩ := first_sound roof p a
  obtain ⟨j,ej,_,cj⟩ := (first_sound roof p d).2
  obtain ⟨s,es,_,cs⟩ := (first_sound roof p u).2
  obtain ⟨t,et,_,ct⟩ := (first_sound roof p v).2
  refine compose (fun c : Fin 6 => active4 caps c) (raiseCut b (fun c => capAt caps c) H)
    ⟨i,act⟩ (fun c f => raiseLocal (fixed c f) roof.high roof.parity) (screens roof p fixed preOK) ?_
  intro m active
  simp only [active4,Bool.or_eq_true,beq_iff_eq,←ei,←ej,←es,←et,←Fin.ext_iff] at active
  rcases active with ((rfl|rfl)|rfl)|rfl
  · exact ci
  · exact cj
  · exact cs
  · exact ct


end C4EvenTheory.Bits.TimedMatch

namespace C4EvenTheory.Bits
open Book
variable {b : Board 6} {B W caps H : Nat} {tall : Bool}

abbrev timedTwo := TimedMatch.twoCheck
abbrev timedMulti := TimedMatch.multiCheck

theorem timedTwo_ok (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : timedTwo tall b.h B W caps = true) : WinFor false (raise b H) :=
  (TimedMatch.twoStage roof p ok).win

theorem timedMulti_ok (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : timedMulti tall b.h B W caps = true) : WinFor false (raise b H) :=
  (TimedMatch.multiStage roof p ok).win

end C4EvenTheory.Bits

/-! ## FastResume -/

/- A phase certificate can resume after every legal waiting prefix when
   its passive limits reach the roof on all retired files. The ghost
   guard checks these starting positions independently of timing. -/
namespace C4EvenTheory.Bits
open Matching TimedMatch Book
variable {w K H : Nat} {b : Board w} {k : Fin w → Nat}

theorem projectedStage (size : b.h = K+2) (high : b.h ≤ H)
    (bound : ∀ i, b.ht i ≤ K) (safe : ¬ Four (ghost b K) false)
    (s : Stage (raise b H) k) (full : ∀ i, b.ht i = K → k i = H) :
    ProjectedWin b K H := by
  intro q cover
  refine s.resume (Phase.extend cover ?_) (projectSafe size (by omega) bound safe cover)
  intro c
  by_cases eq : b.ht c = K
  · simp [lockLimit,projectLocks,eq,raise,full c eq]
  simpa [lockLimit,projectLocks,eq] using s.lo c

def matchFile (kind caps c : Nat) :=
  if kind == 11 then active2 caps c else if kind == 15 then active4 caps c else false

def matchCheck (h B W kind caps : Nat) :=
  if kind == 11 then timedTwo true h B W caps
  else if kind == 15 then timedMulti true h B W caps
  else kind == 5 && fastLT true h B W caps

variable {a : Board 6} {B W kind caps : Nat}

theorem matchStage (roof : Roof true a.h H) (rep : Rep a B W)
    (ok : matchCheck a.h B W kind caps = true) :
    Stage (raise a H) (waitCut (raise a H) (fun i => matchFile kind caps i)
      (raiseCut a (fun i => capAt caps i) H)) := by
  unfold matchCheck at ok
  split at ok
  · next two =>
      simp only [matchFile,two,ite_true]
      exact twoStage roof rep ok
  next other =>
    split at ok
    · next four =>
        simp only [matchFile,ite_eq_right other,four,ite_true]
        exact multiStage roof rep ok
    next plain =>
      simp only [matchFile,ite_eq_right other,ite_eq_right plain]
      exact finishStage roof rep ((Bool.and_eq_true ..).mp ok).2

def resumeCheck (K h B W kind caps : Nat) :=
  !four h (ghostMask K h B W) &&
    (all6 fun i =>
      !ghostLock K h (B ||| W) i ||
      (!matchFile kind caps i && capAt caps i == h)) &&
    matchCheck h B W kind caps

theorem resume_ok (roof : Roof true a.h H) (rep : Rep a B W) (size : a.h = K+2)
    (bound : ∀ i, a.ht i ≤ K)
    (ok : resumeCheck K a.h B W kind caps = true) : ProjectedWin a K H := by
  simp only [resumeCheck,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨clear,files⟩,tested⟩ := ok
  refine projectedStage size roof.high bound (ghostSafe rep size bound clear)
    (matchStage roof rep tested) ?_
  intro i locked
  have hit := all6_ok files i
  simp only [(ghostLock_ok rep size bound i).mpr locked,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq] at hit
  simp [waitCut,hit.1,raiseCut,hit.2]

end C4EvenTheory.Bits

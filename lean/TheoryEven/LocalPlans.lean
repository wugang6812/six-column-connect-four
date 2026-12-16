import TheoryEven.Book
import TheoryEven.Pairing

/-! ## Shadow -/

/-!
A Black line in the paired completion can be harmless even on a board
with unused space. It suffices for the translated line one row below to
be White. Every stone of this lower line was already present before the
last Black drop, regardless of interleaving or order of exchanges.
-/

namespace C4EvenTheory.Bits

structure Shield (b : Board w) (k : Fin w → Nat) : Prop where
  bounds : Bounds b k
  clear : ¬ Four b false
  prior : ∀ cs off z, Pattern cs off →
    (∀ i, z + off i < b.h ∧ z + off i < k (cs i) ∧
        (capped b k).stone (cs i) (z + off i) = false) →
    0 < z ∧ ∀ i, (capped b k).stone (cs i) (z-1 + off i) = true
  hit : Four (capped b k) true
  urgent : ∀ c, k c < b.h →
    Four (capped b (fun d => if d = c then k c else b.ht d)) true

def covered (B W d : Nat) : Bool :=
  let a := run B d
  (a &&& (run W d <<< 1)) == a

def shadow (h B W : Nat) : Bool :=
  covered B W 1 && covered B W (h+1) && covered B W h && covered B W (h+2)

def shieldCheck (h B W caps : Nat) : Bool :=
  let z := completion h B W caps
  !four h B && planCheck h B W caps && shadow h (B ||| z) (W ||| (z <<< 1))

private theorem runAt (z d k : Nat) :
    (run z d).testBit k = true ↔ ∀ i : Fin 4, z.testBit (k+d*i.val) = true := by
  simp only [run,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨u,v⟩,x,y⟩ i
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact u
    · rwa [show k + d * (1 : Fin 4).val = d+k by change k+d*1=_;omega]
    · rwa [show k + d * (2 : Fin 4).val = d+d+k by change k+d*2=_;omega]
    · rwa [show k + d * (3 : Fin 4).val = d+(d+d+k) by change k+d*3=_;omega]
  · intro a
    refine ⟨⟨a 0,?_⟩,?_,?_⟩
    · rw [show d+k = k+d*(1 : Fin 4).val by change _=k+d*1;omega]; exact a 1
    · rw [show d+d+k = k+d*(2 : Fin 4).val by change _=k+d*2;omega]; exact a 2
    · rw [show d+(d+d+k) = k+d*(3 : Fin 4).val by change _=k+d*3;omega]; exact a 3

private theorem down {B W d k : Nat} (cov : covered B W d = true)
    (occ : ∀ i : Fin 4, B.testBit (k+d*i.val) = true) (j : Fin 4) :
    (W <<< 1).testBit (k+d*j.val) = true := by
  have eq := beq_iff_eq.mp cov
  have used := (runAt B d k).mpr occ
  have both : (run B d &&& (run W d <<< 1)).testBit k = true := by rwa [eq]
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq] at both
  have a := (runAt W d (k-1)).mp both.2.2 j
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  rwa [show k+d*j.val-1 = k-1+d*j.val by omega]

variable {b : Board w} {B W : Nat}

theorem prior_line (p : Mask b false B) (q : Mask b true W)
    (test : shadow b.h B W = true) {cs : Fin 4 → Fin w} {off : Fin 4 → Nat} {r : Nat}
    (pat : Pattern cs off)
    (occ : ∀ i, r + off i < b.h ∧ r + off i < b.ht (cs i) ∧
       b.stone (cs i) (r + off i) = false) :
    0 < r ∧ ∀ i, b.stone (cs i) (r-1+off i) = true := by
  simp only [shadow,Bool.and_eq_true] at test
  have place (d k : Nat) (cov : covered B W d = true)
      (eq : ∀ i : Fin 4, k+d*i.val = ix b.h (cs i) (r+off i)) (j : Fin 4) :
      (W <<< 1).testBit (ix b.h (cs j) (r+off j)) = true := by
    rw [←eq]
    exact down cov (fun i => (p _).mpr ⟨cs i,_,eq i,occ i⟩) j
  have shifted (i : Fin 4) : (W <<< 1).testBit (ix b.h (cs i) (r+off i)) = true := by
    rcases pat with ⟨c,f⟩|⟨c,f|f|f⟩
    · refine place _ (ix b.h (cs 0) r) test.1.1.1 ?_ i
      intro j; simp [ix,c j,f j,Nat.add_assoc]
    · refine place _ (ix b.h (cs 0) r) test.1.1.2 ?_ i
      intro j; unfold ix; rw [c j,f j,Nat.mul_add]; omega
    · refine place _ (ix b.h (cs 0) r) test.2 ?_ i
      intro j; unfold ix; rw [c j,f j,Nat.mul_add,Nat.succ_mul (b.h+1)]; omega
    · refine place _ (ix b.h (cs 0) (r+3)) test.1.2 ?_ i
      intro j; unfold ix; rw [c j,f j,Nat.mul_add,Nat.succ_mul b.h j.val]; omega
  have white (i : Fin 4) : 0 < r+off i ∧ b.stone (cs i) (r+off i-1) = true := by
    have a := shifted i
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨c,y,e,lt,_,mark⟩ := (q _).mp a.2
    have e' : ix b.h (cs i) (r+off i) = ix b.h c (y+1) := by
      rw [show ix b.h c (y+1) = ix b.h c y + 1 by simp [ix,Nat.add_assoc]]
      omega
    obtain ⟨col,row⟩ := unique (Nat.le_of_lt (occ i).1) lt e'
    have ec : cs i = c := Fin.ext col
    exact ⟨by omega,by rw [ec,row];exact mark⟩
  have pos : 0 < r := by
    rcases pat with ⟨_,f⟩|⟨_,f|f|f⟩
    · simpa [f] using (white 0).1
    · simpa [f] using (white 0).1
    · simpa [f] using (white 0).1
    · have a := (white 3).1
      rw [f 3] at a
      change 0 < r+(3-3) at a
      omega
  exact ⟨pos,fun i => by rw [show r-1+off i = r+off i-1 by omega];exact (white i).2⟩

theorem shield_data {b : Board 6} {B W caps : Nat} (p : Rep b B W)
    (ok : shieldCheck b.h B W caps = true) : Shield b (fun i => capAt caps i) := by
  simp only [shieldCheck,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨safe,plan⟩,cov⟩ := ok
  obtain ⟨bd,x,y,hit,stop⟩ := plan_data p plan
  exact ⟨bd,fun h => Bool.eq_false_iff.mp safe ((four_iff p.black).mpr h),
    fun _ _ _ pat line => prior_line x y cov pat line,hit,stop⟩

end C4EvenTheory.Bits

/-! ## FourExchange -/

/-!
A matching of columns may be consumed in any order. While waiting for
first contact, White pairs moves outside the active set. Each child
strategy must remain valid under all those earlier pairs. Its safety
test also guards the instant just before White makes the exchange.

The proof works for any width, active set and contact-dependent choice
of mate. The executable instance below uses two disjoint pairs.
-/

namespace C4EvenTheory.Matching

variable {w H : Nat} {b q : Board w} {k r : Fin w → Nat}

/-- A strategy with room for an arbitrary prefix of local pairs. -/
structure Script (b : Board w) (k : Fin w → Nat) : Prop where
  lo : ∀ c, b.ht c ≤ k c
  clear : ¬ Four b false
  guard : ∀ {a : Board w} {c}, ¬ Four a true →
    Below (play a c false) (capped b k) → ¬ Four (play a c false) false
  resume : ∀ {a : Board w}, Phase b k a → ¬ Four a false → WinFor false a

theorem Script.win (s : Script b k) : WinFor false b :=
  s.resume ⟨Below.refl b, below_capped s.lo, fun _ => rfl⟩ s.clear

/-- A short stop must already give a White line before any other file moves. -/
def Local (b : Board w) (k : Fin w → Nat) (c : Fin w) : Prop :=
  b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2 ∧
    (k c < b.h → Four (capped b (fun d => if d = c then k c else b.ht d)) true)

private theorem Local.raiseTo {c : Fin w} (s : Local b k c)
    (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    Local (raise b H) (raiseCut b k H) c := by
  obtain ⟨lo, hi, even, urgent⟩ := s
  by_cases e : k c = b.h
  · simp only [Local, raiseCut, e, ite_true, raise]
    exact ⟨by omega, Nat.le_refl _, by omega, fun h => (Nat.lt_irrefl _ h).elim⟩
  · simp only [Local, raiseCut, ite_eq_right e]
    exact ⟨lo, Nat.le_trans hi le, even,
      fun _ => growFour le (fun _ => Nat.le_refl _) (urgent (Nat.lt_of_le_of_ne hi e))⟩

private theorem Local.step {c : Fin w} (s : Local b k c)
    (phase : Phase b k q) (live : ¬ Four q true) (free : Free q c) :
    Free (play q c false) c ∧ Phase b k (exchange q c c) := by
  obtain ⟨_, hi, even, urgent⟩ := s
  have upper : q.ht c ≤ k c := phase.high.le c
  have h := phase.low.height
  have par := phase.parity c
  unfold Free at free
  by_cases stop : q.ht c = k c
  · exact (live (phase.stop stop (urgent (by omega)))).elim
  have more : q.ht c + 1 < k c := by omega
  exact ⟨by simp only [Free, play, ite_true]; omega, phase.pair more⟩

private theorem ordinary (steps : ∀ c, Local b k c)
    (clear : ¬ Four b false) (hit : Four (capped b k) true)
    (guard : ∀ {a : Board w} {c}, ¬ Four a true →
      Below (play a c false) (capped b k) → ¬ Four (play a c false) false) :
    Script b k := by
  refine ⟨fun c => (steps c).1, clear, guard, ?_⟩
  intro u start safe
  refine forceWhite (Phase b k) start safe ?_
  intro a s _ live
  constructor
  · apply Classical.byContradiction
    intro full
    have le (c : Fin w) : k c ≤ a.ht c := Nat.le_trans
      (s.low.height ▸ (steps c).2.1) (Nat.le_of_not_lt fun f => full ⟨c, f⟩)
    have sub : Below (capped b k) a :=
      ⟨s.low.height, le, fun c y h =>
        (s.high.agree c y (Nat.lt_of_lt_of_le h (le c))).symm⟩
    exact live (sub.four hit)
  intro c f
  obtain ⟨g, paired⟩ := (steps c).step s live f
  exact ⟨guard live ((below_play ..).trans paired.high), c, g, .inl paired⟩

/-- One row of headroom, measured after the last exchange, suffices. -/
theorem ofShield (plan : Bits.Shield b k) (le : b.h ≤ H) (par : H % 2 = b.h % 2)
    (room : H ≠ b.h → ∀ c, b.ht c < b.h) : Script (raise b H) (raiseCut b k H) := by
  have inc (i : Fin w) : k i ≤ raiseCut b k H i := by
    unfold raiseCut
    split <;> omega
  have steps (c : Fin w) : Local b k c :=
    ⟨(plan.bounds c).1, (plan.bounds c).2.1, (plan.bounds c).2.2, plan.urgent c⟩
  refine ordinary (fun c => (steps c).raiseTo le par) ?_ (growFour le inc plan.hit) ?_
  · rintro ⟨cs, off, z, pat, cells⟩
    apply plan.clear
    exact ⟨cs, off, z, pat, fun i =>
      ⟨Nat.lt_of_lt_of_le (cells i).2.1
        (Nat.le_trans (plan.bounds _).1 (plan.bounds _).2.1), (cells i).2⟩⟩
  intro a c live sub
  rintro ⟨cs, off, z, pat, cells⟩
  have all (i : Fin 4) : z + off i < raiseCut b k H (cs i) ∧
      (capped b k).stone (cs i) (z + off i) = false := by
    obtain ⟨_, ht, mark⟩ := cells i
    exact ⟨Nat.lt_of_lt_of_le ht (sub.le _), (sub.agree _ _ ht).symm.trans mark⟩
  by_cases low : ∀ i, z + off i < b.h
  · have base (i : Fin 4) : z + off i < b.h ∧ z + off i < k (cs i) ∧
        (capped b k).stone (cs i) (z + off i) = false := by
      refine ⟨low i, ?_, (all i).2⟩
      by_cases eq : k (cs i) = b.h
      · rw [eq];exact low i
      · simpa only [raiseCut, ite_eq_right eq] using (all i).1
    obtain ⟨pos,below⟩ := plan.prior _ _ _ pat base
    apply live
    refine ⟨cs,off,z-1,pat,fun i => ?_⟩
    obtain ⟨lim,ht,_⟩ := cells i
    simp only [play] at lim ht
    have used : z-1+off i < a.ht (cs i) := by split at ht <;> omega
    exact ⟨by omega,used,(((below_play ..).trans sub).agree _ _ used).trans (below i)⟩
  have diff : H ≠ b.h := fun e => low fun i =>
    Nat.lt_of_lt_of_eq (cells i).1 (sub.height.trans e)
  have hi := high_rows (room diff) (fun j => (plan.bounds j).2) pat all low
  apply live
  refine ⟨cs, off, z - 1, pat, fun i => ?_⟩
  have lo := room diff (cs i)
  obtain ⟨lim, ht, _⟩ := cells i
  simp only [play] at lim ht
  have used : z - 1 + off i < a.ht (cs i) := by split at ht <;> omega
  have below : Below a (capped (raise b H) (raiseCut b k H)) := (below_play ..).trans sub
  refine ⟨by omega, used, (below.agree _ _ used).trans ?_⟩
  have ink := (all i).2
  simp [capped, show ¬ z + off i < b.ht (cs i) by omega] at ink
  change (capped b k).stone (cs i) (z - 1 + off i) = true
  simp only [capped, ite_eq_right (show ¬ z - 1 + off i < b.ht (cs i) by omega)]
  exact decide_eq_true (by omega)

/-- A contact activates a new script, preserving the other files' stops. -/
def Contact (b : Board w) (A : Fin w → Bool) (k : Fin w → Nat) (i : Fin w) : Prop :=
  ∃ j, A j = true ∧ i ≠ j ∧ Free b i ∧ Free b j ∧
    ∃ r, Script (exchange b i j) r ∧ ∀ c, c ≠ i → c ≠ j → k c ≤ r c

def waitCut (b : Board w) (A : Fin w → Bool) (k : Fin w → Nat) (c : Fin w) :=
  if A c then b.ht c else k c

/-- Compose one more contact in front of a family of checked scripts. -/
theorem compose (A : Fin w → Bool) (k : Fin w → Nat)
    (some : ∃ i, A i = true)
    (fixed : ∀ c, A c = false → Local b k c)
    (next : ∀ i, A i = true → Contact b A (waitCut b A k) i) :
    Script b (waitCut b A k) := by
  let K := waitCut b A k
  have lo (c : Fin w) : b.ht c ≤ K c := by
    cases e : A c
    · simpa only [K, waitCut, e, Bool.false_eq_true, ite_false] using (fixed c e).1
    · simp [K,waitCut,e]
  have same {a : Board w} (s : Phase b K a) (i : Fin w) (e : A i = true) :
      a.ht i = b.ht i :=
    Nat.le_antisymm (by simpa only [K, waitCut, capped, e, ite_true] using s.high.le i)
      (s.low.le i)
  obtain ⟨u, eu⟩ := some
  obtain ⟨v, ev, ne, fu, _, r, child, fit⟩ := next u eu
  have full : Phase b K (capped b K) := by
    refine ⟨below_capped lo, Below.refl _, fun i => ?_⟩
    cases e : A i
    · simpa only [K, waitCut, e, Bool.false_eq_true, ite_false, capped] using (fixed i e).2.2.1
    · simp [K,waitCut,e,capped]
  have enter := full.exchange ne (same full u eu) (same full v ev) fit child.lo
  have sub : Below (capped b K) (capped (exchange b u v) r) :=
    (below_play ..).trans ((below_play ..).trans enter.high)
  have clear : ¬ Four b false := fun win =>
    child.clear (((below_play ..).trans (below_play ..)).four win)
  refine ⟨lo,clear, fun live h => child.guard live (h.trans sub), ?_⟩
  intro a start safe
  refine forceWhite (Phase b K) start safe ?_
  intro q s _ live
  have h := s.low.height
  refine ⟨⟨u, by simpa only [Free, same s u eu, ← h] using fu⟩, fun c f => ?_⟩
  cases e : A c
  · have stop : Local b K c := by
      simpa only [Local,K,waitCut,e,Bool.false_eq_true,ite_false] using fixed c e
    obtain ⟨g, paired⟩ := stop.step s live f
    exact ⟨child.guard live ((below_play ..).trans (paired.high.trans sub)), c, g, .inl paired⟩
  · obtain ⟨j, ej, ne', _, fj, t, post, fit'⟩ := next c e
    have back := s.exchange ne' (same s c e) (same s j ej) fit' post.lo
    have guard := post.guard live ((below_play ..).trans back.high)
    exact ⟨guard, j, by simpa only [Free, play, ite_eq_right (Ne.symm ne'), same s j ej, ← h]
      using fj, .inr (post.resume back (whiteClear guard))⟩

end C4EvenTheory.Matching

namespace C4EvenTheory.Bits
open Matching Book

variable {b : Board 6} {B W caps H : Nat} {tall : Bool}

private def active2 (caps c : Nat) : Bool :=
  c == leftFile caps || c == rightFile caps

private structure Layer (b : Board 6) (caps H : Nat) : Prop where
  plan : Script (raise b H) (waitCut (raise b H) (fun c => active2 caps c)
    (raiseCut b (fun c => capAt caps c) H))
  fixed : ∀ c : Fin 6, active2 caps c = false → Local b (fun d => capAt caps d) c

private theorem two (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : crossBy shieldCheck b.h B W caps = true)
    (space : (!tall || roomAfter b.h B W caps) = true) : Layer b caps H := by
  obtain ⟨i, j, ei, ej, ne, fi, fj, passive, left, right⟩ :=
    crossBy_data (F := Shield) (test := shieldCheck)
      (fun q e => shield_data q e) (fun a => a.bounds) p ok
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
    (fun c f => (fixed c f).raiseTo roof.high roof.parity) ?_, fixed⟩
  intro d active
  rcases (eq d).mp active with rfl|rfl
  · refine ⟨j, aj, ne, hi, hj, _, ofShield left roof.high roof.parity room, ?_⟩
    intro c ci cj
    have no : A c = false := Bool.eq_false_iff.mpr fun a => ((eq c).mp a).elim ci cj
    simp only [waitCut,no,Bool.false_eq_true,ite_false]
    exact Nat.le_refl _
  · refine ⟨i, ai, Ne.symm ne, hj, hi, _, ofShield right roof.high roof.parity room', ?_⟩
    intro c cj ci
    have no : A c = false := Bool.eq_false_iff.mpr fun a => ((eq c).mp a).elim ci cj
    have cmp : capAt caps c ≤ capAt (caps >>> 24) c := (passive c ci cj).2.2.2.2.1
    have hi' : capAt (caps >>> 24) c ≤ b.h := (right.bounds c).2.1
    have := roof.high
    simp only [waitCut,no,Bool.false_eq_true,ite_false,raiseCut,k,exchange,play]
    by_cases u : capAt caps c = b.h <;> by_cases v : capAt (caps >>> 24) c = b.h <;>
      simp only [u,v,raise,ite_true,ite_false] <;> omega

def twoCheck (tall : Bool) (h B W caps : Nat) :=
  crossBy shieldCheck h B W caps && (!tall || roomAfter h B W caps)

theorem two_sound (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : twoCheck tall b.h B W caps = true) : WinFor false (raise b H) := by
  obtain ⟨test,space⟩ := (Bool.and_eq_true ..).mp ok
  exact (two roof p test space).plan.win

/-- The last four 3-bit fields of the payload give the two pairs. -/
private def third (caps : Nat) := (caps >>> 54) % 8
private def fourth (caps : Nat) := (caps >>> 57) % 8
private def active4 (caps c : Nat) : Bool :=
  c == leftFile caps || c == rightFile caps || c == third caps || c == fourth caps

private def waiting (h B W caps next c : Nat) : Bool :=
  active4 caps c || (!active2 next c && capAt caps c == capAt next c &&
    (capAt caps c == h || four h (W ||| (extraB h (B ||| W) caps c <<< 1))))

private def firstCheck (tall : Bool) (h B W caps i j next : Nat) : Bool :=
  let x := landing h (B ||| W) i
  let y := landing h (B ||| W) j
  decide (i < 6) && decide (j < 6) && active4 caps i && active4 caps j &&
    i != j && x != 0 && y != 0 &&
    crossBy shieldCheck h (B ||| x) (W ||| y) next &&
    (!tall || roomAfter h (B ||| x) (W ||| y) next) &&
    eachFile (waiting h B W caps next) 6

private theorem first_sound {a d next : Nat} (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : firstCheck tall b.h B W caps a d next = true) :
    let A := fun c : Fin 6 => active4 caps c
    let k := fun c : Fin 6 => capAt caps c
    (∀ c : Fin 6, A c = false → Local b k c) ∧
      ∃ i : Fin 6, i.val = a ∧ A i = true ∧
        Contact (raise b H) A (waitCut (raise b H) A (raiseCut b k H)) i := by
  simp only [firstCheck,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨li,lj⟩,ai⟩,aj⟩,distinct⟩,x⟩,y⟩,post⟩,space⟩,files⟩ := ok
  let i : Fin 6 := ⟨a,li⟩
  let j : Fin 6 := ⟨d,lj⟩
  have ne : i ≠ j := fun h => distinct (congrArg Fin.val h)
  have fi := (p.legal i).mp x
  have fj := (p.legal j).mp y
  have u := p.exchange_mask i j ne fi fj
  have layer := two (b := exchange b i j) roof u post space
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
    firstCheck tall h B W caps i j (pack2 a b u v) &&
    firstCheck tall h B W caps j i (pack2 c d u v) &&
    firstCheck tall h B W caps u v (pack2 a c i j) &&
    firstCheck tall h B W caps v u (pack2 b d i j)

abbrev fourCrossCheck := multiCheck false
abbrev fourCrossTallCheck := multiCheck true

theorem multi_sound (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : multiCheck tall b.h B W caps = true) : WinFor false (raise b H) := by
  simp only [multiCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,a⟩,d⟩,u⟩,v⟩ := ok
  obtain ⟨fixed,i,ei,act,ci⟩ := first_sound roof p a
  obtain ⟨j,ej,_,cj⟩ := (first_sound roof p d).2
  obtain ⟨s,es,_,cs⟩ := (first_sound roof p u).2
  obtain ⟨t,et,_,ct⟩ := (first_sound roof p v).2
  apply Script.win
  refine compose (fun c : Fin 6 => active4 caps c) (raiseCut b (fun c => capAt caps c) H)
    ⟨i,act⟩ (fun c f => (fixed c f).raiseTo roof.high roof.parity) ?_
  intro m active
  simp only [active4,Bool.or_eq_true,beq_iff_eq,←ei,←ej,←es,←et,←Fin.ext_iff] at active
  rcases active with ((rfl|rfl)|rfl)|rfl
  · exact ci
  · exact cj
  · exact cs
  · exact ct

theorem fourCross_sound (p : Rep b B W) (ok : fourCrossCheck b.h B W caps = true) :
    WinFor false b :=
  multi_sound (H := b.h) (tall := false) ⟨Nat.le_refl _,rfl,fun _ => rfl⟩ p ok

theorem fourCross_lift (p : Rep b B W) (ok : fourCrossTallCheck b.h B W caps = true)
    (le : b.h ≤ H) (parity : H % 2 = b.h % 2) : WinFor false (raise b H) :=
  multi_sound (tall := true) ⟨le,parity,fun e => by contradiction⟩ p ok

/-- Two independent exchanges from the 03 search. The first example
    uses the roof, the second is valid with arbitrary extra row pairs. -/
theorem matching_examples :
    fourCrossCheck 8 68989266475 677991508 635153131961346184 = true ∧
    fourCrossTallCheck 8 68987912705 35322482130944 461769064613184648 = true := by
  decide +kernel

end C4EvenTheory.Bits

/-! ## LineTest -/

/-!
A small reference checker for tactical and timing leaves. Four directions are
enumerated once, with all possible starting columns. No assumption about a
witness generator appears in the soundness theorems.
-/
namespace C4EvenTheory.LineTest
open Bits

abbrev Col := Fin 6
abbrev Idx := Fin 4

structure Ray where
  cs : Idx → Col
  off : Idx → Nat

def v (c : Col) : Ray := ⟨fun _ => c, Fin.val⟩
def side (c : Fin 3) (o : Idx → Nat) : Ray :=
  ⟨fun i => ⟨c.val + i.val,by omega⟩,o⟩
def rays : List Ray :=
  (List.finRange 6).map v ++
  (List.finRange 3).map (fun c => side c (fun _ => 0)) ++
  (List.finRange 3).map (fun c => side c Fin.val) ++
  (List.finRange 3).map (fun c => side c (fun i => 3 - i.val))

private theorem rayEq {a b : Idx → Col} {f g : Idx → Nat} (e : a = b) (d : f = g) :
    Ray.mk a f = Ray.mk b g := by rw [e,d]

theorem covers (cs : Idx → Col) (o : Idx → Nat) :
    (⟨cs,o⟩ : Ray) ∈ rays ↔ Pattern cs o := by
  simp only [rays,List.mem_append,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro (((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩)
    · cases e
      exact .inl ⟨fun _ => rfl,fun _ => rfl⟩
    · cases e
      exact .inr ⟨fun _ => rfl,.inl fun _ => rfl⟩
    · cases e
      exact .inr ⟨fun _ => rfl,.inr (.inl fun _ => rfl)⟩
    · cases e
      exact .inr ⟨fun _ => rfl,.inr (.inr fun _ => rfl)⟩
  · rintro (⟨a,t⟩|⟨a,t⟩)
    · exact .inl (.inl (.inl ⟨cs 0,rayEq
        (funext fun i => (a i).symm) (funext fun i => (t i).symm)⟩))
    have endCol := a 3
    change (cs 3).val = (cs 0).val + 3 at endCol
    let c : Fin 3 := ⟨(cs 0).val,by omega⟩
    have eq (f : Idx → Nat) (p : ∀ i, o i = f i) : side c f = ⟨cs,o⟩ :=
      rayEq (funext fun i => Fin.ext (a i).symm) (funext fun i => (p i).symm)
    rcases t with t|t|t
    · exact .inl (.inl (.inr ⟨c,eq _ t⟩))
    · exact .inl (.inr ⟨c,eq _ t⟩)
    · exact .inr ⟨c,eq _ t⟩

abbrev Grid := Col → Nat → Bool

def existsLine (h : Nat) (f : Grid) : Bool :=
  rays.any fun l => (List.range h).any fun z =>
    (List.finRange 4).all fun i => decide (z + l.off i < h) && f (l.cs i) (z + l.off i)

theorem exists_iff {h : Nat} {f : Grid} :
    existsLine h f = true ↔ ∃ cs o z, Pattern cs o ∧
      ∀ i, z + o i < h ∧ f (cs i) (z + o i) = true := by
  simp only [existsLine,List.any_eq_true,List.mem_range,List.all_eq_true,
    List.mem_finRange,forall_const,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cs,o⟩,e,z,_,k⟩
    exact ⟨cs,o,z,(covers cs o).mp e,k⟩
  · rintro ⟨cs,o,z,p,k⟩
    exact ⟨⟨cs,o⟩,(covers cs o).mpr p,z,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (k 0).1,k⟩

def ink (b : Board 6) (x : Bool) : Grid :=
  fun c y => decide (y < b.ht c) && b.stone c y == x

def hit (b : Board 6) (x : Bool) := existsLine b.h (ink b x)

theorem hit_iff {b : Board 6} {x : Bool} : hit b x = true ↔ Four b x := by
  simp only [hit,exists_iff,ink,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Four]

/-- The four cells of a possible Black line imply lower bounds on stack
    lengths before the last attack. White can use exactly these supports. -/
def supports (b : Board 6) (l : Ray) (z : Nat) (last : Idx) : Grid := fun c y =>
  decide (y < b.ht c) || (List.finRange 4).any fun i =>
    let r := z + l.off i
    (l.cs i == c) && decide (b.ht c ≤ r) &&
      decide (y < if c = l.cs last ∧ r = z + l.off last then r else r + 2)

def timed (b : Board 6) (k : Col → Nat) : Bool :=
  let p := capped b k
  rays.all fun l => (List.range b.h).all fun z =>
    if (List.finRange 4).all (fun i =>
        decide (z + l.off i < b.h) && ink p false (l.cs i) (z+l.off i)) then
      (List.finRange 4).all fun j =>
        decide (z + l.off j < b.ht (l.cs j)) ||
        existsLine b.h (fun c y => supports b l z j c y && p.stone c y)
    else true

theorem timed_ok {b : Board 6} {k : Col → Nat} (test : timed b k = true) :
    Timing b k := by
  intro cs o z pat black last fresh t lo needs
  have lim : z < b.h := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (black 0).1
  let l : Ray := ⟨cs,o⟩
  have line : (List.finRange 4).all (fun i =>
      decide (z + l.off i < b.h) && ink (capped b k) false (l.cs i) (z+l.off i)) = true := by
    simp only [List.all_eq_true,ink,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact fun i _ => black i
  have a := List.all_eq_true.mp (List.all_eq_true.mp test l
    ((covers _ _).mpr pat)) z (List.mem_range.mpr lim)
  rw [ite_eq_left line] at a
  have check := List.all_eq_true.mp a last (List.mem_finRange _)
  have e := (Bool.or_eq_true ..).mp check
  have delay : ¬ decide (z + l.off last < b.ht (l.cs last)) = true :=
    fun d => (Nat.not_lt.mpr fresh) (of_decide_eq_true d)
  obtain ⟨ds,f,r,p,cells⟩ := exists_iff.mp (e.resolve_left delay)
  refine ⟨ds,f,r,p,fun i => ?_⟩
  obtain ⟨high,cell⟩ := cells i
  obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp cell
  refine ⟨high,?_,v⟩
  simp only [supports,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at u
  rcases u with old|⟨j,_,⟨eq,ge⟩,before⟩
  · exact Nat.lt_of_lt_of_le old (lo _)
  · have need := needs j
    change cs j = ds i at eq
    simp only [eq] at need
    exact Nat.lt_of_lt_of_le before (need.resolve_left (Nat.not_lt.mpr ge))

/-- Decode the bitboard only for these uncommon leaf types. -/
def decode (h B W : Nat) : Board 6 :=
  ⟨h,fun c => Nat.log2 ((((B ||| W) >>> ((h+1)*c.val)) % 2^h) + 1),
    fun c y => W.testBit (ix h c y)⟩

theorem decode_ht {b : Board 6} {B W : Nat} (p : Rep b B W) (c : Col) :
    (decode b.h B W).ht c = b.ht c := by
  have a : ((B ||| W) >>> ((b.h+1)*c.val)) % 2^b.h = 2^(b.ht c) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or,
        Nat.testBit_two_pow_sub_one]
    by_cases small : y < b.h
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      change (_ ∧ (B.testBit (ix b.h c y) = true ∨ W.testBit (ix b.h c y) = true)) ↔ _
      rw [p.black.cell c (Nat.le_of_lt small), p.white.cell c (Nat.le_of_lt small)]
      cases b.stone c y <;> simp [small]
    · have := p.bound c
      simp [small, show ¬ y < b.ht c by omega]
  simp only [decode,a,Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.log2_two_pow]

theorem decode_equiv {b : Board 6} {B W H : Nat} (p : Rep b B W) :
    WinFor false (raise (decode b.h B W) H) ↔ WinFor false (raise b H) := by
  rw [win_iff,win_iff]
  have eq : toSW (raise (decode b.h B W) H) = toSW (raise b H) := by
    refine PairLeaf180.SW.Pos.ext rfl ?_
    apply funext
    intro c
    apply PairLeaf180.SW.Axis.ext
    · simp only [toSW,raise,decode_ht p]
    · apply funext
      intro y
      cases y with
      | zero => rfl
      | succ y =>
        simp only [toSW,raise,decode_ht p]
        change (if y < b.ht c then PairLeaf180.SW.Cell.stone ((decode b.h B W).stone c y) else PairLeaf180.SW.Cell.air) =
          (if y < b.ht c then PairLeaf180.SW.Cell.stone (b.stone c y) else PairLeaf180.SW.Cell.air)
        by_cases ylt : y < b.ht c
        · have lt := Nat.lt_of_lt_of_le ylt (p.bound c)
          have e : (decode b.h B W).stone c y = b.stone c y :=
            Bool.eq_iff_iff.mpr (by
              change W.testBit (ix b.h c y) = true ↔ _
              rw [p.white.cell c (Nat.le_of_lt lt)]
              simp only [lt,ylt,true_and])
          rw [e]
        · rw [ite_eq_right ylt,ite_eq_right ylt]
  rw [eq]

end C4EvenTheory.LineTest

/-! ## Selective -/

/-!
Lock only a chosen subset of files. Their local replies may interleave
arbitrarily until the first attack outside the subset. For each such
attack, check one answer and a script from the unextended base. The
script must accept the full paired extension of every lock.
-/

namespace C4EvenTheory.Selective
open Matching
variable {w : Nat} {b q : Board w} {L : Fin w → Bool}

/-- The script after an unlocked attack allows all the earlier local pairs. -/
def Exit (b : Board w) (L : Fin w → Bool) (i : Fin w) : Prop :=
  Free b i ∧ ∃ j, L j = false ∧ Free (play b i false) j ∧
    ∃ r, Script (exchange b i j) r ∧ ∀ c, L c = true → r c = b.h

private theorem after {i j : Fin w} {r : Fin w → Nat}
    (ei : L i = false) (ej : L j = false)
    (child : Script (exchange b i j) r) (fit : ∀ c, L c = true → r c = b.h)
    (s : PassiveCover b L q) :
    Phase (exchange b i j) r (exchange q i j) := by
  refine ((s.active ei false).active ej true).extend ?_
  intro c
  cases e : L c
  · simpa only [exchange,lockLimit,e,Bool.false_eq_true,ite_false] using child.lo c
  · simp only [lockLimit,e,ite_true,fit c e,play,Nat.le_refl]

/-- Prefix a family of scripts with arbitrarily many selective local pairs.
    Only a nonempty active set is required. The answer may stay in the
    attacked column. -/
theorem plan (ok : LockOK b L) (some : ∃ i, L i = false)
    (good : ∀ i, L i = false → Exit b L i) : Script b (lockLimit b L) := by
  obtain ⟨u, eu⟩ := some
  obtain ⟨fu,v,ev,_,r,child,fit⟩ := good u eu
  have lo : ∀ i, b.ht i ≤ lockLimit b L i := ok.start.high.le
  have full : PassiveCover b L (capped b (lockLimit b L)) := by
    refine ⟨below_capped lo,Below.refl _,fun c => ?_⟩
    cases e : L c
    · simp [capped,lockLimit,e]
    · simpa only [capped,lockLimit,e,ite_true] using ((ok c).2 e).symm
  have sub : Below (capped b (lockLimit b L)) (capped (exchange b u v) r) :=
    (below_play ..).trans ((below_play ..).trans (after eu ev child fit full).high)
  have clear : ¬ Four b false := fun bad =>
    child.clear (((below_play ..).trans (below_play ..)).four bad)
  refine ⟨lo, clear, fun live s => child.guard live (s.trans sub), ?_⟩
  intro a start safe
  refine forceWhite (PassiveCover b L) start safe ?_
  intro q s _ live
  refine ⟨⟨u,(s.legal eu).mpr fu⟩,fun i f => ?_⟩
  cases e : L i
  · obtain ⟨_,j,ej,g,_,post,fits⟩ := good i e
    have back := after e ej post fits s
    have guard := post.guard live ((below_play ..).trans back.high)
    exact ⟨guard,j,((s.active e false).legal ej).mpr g,
      .inr (post.resume back (whiteClear guard))⟩
  · obtain ⟨g,paired⟩ := s.locked ok e f
    exact ⟨child.guard live ((below_play ..).trans (paired.high.trans sub)),i,g,.inl paired⟩

end C4EvenTheory.Selective

namespace C4EvenTheory.Bits
open Selective Matching Book LineTest

/-- Bits 0–5 select the locks. Each unlocked file has a 27-bit slot
    consisting of a 3-bit reply and six 4-bit post-reply caps. -/
private def locked (payload c : Nat) : Bool := payload.testBit c
private def optionAt (payload c : Nat) := payload >>> (6+27*c)

private def route (tall : Bool) (h B W payload c : Nat) : Bool :=
  if locked payload c then
    decide ((decode h B W).ht ⟨c%6,by omega⟩ % 2 = h % 2)
  else
    let a := optionAt payload c
    let d := a % 8
    let caps := a >>> 3
    let x := landing h (B ||| W) c
    let p := B ||| x
    let y := landing h (p ||| W) d
    let v := W ||| y
    x != 0 && decide (d < 6) && !locked payload d && y != 0 &&
      shieldCheck h p v caps &&
      all6 (fun j => !locked payload j || capAt caps j == h) &&
      (!tall || all6 (fun j => landing h (p ||| v) j != 0))

def selectiveCheck (tall : Bool) (h B W payload : Nat) : Bool :=
  (List.finRange 6).any (fun i => !locked payload i) &&
    all6 (route tall h B W payload)

theorem selective_sound {b : Board 6} {B W H payload : Nat} {tall : Bool}
    (roof : Roof tall b.h H) (rep : Rep b B W)
    (ok : selectiveCheck tall b.h B W payload = true) : WinFor false (raise b H) := by
  let L := fun c : Fin 6 => locked payload c
  obtain ⟨act,all⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨u,_,openU⟩ := List.any_eq_true.mp act
  have locks : LockOK (raise b H) L := by
    intro c
    refine ⟨Nat.le_trans (rep.bound c) roof.high, fun e => ?_⟩
    have checked := all6_ok all c
    change locked payload c = true at e
    have eq : (⟨c.val%6, by omega⟩ : Fin 6) = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    simp only [route,e,ite_true,decide_eq_true_eq,eq,decode_ht rep] at checked
    exact checked.trans roof.parity.symm
  apply Script.win
  refine plan locks ⟨u,(Bool.not_eq_true' _).mp openU⟩ ?_
  intro c e
  have checked := all6_ok all c
  change locked payload c = false at e
  simp only [route,e,Bool.false_eq_true,ite_false,Bool.and_eq_true,bne_iff_ne,
    decide_eq_true_eq,Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨⟨⟨⟨x,dl⟩,unlocked⟩,y⟩,oplOK⟩,agree⟩,space⟩ := checked
  let d : Fin 6 := ⟨optionAt payload c % 8,dl⟩
  let caps := optionAt payload c >>> 3
  have f := (rep.legal c).mp x
  let P := B ||| landing b.h (B ||| W) c
  have p : Rep (play b c false) P W := rep.drop c f false
  have g := (p.legal d).mp y
  let V := W ||| landing b.h (P ||| W) d
  have v : Rep (exchange b c d) P V := p.drop d g true
  have oplPlan := shield_data (caps := caps) v oplOK
  have room (diff : H ≠ b.h) (i : Fin 6) : (exchange b c d).ht i < b.h := by
    rcases (Bool.or_eq_true ..).mp space with fixed | free
    · exact (diff (roof.fixed ((Bool.not_eq_true' _).mp fixed))).elim
    · exact (v.legal i).mp (bne_iff_ne.mp (all6_ok free i))
  refine ⟨Nat.lt_of_lt_of_le f roof.high, d, unlocked, Nat.lt_of_lt_of_le g roof.high, _,
    ofShield oplPlan roof.high roof.parity room, ?_⟩
  intro i l
  have lim := all6_ok agree i
  change locked payload i = true at l
  simp only [l,Bool.not_true,Bool.false_or,beq_iff_eq] at lim
  exact ite_eq_left lim

/-- A lifted example with locks 0, 3, 4. An attack on 1 is paired
    locally, while attacks on 2 and 5 receive cross-column replies. -/
theorem selective_example :
    selectiveCheck true 8 2406255690243 1925086445568
      82621768852280022942253803755211392748829087367193 = true := by
  decide +kernel

end C4EvenTheory.Bits

/-! ## Tactical -/

/-! Boolean leaves for a finite or parity-uniform book. -/
namespace C4EvenTheory.LineTest
open Bits Book

variable {b : Board 6} {s m : Col} {r v' g h H caps : Nat} {tall : Bool}

def target (b : Board 6) (s : Col) (r : Nat) : Bool :=
  existsLine b.h (fun c y => ((c == s) && (y == r)) || ink b true c y)

theorem shot (ok : target b s r = true) : StackWin.Threat b s r := by
  simpa only [target,exists_iff,ink,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,StackWin.Threat] using ok

theorem fixed (ok : target b s r = true) : Target b s r := by
  obtain ⟨cs,o,z,p,f⟩ := shot ok
  exact targetOfLine cs o z p (fun i => (f i).1) (fun i => (f i).2)

def room (b : Board 6) (n : Nat) :=
  (List.finRange 6).all fun c => decide (b.ht c + n ≤ b.h)

theorem room_ok {n} (ok : room b n = true) (c : Col) : b.ht c + n ≤ b.h :=
  of_decide_eq_true (List.all_eq_true.mp ok c (List.mem_finRange _))

def fast (tall : Bool) (b : Board 6) (s : Col) (g : Nat) :=
  let r := b.ht s + g
  decide (r + 1 < b.h) && (!tall || room b (g+1)) &&
    target b s r && target b s (r+1) && !hit (StackWin.dark b (g+1)) false

theorem fast_ok (roof : Roof tall b.h H) (ok : fast tall b s g = true) :
    Ceiling.Within (2*g+2) false (raise b H) := by
  simp only [fast,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨r,clearance⟩,lo⟩,hi⟩,safe⟩ := ok
  have high := roof.high
  have pass {y} (e : target b s y = true) : StackWin.Threat (raise b H) s y := by
    obtain ⟨cs,o,z,p,f⟩ := shot e
    exact ⟨cs,o,z,p,fun i => ⟨Nat.lt_of_lt_of_le (f i).1 high,(f i).2⟩⟩
  refine StackWin.force (Nat.lt_of_lt_of_le r high) ?_ (pass lo) (pass hi)
  rintro ⟨cs,o,z,p,cells⟩
  apply Bool.eq_false_iff.mp safe
  refine hit_iff.mpr ⟨cs,o,z,p,fun i => ⟨?_,(cells i).2⟩⟩
  rcases (Bool.or_eq_true ..).mp clearance with eq|all
  · have ht := (cells i).1
    change z + o i < H at ht
    rw [roof.fixed ((Bool.not_eq_true' _).mp eq)] at ht
    exact ht
  · exact Nat.lt_of_lt_of_le (cells i).2.1 (room_ok all _)

def ltTest (tall : Bool) (b : Board 6) (caps : Nat) :=
  let k := fun c : Col => capAt caps c
  (!tall || room b 1) && !hit b false &&
    ((List.finRange 6).all fun i =>
      decide (b.ht i ≤ k i ∧ k i ≤ b.h ∧ k i % 2 = b.ht i % 2) &&
      ((k i == b.h) || hit (capped b (fun c => if c = i then k i else b.ht c)) true)) &&
    timed b k && hit (capped b k) true

theorem lt_ok (roof : Roof tall b.h H) (ok : ltTest tall b caps = true) :
    WinFor false (raise b H) := by
  simp only [ltTest,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨air,clear⟩,file⟩,time⟩,win⟩ := ok
  let k := fun c : Col => capAt caps c
  have safe : ¬Four b false := fun h => Bool.eq_false_iff.mp clear (hit_iff.mpr h)
  have bounds := fun i => (file i (List.mem_finRange _)).1
  have urgent (i : Col) (lt : k i < b.h) :
      Four (capped b (fun c => if c = i then k i else b.ht c)) true :=
    hit_iff.mp ((file i (List.mem_finRange _)).2.resolve_left (Nat.ne_of_lt lt))
  rcases air with f|a
  · rw [roof.fixed f]
    exact oplLT b k bounds safe (timed_ok time) (hit_iff.mp win) urgent
  · exact oplLTLift b k bounds safe (timed_ok time) (hit_iff.mp win) urgent H
      (room_ok a) roof.high roof.parity

def changeTest (tall : Bool) (b : Board 6) (m s : Col) (r v : Nat) : Bool :=
  decide (m ≠ s ∧ b.ht m % 2 ≠ b.h % 2 ∧ b.ht s ≤ r ∧ r < b.h ∧
    b.ht s ≤ v ∧ v < b.h ∧ (r+1 = v ∨ v+1 = r) ∧ r % 2 ≠ b.ht s % 2) &&
  room b 0 && (!tall || room b 4) &&
  ((List.finRange 6).all fun i => decide (i = m ∨ i = s ∨ b.ht i % 2 = b.h % 2)) &&
  target b s r && target b s v && !hit b false && timed b (stopAt b s r) &&
  ((List.range (r+1)).all fun u =>
    if b.ht s ≤ u ∧ u < v ∧ u % 2 = b.ht s % 2 then
      timed (collected b m s u) (stopAt b s v)
    else true)

theorem change_ok (roof : Roof tall b.h H) (ok : changeTest tall b m s r v' = true) :
    WinFor false (raise b H) := by
  simp only [changeTest,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,bound⟩,air⟩,other⟩,first⟩,second⟩,safe⟩,before⟩,after⟩ := ok
  obtain ⟨ne,odd,lo,hi,lo',hi',adj,par⟩ := a
  have plan : StackPlan b m s r v' := by
    refine ⟨ne,room_ok bound,odd,?_,⟨lo,hi,fixed first⟩,⟨lo',hi',fixed second⟩,
      fun e => Bool.eq_false_iff.mp safe (hit_iff.mpr e),timed_ok before,?_⟩
    · intro i x y
      exact ((other i (List.mem_finRange _)).resolve_left x).resolve_left y
    · intro u low high stop same
      have a := after u (List.mem_range.mpr (by omega))
      rw [ite_eq_left (show b.ht s ≤ u ∧ u < v' ∧ u % 2 = b.ht s % 2 from ⟨low,stop,same⟩)] at a
      exact timed_ok a
  rcases air with f|a
  · rw [roof.fixed f]
    exact plan.sound adj par
  · exact (plan.lift (room_ok a) roof.high roof.parity).sound adj par

end C4EvenTheory.LineTest

/-! ## AirBook -/

/-!
Each uniform row is local to one lower bound on the height. When a
column fills, the proof can branch on the actual height, keeping one
finite game and one game with a higher lower bound. No ceiling or
colour data are discarded during this transition.
-/
namespace C4EvenTheory.Book.Air
open Bits LineTest

def col (n : Nat) : Fin 6 := ⟨n % 6,Nat.mod_lt _ (by decide)⟩

/-- In a regular row, field c gives the reply file and its proof link.
    A zero link ends with a checked four. -/
def turn (P : Program) (i h B W args : Nat) (tall : Bool) (c : Nat) :=
  let x := landing h (B ||| W) c
  if x == 0 then !tall else
  let p := B ||| x
  let field := (args >>> (24*c)) % 16777216
  let d := field % 8
  let j := field >>> 3
  let y := landing h (p ||| W) d
  let q := W ||| y
  decide (d < 6) && (y != 0) &&
    (if j == 0 then !four h p && four h q else linked P i (j-1) h tall p q)

variable {P : Program} {i h H B W a : Nat} {tall : Bool} {b : Board 6}

private theorem adjust {x : Bool} (p : Rep b B W) (hi : b.h ≤ H) :
    Four (raise b H) x ↔ Four b x := by
  constructor
  · rintro ⟨cs,o,k,pat,f⟩
    exact ⟨cs,o,k,pat,fun j => ⟨Nat.lt_of_lt_of_le (f j).2.1 (p.bound _),(f j).2⟩⟩
  · rintro ⟨cs,o,k,pat,f⟩
    exact ⟨cs,o,k,pat,fun j => ⟨Nat.lt_of_lt_of_le (f j).1 hi,(f j).2⟩⟩

theorem turn_ok (prior : Earlier P i) (roof : Roof tall b.h H)
    (p : Rep b B W) (c : Fin 6) (ok : turn P i b.h B W a tall c = true)
    (l : Free (raise b H) c) : WinFor true (play (raise b H) c false) := by
  simp only [turn,beq_iff_eq] at ok
  split at ok
  next e =>
    have ne : ¬ Free b c := fun f => (p.legal c).mpr f e
    have eq := roof.fixed ((Bool.not_eq_true' _).mp ok)
    exact (ne (show b.ht c < b.h by rw [← eq]; exact l)).elim
  next ne =>
    have lc := (p.legal c).mp ne
    let u := play b c false
    let X := B ||| landing b.h (B ||| W) c
    have pu : Rep u X W := p.drop c lc false
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    obtain ⟨⟨dlt,free⟩,endOK⟩ := ok
    let d : Fin 6 := ⟨_,dlt⟩
    have ld := (pu.legal d).mp free
    let v := play u d true
    let Y := W ||| landing b.h (X ||| W) d
    have pv : Rep v X Y := pu.drop d ld true
    refine respond d (Nat.lt_of_lt_of_le ld roof.high) ?_
    split at endOK
    · obtain ⟨clear,win⟩ := (Bool.and_eq_true ..).mp endOK
      apply WinFor.terminal ((adjust pv roof.high).mpr ((four_iff pv.white).mp win))
      intro bad
      have no := (four_iff pv.black).mpr ((adjust pv roof.high).mp bad)
      exact Bool.noConfusion ((Bool.not_eq_true' _ |>.mp clear).symm.trans no)
    · exact follow (b := v) prior endOK pv roof

def branch (P : Program) (i h B W a : Nat) :=
  linked P i (a % 16777216) h false B W &&
  linked P i (a >>> 24) (h+2) true (repack h (h+2) B) (repack h (h+2) W)

theorem branch_ok (prior : Earlier P i) (roof : Roof tall b.h H)
    (p : Rep b B W) (ok : branch P i b.h B W a = true) :
    WinFor false (raise b H) := by
  obtain ⟨small,large⟩ := (Bool.and_eq_true ..).mp ok
  by_cases e : H = b.h
  · exact follow prior small p ⟨roof.high,roof.parity,fun _ => e⟩
  · have l := roof.high
    have same := roof.parity
    have rf : Roof true (b.h+2) H := ⟨by omega,by omega,fun bad => by contradiction⟩
    exact follow (b := raise b (b.h+2)) prior large (p.repack (Nat.le_add_right _ 2)) rf

def leaf (tall : Bool) (h B W kind a : Nat) : Bool :=
  let b := decode h B W
  if kind == 12 then twoCheck tall h B W a
  else if kind == 4 || kind == 13 then multiCheck tall h B W a
  else if kind == 5 then ltTest tall b a
  else if kind == 6 then changeTest tall b (col (a % 8)) (col ((a >>> 3) % 8))
    ((a >>> 6) % 32) (a >>> 11)
  else if kind == 7 then fast tall b (col (a % 8)) (a >>> 3)
  else if kind == 9 || kind == 14 then selectiveCheck tall h B W a
  else strongLeaf tall h B W kind a

theorem leaf_ok {kind : Nat} (roof : Roof tall b.h H) (p : Rep b B W)
    (ok : leaf tall b.h B W kind a = true) : WinFor false (raise b H) := by
  simp only [leaf] at ok
  split at ok
  · exact two_sound roof p ok
  split at ok
  · exact multi_sound roof p ok
  split at ok
  · exact (decode_equiv p).mp (lt_ok roof ok)
  split at ok
  · exact (decode_equiv p).mp (change_ok roof ok)
  split at ok
  · exact (decode_equiv p).mp (Ceiling.Spend.sound (fast_ok roof ok))
  split at ok
  · exact selective_sound roof p ok
  · exact strongLeaf_ok p roof ok

def test (P : Program) (i : Nat) : Bool :=
  let e := P i
  if e.kind == 0 then
    (landing e.testH (e.B ||| e.W) (col (e.args >>> 144)) != 0) &&
    all6 (turn P i e.testH e.B e.W e.args e.uniform)
  else if e.kind == 8 then branch P i e.testH e.B e.W e.args
  else leaf e.uniform e.testH e.B e.W e.kind e.args

theorem valid (P : Program) (i : Nat) (prior : Earlier P i)
    (ok : test P i = true) : (P i).Valid := by
  intro b H eq p roof
  simp only [test,←eq] at ok
  split at ok
  · obtain ⟨room,edges⟩ := (Bool.and_eq_true ..).mp ok
    have space := (p.legal (col ((P i).args >>> 144))).mp (bne_iff_ne.mp room)
    exact attack ⟨_,Nat.lt_of_lt_of_le space roof.high⟩
      (fun j => turn_ok prior roof p j (all6_ok edges j))
  split at ok
  · exact branch_ok prior roof p ok
  · exact leaf_ok roof p ok

def rules : Rules := ⟨test,valid⟩

theorem sound {n : Nat} (ok : Range (test P) 0 n) (lt : i < n) : (P i).Valid :=
  rules.sound ok lt

/-- A single natural encodes a row. The first ten bits give the physical
    test height, quantifier, and tag. The next two fields hold the masks. -/
def unpack (z : Nat) : Entry :=
  ⟨z % 32, z.testBit 5, (z >>> 10) % 2^96, (z >>> 106) % 2^96,
    (z >>> 6) % 16, z >>> 202⟩

def path (e : Entry) : List (Fin 6) → Bool → Nat → Nat → Bool
  | [], t, X, Y =>
    !t && !four 8 X && !four 8 Y && (landing 8 (X ||| Y) 0 != 0) &&
      (e.testH == 8) && e.uniform && (e.B == X) && (e.W == Y)
  | j::js, t, X, Y =>
    let m := landing 8 (X ||| Y) j
    !four 8 X && !four 8 Y && (m != 0) &&
      path e js (!t) (if t then X else X ||| m) (if t then Y ||| m else Y)

private theorem legal {x : Bool} {z : Nat} (p : Rep b B W)
    (m : Mask b x z) (test : four b.h z = false) :
    ¬ Four (raise b H) x := by
  rintro ⟨cs,o,k,pat,cells⟩
  have yes : Four b x := ⟨cs,o,k,pat,fun j =>
    ⟨Nat.lt_of_lt_of_le (cells j).2.1 (p.bound _),(cells j).2⟩⟩
  exact Bool.noConfusion (test.symm.trans ((four_iff m).mpr yes))

open Wide

theorem fromPath {e : Entry} (s : e.Valid) (rf : Roof true 8 H)
    (p : Rep b B W) (eq : b.h = 8) (cs : List (Fin 6)) (t : Bool)
    (ok : path e cs t B W = true) :
    History (raise b H) t cs ∧ WinFor false (trace (raise b H) t cs) := by
  have le := rf.high
  induction cs generalizing t b B W with
  | nil =>
    simp only [path,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨turn,black⟩,white⟩,free⟩,height⟩,tall⟩,u⟩,v⟩ := ok
    refine ⟨⟨⟨legal p p.black (by rw [eq];exact black),legal p p.white (by rw [eq];exact white),
      0,Nat.lt_of_lt_of_le ((p.legal 0).mp (by rw [eq];exact free)) (eq.symm ▸ le)⟩,turn⟩,
      s b H (eq.trans height.symm) (by rw [u,v];exact p) (by rw [tall,eq];exact rf)⟩
  | cons c cs ih =>
    simp only [path,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨⟨black,white⟩,free⟩,next⟩ := ok
    have f := (p.legal c).mp (by rw [eq];exact free)
    have l : Free (raise b H) c := Nat.lt_of_lt_of_le f (by rw [eq];exact le)
    have move := p.drop c f t
    rw [eq] at move
    have back := ih move eq (!t) next
    exact ⟨⟨⟨legal p p.black (by rw [eq];exact black),legal p p.white (by rw [eq];exact white),
      c,l⟩,l,back.1⟩,back.2⟩

theorem trace_win {n : Nat} (ok : Range (test P) 0 n) (lt : i < n)
    (cs : List (Fin 6)) (start : path (P i) cs false 0 0 = true)
    (m : Nat) (hm : 4 ≤ m) :
    History (empty 6 (2*m)) false cs ∧ WinFor false (trace (empty 6 (2*m)) false cs) :=
  fromPath (sound ok lt) (H := 2*m) ⟨by omega,by omega,fun e => by contradiction⟩
    (emptyRep 6 8) rfl cs false start

end C4EvenTheory.Book.Air

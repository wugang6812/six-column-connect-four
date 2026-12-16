import TheoryEven.Masks
import TheoryEven.Pairing

/-! ## Book -/

/-!
Each record describes a position with Black to play. A nonzero link points to
an earlier record. Link zero requires a White four on the actual successor.
An edge carries its own reply, including forced blocks. A cap record supplies
one vertical pairing plan. No assumption about reachability of unrelated keys
is required.
-/
namespace C4EvenTheory.Book
open Bits

abbrev Data := Nat → Nat

def black (r : Nat) := r % 18446744073709551616
def white (r : Nat) := (r >>> 64) % 18446744073709551616
def head (r : Nat) := (r >>> 128) % 8
def payload (r : Nat) := r >>> 131

def slot (r i : Nat) := (payload r >>> (20 * i)) % 1048576

def same (r B W : Nat) := (black r == B) && (white r == W)

def edge (tall : Bool) (h : Nat) (D : Data) (i r c : Nat) : Bool :=
  let B := black r
  let W := white r
  let x := landing h (B ||| W) c
  if x == 0 then !tall else
  let p := B ||| x
  let s := slot r c
  let d := s % 8
  let j := s >>> 3
  let y := landing h (p ||| W) d
  let q := W ||| y
  decide (d < 6) && (y != 0) &&
    (if j == 0 then !four h p && four h q else decide (j ≤ i) && same (D (j-1)) p q)

def all6 (f : Nat → Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

/-- An exchange must leave room in every file before its pairing phase. -/
def roomAfter (h B W cap : Nat) :=
  let A := B ||| W
  let x := landing h A (leftFile cap)
  let y := landing h A (rightFile cap)
  all6 (fun j => landing h ((B ||| x) ||| (W ||| y)) j != 0)

def row (tall : Bool) (h : Nat) (D : Data) (i : Nat) :=
  let r := D i
  let A := black r ||| white r
  if head r == 7 then
    (!tall || all6 (fun c => landing h A c != 0)) &&
      oplCheck h (black r) (white r) (payload r)
  else if head r == 6 then
    (!tall || roomAfter h (black r) (white r) (payload r)) && crossCheck h (black r) (white r) (payload r)
  else decide (head r < 6) && (landing h A (head r) != 0) &&
    all6 (edge tall h D i r)

def span (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => span f a n && f (a+n)

theorem all6_ok {f : Nat → Bool} (h : all6 f = true) (c : Fin 6) : f c = true := by
  simp only [all6,Bool.and_eq_true] at h
  have choices : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases choices c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def Range (f : Nat → Bool) (a n : Nat) := ∀ i, a ≤ i → i < a+n → f i = true

theorem range {f a n} (ok : span f a n = true) : Range f a n := by
  induction n with
  | zero => intro i l h; omega
  | succ n ih =>
    obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp ok
    intro i l h
    by_cases e : i = a+n
    · rwa [e]
    · exact ih p i l (by omega)

theorem merge {f a n m} (left : Range f a n) (right : Range f (a+n) m) :
    Range f a (n+m) := by
  intro i l h
  by_cases e : i < a+n
  · exact left _ l e
  · exact right _ (by omega) (by omega)

variable {tall : Bool} {h H : Nat} {D : Data} {i r : Nat} {b : Board 6}

/-- Finite and uniform replays differ only at the roof. -/
def extend (b : Board 6) (H : Nat) : Board 6 := {b with h := H}

structure Roof (tall : Bool) (h H : Nat) : Prop where
  high : h ≤ H
  parity : H % 2 = h % 2
  fixed : tall = false → H = h

def LeafOK (tall : Bool) (h H : Nat) : Prop :=
  ∀ (b : Board 6) (B W cap : Nat), b.h = h → Rep b B W →
    (tall = true → ∀ c, Free b c) → oplCheck h B W cap = true → WinFor false (extend b H)

theorem finiteLeaf (h : Nat) : LeafOK false h h := by
  intro b B W cap eq p _ test
  subst h
  exact opl_sound p test

private theorem same_ok {B W : Nat} (s : same r B W = true) (p : Rep b B W) :
    Rep b (black r) (white r) := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at s
  rwa [s.1,s.2]

private theorem adjust {x : Bool} {B W : Nat} (p : Rep b B W) (hi : b.h ≤ H) :
    Four (extend b H) x ↔ Four b x := by
  constructor
  · rintro ⟨cs,o,k,pat,f⟩
    exact ⟨cs,o,k,pat,fun j => ⟨Nat.lt_of_lt_of_le (f j).2.1 (p.bound _),(f j).2⟩⟩
  · rintro ⟨cs,o,k,pat,f⟩
    exact ⟨cs,o,k,pat,fun j => ⟨Nat.lt_of_lt_of_le (f j).1 hi,(f j).2⟩⟩

private theorem winSafe {t : Bool} (e : WinFor t b) : ¬Four b false := by
  cases e with
  | terminal _ a => exact a
  | black a _ => exact a.1
  | white a _ _ _ => exact a.1

theorem respond (c : Fin 6) (f : Free b c) (win : WinFor false (play b c true)) :
    WinFor true b := by
  have safe : ¬Four b false := fun bad => winSafe win ((below_play _ _ _).four bad)
  by_cases won : Four b true
  · exact .terminal won safe
  · exact .white ⟨safe,won,c,f⟩ c f win

theorem attack (room : ∃ c, Free b c)
    (ans : ∀ c, Free b c → WinFor true (play b c false)) : WinFor false b := by
  obtain ⟨c,l⟩ := room
  have safe : ¬Four b false := fun bad => winSafe (ans c l) ((below_play _ _ _).four bad)
  by_cases won : Four b true
  · exact .terminal won safe
  · exact .black ⟨safe,won,c,l⟩ ans

def Sound (h H : Nat) (r : Nat) := ∀ b : Board 6, b.h = h →
  Rep b (black r) (white r) → WinFor false (extend b H)

private theorem edge_ok (roof : Roof tall b.h H)
    (prev : ∀ j, j < i → Sound b.h H (D j))
    (p : Rep b (black r) (white r)) (c : Fin 6)
    (ok : edge tall b.h D i r c = true) (l : Free (extend b H) c) :
    WinFor true (play (extend b H) c false) := by
  simp only [edge,beq_iff_eq] at ok
  split at ok
  next e =>
    have ne : ¬ Free b c := fun f => (p.legal c).mpr f e
    have eq := roof.fixed (Bool.not_eq_true' _ |>.mp ok)
    exact (ne (show b.ht c < b.h by rw [← eq]; exact l)).elim
  next ne =>
    have lc := (p.legal c).mp ne
    let u := play b c false
    let P := black r ||| landing b.h (black r ||| white r) c
    have pu : Rep u P (white r) := p.drop c lc false
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    obtain ⟨⟨dlt,free⟩,endOK⟩ := ok
    let d : Fin 6 := ⟨slot r c % 8,dlt⟩
    have ld := (pu.legal d).mp free
    let v := play u d true
    let Q := white r ||| landing b.h (P ||| white r) d
    have pv : Rep v P Q := pu.drop d ld true
    refine respond d (Nat.lt_of_lt_of_le ld roof.high) ?_
    split at endOK
    · obtain ⟨clear,win⟩ := (Bool.and_eq_true ..).mp endOK
      apply WinFor.terminal ((adjust pv roof.high).mpr ((four_iff pv.white).mp win))
      intro bad
      have no := (four_iff pv.black).mpr ((adjust pv roof.high).mp bad)
      exact Bool.noConfusion ((Bool.not_eq_true' _ |>.mp clear).symm.trans no)
    · next nz =>
      obtain ⟨lt,key⟩ := (Bool.and_eq_true ..).mp endOK
      have hi := of_decide_eq_true lt
      exact prev ((slot r c >>> 3)-1) (by omega) v rfl (same_ok key pv)

private theorem row_ok (roof : Roof tall h H) (leaf : LeafOK tall h H)
    (prev : ∀ j, j < i → Sound h H (D j)) (ok : row tall h D i = true) :
    Sound h H (D i) := by
  intro b eq p
  subst h
  simp only [row] at ok
  split at ok
  · obtain ⟨check,test⟩ := (Bool.and_eq_true ..).mp ok
    apply leaf b _ _ _ rfl p _ test
    intro t c
    simp only [t, Bool.not_true, Bool.false_or] at check
    exact (p.legal c).mp (bne_iff_ne.mp (all6_ok check c))
  · split at ok
    · obtain ⟨s,test⟩ := (Bool.and_eq_true ..).mp ok
      rcases (Bool.or_eq_true ..).mp s with fixed|room
      · rw [roof.fixed ((Bool.not_eq_true' _).mp fixed)]
        exact cross_sound p test
      obtain ⟨i,j,ei,ej,ne,fi,fj,passive,left,right⟩ := cross_data p test
      have u := p.exchange_mask i j ne fi fj
      refine crossLift b i j _ _ _ ne fi fj passive left right H ?_ roof.high roof.parity
      intro c
      unfold roomAfter at room
      simp only [← ei,← ej] at room
      exact (u.legal c).mp (bne_iff_ne.mp (all6_ok room c))
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    let c : Fin 6 := ⟨head (D i),ok.1.1⟩
    exact attack ⟨c,Nat.lt_of_lt_of_le ((p.legal c).mp ok.1.2) roof.high⟩
      (fun j => edge_ok roof prev p j (all6_ok ok.2 j))

theorem sound {n : Nat} (roof : Roof tall h H) (leaf : LeafOK tall h H)
    (ok : Range (row tall h D) 0 n) (lt : i < n) : Sound h H (D i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact row_ok roof leaf (fun j e => ih j e (Nat.lt_trans e lt))
      (ok i (Nat.zero_le _) (by omega))

/-! The extended checker admits a different test height at every row.
Rules close a position outright or ask for already proved rows. The
extension is separate from the fixed-width encoding of the finite books. -/

structure Entry where
  testH : Nat
  uniform : Bool
  B : Nat
  W : Nat
  kind : Nat
  args : Nat

abbrev Program := Nat → Entry

def Entry.Valid (e : Entry) : Prop :=
  ∀ (b : Board 6) (H : Nat), b.h = e.testH → Rep b e.B e.W →
    Roof e.uniform b.h H → WinFor false (raise b H)

def linked (D : Program) (i j h : Nat) (tall : Bool) (B W : Nat) :=
  decide (j < i) && (D j).testH == h && (D j).uniform == tall &&
    (D j).B == B && (D j).W == W

def Earlier (D : Program) (i : Nat) := ∀ j, j < i → (D j).Valid

theorem follow {P : Program} {j B W : Nat} (earlier : Earlier P i)
    (link : linked P i j b.h tall B W = true) (p : Rep b B W)
    (rf : Roof tall b.h H) : WinFor false (raise b H) := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at link
  obtain ⟨⟨⟨⟨lt,hEq⟩,uEq⟩,bEq⟩,wEq⟩ := link
  exact earlier j lt b H hEq.symm (by rw [bEq,wEq];exact p) (by rw [uEq];exact rf)

def strongLeaf (tall : Bool) (h B W kind args : Nat) :=
  if kind == 2 then
    (!tall || all6 (fun c => landing h (B ||| W) c != 0)) && oplCheck h B W args
  else kind == 3 && (!tall || roomAfter h B W args) && crossCheck h B W args

theorem strongLeaf_ok {B W kind args : Nat} (p : Rep b B W)
    (roof : Roof tall b.h H) (test : strongLeaf tall b.h B W kind args = true) :
    WinFor false (raise b H) := by
  unfold strongLeaf at test
  split at test
  · obtain ⟨s,t⟩ := (Bool.and_eq_true ..).mp test
    rcases (Bool.or_eq_true ..).mp s with f|space
    · rw [roof.fixed ((Bool.not_eq_true' _).mp f)]
      exact opl_sound p t
    obtain ⟨k,a,x,y,u⟩ := opl_data p t
    exact oplLift b k a x y u H (fun c =>
      (p.legal c).mp (bne_iff_ne.mp (all6_ok space c))) roof.high roof.parity
  · simp only [Bool.and_eq_true] at test
    obtain ⟨⟨_,s⟩,t⟩ := test
    rcases (Bool.or_eq_true ..).mp s with f|space
    · rw [roof.fixed ((Bool.not_eq_true' _).mp f)]
      exact cross_sound p t
    obtain ⟨c,d,ec,ed,ne,fc,fd,pass,left,right⟩ := cross_data p t
    have u := p.exchange_mask c d ne fc fd
    refine crossLift b c d _ _ _ ne fc fd pass left right H ?_ roof.high roof.parity
    intro j
    unfold roomAfter at space
    simp only [← ec,← ed] at space
    exact (u.legal j).mp (bne_iff_ne.mp (all6_ok space j))

/-- The executable predicates are supplied by the specialized leaf modules.
    Each succeeds only with a kernel proof of the corresponding position. -/
structure Rules where
  test : Program → Nat → Bool
  valid : ∀ P i, Earlier P i → test P i = true → (P i).Valid

theorem Rules.sound {P : Program} (rules : Rules) {n : Nat}
    (ok : Range (rules.test P) 0 n) (lt : i < n) : (P i).Valid := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact rules.valid P i (fun j e => ih j e (Nat.lt_trans e lt))
      (ok i (Nat.zero_le _) (by omega))

end C4EvenTheory.Book

/-! ## Opening -/

namespace C4EvenTheory.Book
open Bits

theorem uniformLeaf {h H} (roof : Roof true h H) : LeafOK true h H := by
  intro b B W cap eq p room test
  subst h
  obtain ⟨k,u,v,s,t⟩ := opl_data p test
  exact oplLift b k u v s t H (room rfl) roof.high roof.parity

def root (h : Nat) (c d : Fin 6) := play (play (empty 6 h) c false) d true

def start (h : Nat) (c d : Fin 6) (r : Nat) :=
  let B := landing h 0 c
  let W := landing h B d
  (B != 0) && (W != 0) && same r B W

theorem recover {h H n i : Nat} {tall : Bool} {D : Data}
    (roof : Roof tall h H) (leaf : LeafOK tall h H)
    (ok : Range (row tall h D) 0 n) (lt : i < n) (c d : Fin 6)
    (key : start h c d (D i) = true) : WinFor false (root H c d) := by
  simp only [start,Bool.and_eq_true,bne_iff_ne] at key
  have e := emptyRep 6 h
  have step : Rep (play (empty 6 h) c false) (landing h 0 c) 0 := by
    simpa [empty] using e.drop c ((e.legal c).mp key.1.1) false
  have f := (step.legal d).mp (by simpa only [Nat.or_zero,play,empty] using key.1.2)
  have rep : Rep (root h c d) (landing h 0 c) (landing h (landing h 0 c) d) := by
    simpa [root,play,empty] using step.drop d f true
  apply sound roof leaf ok lt (root h c d) rfl
  have e' := key.2
  simp only [same,Bool.and_eq_true,beq_iff_eq] at e'
  rwa [e'.1,e'.2]

theorem three {h : Nat} (hi : 2 ≤ h) (d e f : Fin 6)
    (a : WinFor false (root h 0 d)) (b : WinFor false (root h 1 e))
    (c : WinFor false (root h 2 f)) :
    PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos h) := by
  have answer (i j : Fin 6) (u : WinFor false (root h i j)) :
      WinFor true (play (empty 6 h) i false) := by
    exact respond j (by simp [Free,play,empty]; split <;> omega) u
  have flip (i : Fin 6) (u : WinFor true (play (empty 6 h) i false)) :
      WinFor true (play (empty 6 h) (mirrorCol i) false) := by
    simpa only [mirror_play,mirror_empty] using (mirror_win _ _).mpr u
  have x := answer _ _ a
  have y := answer _ _ b
  have z := answer _ _ c
  apply (empty_iff h).mp
  apply attack (b := empty 6 h) ⟨0, show 0 < h by omega⟩
  intro i _
  have choices : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases choices i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact x
  · exact y
  · exact z
  · exact flip 2 z
  · exact flip 1 y
  · exact flip 0 x

end C4EvenTheory.Book

/-! ## Repack -/

/-!
Increase the spacing between columns without changing a cell. A height
split in a finite certificate changes all column offsets simultaneously.
-/
namespace C4EvenTheory.Bits

def rebase (h H z : Nat) : Nat → Nat
  | 0 => 0
  | c+1 => rebase h H z c ||| (((z >>> ((h+1)*c)) % 2^h) <<< ((H+1)*c))

def repack (h H z : Nat) := rebase h H z 6

private theorem rebase_bit (h H z n i : Nat) :
    (rebase h H z n).testBit i = true ↔
      ∃ c : Fin n, ∃ y, i = ix H c y ∧ y < h ∧ z.testBit (ix h c y) = true := by
  induction n with
  | zero => simp [rebase]
  | succ n ih =>
    rw [rebase,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨c,y,eq,lt,bit⟩|⟨lo,lt,bit⟩)
      · exact ⟨c.castSucc,y,eq,lt,bit⟩
      · exact ⟨Fin.last n,i-(H+1)*n,(Nat.add_sub_of_le lo).symm,lt,bit⟩
    · rintro ⟨c,y,rfl,lt,bit⟩
      by_cases e : c.val = n
      · right
        simp only [ix,e,Nat.add_sub_cancel_left] at bit ⊢
        exact ⟨Nat.le_add_right ..,lt,bit⟩
      · exact .inl ⟨⟨c, by omega⟩,y,rfl,lt,bit⟩

theorem Mask.rebase {w z H : Nat} {b : Board w} {x : Bool}
    (p : Mask b x z) (bound : ∀ c, b.ht c ≤ b.h) (le : b.h ≤ H) :
    Mask (raise b H) x (Bits.rebase b.h H z w) := by
  intro i
  rw [rebase_bit]
  constructor
  · rintro ⟨c,y,eq,lt,bit⟩
    exact ⟨c,y,eq,Nat.lt_of_lt_of_le lt le,((p.cell c (Nat.le_of_lt lt)).mp bit).2⟩
  · rintro ⟨c,y,eq,_,lt,mark⟩
    have low := Nat.lt_of_lt_of_le lt (bound c)
    exact ⟨c,y,eq,low,(p.cell c (Nat.le_of_lt low)).mpr ⟨low,lt,mark⟩⟩

theorem Rep.repack {b : Board 6} {B W H : Nat} (p : Rep b B W) (le : b.h ≤ H) :
    Rep (raise b H) (Bits.repack b.h H B) (Bits.repack b.h H W) :=
  ⟨fun c => Nat.le_trans (p.bound c) le, p.black.rebase p.bound le, p.white.rebase p.bound le⟩

end C4EvenTheory.Bits

/-! ## Wide -/

/-! A nonterminal width-eight example. The first twenty moves produce
    three separate static targets. This is a continuation theorem only. -/

namespace C4EvenTheory.Wide

open Bits

variable {w : Nat} {a : Board w} {x : Bool} {z : Nat}

def trace (a : Board w) (x : Bool) : List (Fin w) → Board w
  | [] => a
  | c :: cs => trace (play a c x) (!x) cs

/-- The entire history is legal and ends on a live Black turn. -/
def History (a : Board w) (x : Bool) : List (Fin w) → Prop
  | [] => Live a ∧ x = false
  | c :: cs => Live a ∧ Free a c ∧ History (play a c x) (!x) cs

private theorem sub (a : Board w) (x : Bool) (cs : List (Fin w)) :
    Below a (trace a x cs) := by
  induction cs generalizing a x with
  | nil => exact Below.refl _
  | cons c _ ih => exact (below_play a c x).trans (ih _ _)

private theorem legal (a : Board w) (x : Bool) (cs : List (Fin w))
    (endTurn : cs.foldl (fun t _ => !t) x = false)
    (live : Live (trace a x cs)) (free : ∀ c, Free (trace a x cs) c) :
    History a x cs := by
  induction cs generalizing a x with
  | nil => exact ⟨live, endTurn⟩
  | cons c cs ih =>
    have pre := sub a x (c :: cs)
    have f : Free a c :=
      Nat.lt_of_le_of_lt (pre.le c) (pre.height.symm ▸ free c)
    exact ⟨⟨fun h => live.1 (pre.four h), fun h => live.2.1 (pre.four h), c, f⟩,
      f, ih _ _ endTurn live free⟩

/-- A mask may be checked cell-by-cell, counting the sentinel after each file. -/
private theorem grid (lim : z < 2 ^ ((a.h + 1) * w))
    (cells : ∀ c : Fin w, ∀ y : Fin (a.h + 1),
      z.testBit (ix a.h c y) = true ↔
        y.val < a.h ∧ y.val < a.ht c ∧ a.stone c y = x) : Mask a x z := by
  intro i
  constructor
  · intro bit
    have lt : i < (a.h + 1) * w := by
      apply Nat.lt_of_not_ge
      intro e
      exact Bool.noConfusion (bit.symm.trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lim (Nat.pow_le_pow_right (by decide) e))))
    let c : Fin w := ⟨i / (a.h + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (by rwa [Nat.mul_comm])⟩
    let y : Fin (a.h + 1) := ⟨i % (a.h + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have eq : ix a.h c y = i := Nat.div_add_mod i (a.h + 1)
    exact ⟨c, y, eq.symm, (cells c y).mp (eq.symm ▸ bit)⟩
  · rintro ⟨c, y, rfl, h, bits⟩
    exact (cells c ⟨y, Nat.lt_succ_of_lt h⟩).mpr ⟨h, bits⟩

/-- Zero-based move string 42463462226357750640. -/
def route : List (Fin 8) := [4,2,4,6,3,4,6,2,2,2,6,3,5,7,7,5,0,6,4,0]

def pos (H : Nat) := trace (empty 8 H) false route

def caps (c : Fin 8) : Nat := if c = 1 then 2 else if c = 3 ∨ c = 5 then 4 else 6

private theorem limits : ∀ c, (pos 6).ht c ≤ caps c ∧ caps c ≤ (pos 6).h ∧
    caps c % 2 = (pos 6).ht c % 2 := by decide +kernel

private theorem room : ∀ c, (pos 6).ht c < (pos 6).h := by decide +kernel

private theorem noBlack : ¬ Four (capped (pos 6) caps) false := by
  have m : Mask (capped (pos 6) caps) false 12481835055775893 :=
    grid (by decide +kernel) (by decide +kernel)
  rw [← four_iff m]
  decide +kernel

private theorem noWhite : ¬ Four (pos 6) true := by
  have m : Mask (pos 6) true 602602169614338 := grid (by decide +kernel) (by decide +kernel)
  rw [← four_iff m]
  decide +kernel

private def col (start : Fin 5) (i : Fin 4) : Fin 8 := ⟨start.val + i.val, by omega⟩

/-- The isolated stops are a horizontal four at row 1, a falling
    diagonal from (3,3), and a rising diagonal from (2,0). -/
private theorem targets (c : Fin 8) (low : caps c < (pos 6).h) :
    Four (capped (pos 6) (fun d => if d = c then caps c else (pos 6).ht d)) true := by
  have cases : ∀ i : Fin 8, caps i < (pos 6).h → i = 1 ∨ i = 3 ∨ i = 5 := by decide +kernel
  rcases cases c low with rfl | rfl | rfl
  · exact ⟨col 0, fun _ => 0, 1, .inr ⟨by decide +kernel, .inl fun _ => rfl⟩,
      by decide +kernel⟩
  · exact ⟨col 3, fun i => 3-i.val, 0,
      .inr ⟨by decide +kernel, .inr (.inr fun _ => rfl)⟩, by decide +kernel⟩
  · exact ⟨col 2, fun i => i.val, 0,
      .inr ⟨by decide +kernel, .inr (.inl fun _ => rfl)⟩, by decide +kernel⟩

private theorem hit : Four (capped (pos 6) caps) true :=
  ⟨col 0, fun _ => 0, 1, .inr ⟨by decide +kernel, .inl fun _ => rfl⟩, by decide +kernel⟩

theorem route_legal (H : Nat) (le : 6 ≤ H) : History (empty 8 H) false route := by
  have free (c : Fin 8) : Free (pos H) c := Nat.lt_of_lt_of_le (room c) le
  have back (y : Bool) (win : Four (pos H) y) : Four (pos 6) y := by
    obtain ⟨cs, off, z, pat, cells⟩ := win
    exact ⟨cs, off, z, pat, fun i =>
      ⟨Nat.lt_trans (cells i).2.1 (room _), (cells i).2⟩⟩
  exact legal _ _ _ rfl ⟨fun h => noBlack ((below_capped
    (fun i => (limits i).1)).four (back false h)), fun h => noWhite (back true h), 0, free 0⟩ free

theorem white_wins (H : Nat) (le : 6 ≤ H) (even : H % 2 = 0) : WinFor false (pos H) :=
  oplLift (pos 6) caps limits noBlack hit targets H room le even

end C4EvenTheory.Wide

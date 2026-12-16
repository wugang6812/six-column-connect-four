import TheoryEven.LocalPlans
import TheoryEven.Timed
import TheoryEven.Dynamic
import TheoryEven.Projection

/-! ## ProjectBook -/

/-! Project a tall position to an active floor of K stones per file.
A full file in this projection stands for any paired extension.  In this
module the six-column wire format uses the representative height K + 2.
If Black fills the last active cell of a file, an immediate winning
reply in that file may use row K. A nonterminal edge stays below K.
Kinds 16 and 17 permit donor and flip moves even after local pairs. -/
namespace C4EvenTheory.Book.Project
open Bits

def below (h y A c : Nat) := !(A.testBit (ix h c y))

def turn (P : Program) (i K h B W args c : Nat) :=
  if below h (K-1) (B ||| W) c then
    let x := landing h (B ||| W) c
    let p := B ||| x
    let field := (args >>> (24*c)) % 16777216
    let d := field % 8
    let j := field >>> 3
    let q := W ||| landing h (p ||| W) d
    !four h (ghostMask K h B W ||| x) && decide (d < 6) && below h (K-1) (B ||| W) d &&
      (if j == 0 then four h q else below h (K-1) (p ||| W) d && decide (j ≤ i) && (P (j-1)).B == p && (P (j-1)).W == q)
  else true

def Valid (K : Nat) (e : Entry) : Prop :=
  ∀ (b : Board 6) (H : Nat), b.h = K+2 → Rep b e.B e.W →
    Roof true b.h H → (∀ c, b.ht c ≤ K) ∧ ProjectedWin b K H

variable {P : Program} {i K H B W a : Nat} {b : Board 6}

theorem low_ok (p : Rep b B W) (size : b.h = K+2) (pos : 0 < K) (c : Fin 6) :
    below b.h (K-1) (B ||| W) c = true ↔ b.ht c < K := by
  unfold below
  rw [Bool.not_eq_true',←Bool.not_eq_true,p.occ c _ (by omega)]
  omega

theorem turn_ok (prior : ∀ j, j < i → Valid K (P j)) (roof : Roof true b.h H)
    (p : Rep b B W) (size : b.h = K+2) (pos : 0 < K) (v : ∀ c, b.ht c ≤ K)
    (c : Fin 6) (ok : turn P i K b.h B W a c = true) (l : b.ht c < K) :
    ¬ Four (play (ghost b K) c false) false ∧
      ∃ d, ((play b c false).ht d < K ∨ d = c) ∧
        (Four (play (play b c false) d true) true ∨ ((play b c false).ht d < K ∧
          ProjectedWin (play (play b c false) d true) K H)) := by
  simp only [turn,(low_ok p size pos c).mpr l,ite_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨safe,lt⟩,room⟩,endOK⟩ := ok
  let u := play b c false
  let X := B ||| landing b.h (B ||| W) c
  have pu : Rep u X W := p.drop c (by unfold Free; omega) false
  let d : Fin 6 := ⟨_,lt⟩
  have low : b.ht d < K := (low_ok p size pos d).mp room
  have ld : u.ht d < K ∨ d = c := by
    by_cases eq : d = c
    · exact .inr eq
    · exact .inl (by simpa [u,play,eq] using low)
  have dr : Free u d := by
    change (play b c false).ht d < b.h
    simp only [play]
    split <;> omega
  let z := play u d true
  let Y := W ||| landing b.h (X ||| W) d
  have pz : Rep z X Y := pu.drop d dr true
  refine ⟨ghostAttackSafe p size v l safe,d,ld,?_⟩
  split at endOK
  · exact Or.inl ((four_iff pz.white).mp endOK)
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at endOK
    obtain ⟨⟨⟨openD,le⟩,ex⟩,ey⟩ := endOK
    right
    rename_i ne
    refine ⟨(low_ok pu size pos d).mp openD,?_⟩
    exact (prior (((a >>> (24*c.val)) % 16777216) >>> 3 - 1) (by omega) z H size
      (by rw [ex,ey]; exact pz) roof).2

/-- The timed tests replace the line-by-line LT checker. Untimed leaves
    remain available for files which do not yet have any locked prefix. -/
def freeLeaf (tall : Bool) (h B W kind a : Nat) : Bool :=
  if kind == 11 then timedTwo tall h B W a
  else if kind == 15 then timedMulti tall h B W a
  else if kind == 5 then fastLT tall h B W a
  else if kind == 10 then
    (!tall || all6 fun c => landing h (B ||| W) c != 0) && shieldCheck h B W a
  else Air.leaf tall h B W kind a

theorem freeLeaf_ok {kind : Nat} {tall : Bool} (roof : Roof tall b.h H)
    (p : Rep b B W) (ok : freeLeaf tall b.h B W kind a = true) :
    WinFor false (raise b H) := by
  unfold freeLeaf at ok
  split at ok
  · exact timedTwo_ok roof p ok
  split at ok
  · exact timedMulti_ok roof p ok
  split at ok
  · exact fastLT_ok roof p ok
  split at ok
  · obtain ⟨space,shield⟩ := (Bool.and_eq_true ..).mp ok
    apply Matching.Script.win (Matching.ofShield (shield_data p shield)
      roof.high roof.parity ?_)
    intro ne c
    have u := (Bool.or_eq_true ..).mp space
    exact (p.legal c).mp (bne_iff_ne.mp (all6_ok
      (u.resolve_left (fun h => ne (roof.fixed ((Bool.not_eq_true' _).mp h)))) c))
  · exact Air.leaf_ok roof p ok

/-- The fields for a simple exchange also give witnesses for its timed
    version. When resuming after waiting, always check the timed version. -/
def asTimed (kind : Nat) :=
  if kind == 2 || kind == 10 then 5
  else if kind == 3 || kind == 12 then 11
  else if kind == 4 || kind == 13 then 15
  else kind

def testAt (P : Program) (K h i : Nat) :=
  let e := P i
  let A := e.B ||| e.W
  decide (0 < K) && all6 (below h K A) &&
  if e.kind == 0 || (e.kind == 1 && !all6 (below h (K-1) A)) then
    below h (K-1) A (Air.col (e.args >>> 144)) &&
    all6 (turn P i K h e.B e.W e.args)
  else if e.kind == 16 then
    !four h (ghostMask K h e.B e.W) && donorCheck h e.B e.W e.args
  else if e.kind == 17 then
    !four h (ghostMask K h e.B e.W) && flipCheck h e.B e.W e.args
  else if all6 (below h (K-1) A) then
    if e.kind == 1 then all6 (Air.turn P 0 h e.B e.W e.args true)
    else freeLeaf true h e.B e.W e.kind e.args
  else resumeCheck K h e.B e.W (asTimed e.kind) e.args

def test (K : Nat) (P : Program) := testAt P K (K+2)

theorem valid (P : Program) (i : Nat) (prior : ∀ j, j < i → Valid K (P j))
    (ok : test K P i = true) : Valid K (P i) := by
  intro b H size p roof
  simp only [test,testAt,←size] at ok
  obtain ⟨base,ok⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨positive,fit⟩ := (Bool.and_eq_true ..).mp base
  have pos := of_decide_eq_true positive
  have v (j : Fin 6) : b.ht j ≤ K := by
    have w := all6_ok fit j
    unfold below at w
    exact Nat.le_of_not_lt (fun t => Bool.noConfusion
      (((Bool.not_eq_true' _).mp w).symm.trans ((p.occ j _ (by omega)).mpr t)))
  refine ⟨v,?_⟩
  have hi := roof.high
  have eq := roof.parity
  split at ok
  · obtain ⟨room,edges⟩ := (Bool.and_eq_true ..).mp ok
    have space := (low_ok p size pos (Air.col ((P i).args >>> 144))).mp room
    exact projectedFinish size (by omega) (by omega) v ⟨_,space⟩
      (fun j => turn_ok prior roof p size pos v j (all6_ok edges j))
  split at ok
  · obtain ⟨clear,leaf⟩ := (Bool.and_eq_true ..).mp ok
    have locks : LockOK (raise b H) (projectLocks b K) := by
      intro c
      have := v c
      simp only [raise,projectLocks,decide_eq_true_eq]
      omega
    exact donor_ok roof p locks leaf fun _ cover =>
      projectSafe size (by omega) v (ghostSafe p size v ((Bool.not_eq_true' _).mp clear)) cover
  split at ok
  · obtain ⟨clear,leaf⟩ := (Bool.and_eq_true ..).mp ok
    exact flip_resume roof p size v ((Bool.not_eq_true' _).mp clear) leaf
  split at ok
  next all =>
    have f (c : Fin 6) := (low_ok p size pos c).mp (all6_ok all c)
    apply noLocks size roof.high f
    split at ok
    · exact attack ⟨0,Nat.lt_of_lt_of_le (Nat.lt_trans (f 0) (by omega : K < b.h)) roof.high⟩
        (fun j => Air.turn_ok (P := P) (i := 0) (fun _ h => by omega) roof p j (all6_ok ok j))
    · exact freeLeaf_ok roof p ok
  · exact resume_ok roof p size v ok

theorem sound {n : Nat} (ok : Range (test K P) 0 n) (lt : i < n) : Valid K (P i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact valid P i (fun j e => ih j e (Nat.lt_trans e lt)) (ok i (Nat.zero_le _) (by omega))

theorem entry {e : Entry} (s : Valid K e) (high : e.testH = K+2)
    (tall : e.uniform = true) : e.Valid := by
  intro b H eq p roof
  rw [tall] at roof
  have size := eq.trans high
  have hi := roof.high
  have par := roof.parity
  obtain ⟨v,win⟩ := s b H size p roof
  exact projectedReal size (by omega) (by omega) v win

def pathAt (uniform : Bool) (h : Nat) (e : Entry) : List (Fin 6) → Bool → Nat → Nat → Bool
  | [], t, X, Y =>
    !t && !four h X && !four h Y && (landing h (X ||| Y) 0 != 0) &&
      (e.testH == h) && (e.uniform == uniform) && (e.B == X) && (e.W == Y)
  | j::js, t, X, Y =>
    let m := landing h (X ||| Y) j
    !four h X && !four h Y && (m != 0) &&
      pathAt uniform h e js (!t) (if t then X else X ||| m) (if t then Y ||| m else Y)

abbrev path := pathAt true

private theorem legal {x : Bool} {z : Nat} (p : Rep b B W)
    (m : Mask b x z) (test : four b.h z = false) :
    ¬ Four (raise b H) x := by
  rintro ⟨cs,o,k,pat,cells⟩
  have yes : Four b x := ⟨cs,o,k,pat,fun j =>
    ⟨Nat.lt_of_lt_of_le (cells j).2.1 (p.bound _),(cells j).2⟩⟩
  exact Bool.noConfusion (test.symm.trans ((four_iff m).mpr yes))

open Wide

theorem fromPath {uniform : Bool} {h : Nat} {e : Entry} (s : e.Valid) (rf : Roof uniform h H)
    (p : Rep b B W) (eq : b.h = h) (cs : List (Fin 6)) (t : Bool)
    (ok : pathAt uniform h e cs t B W = true) :
    History (raise b H) t cs ∧ WinFor false (trace (raise b H) t cs) := by
  have le := rf.high
  induction cs generalizing t b B W with
  | nil =>
    simp only [pathAt,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨turn,black⟩,white⟩,free⟩,height⟩,tall⟩,u⟩,v⟩ := ok
    refine ⟨⟨⟨legal p p.black (by rw [eq];exact black),legal p p.white (by rw [eq];exact white),
      0,Nat.lt_of_lt_of_le ((p.legal 0).mp (by rw [eq];exact free)) (eq.symm ▸ le)⟩,turn⟩,
      s b H (eq.trans height.symm) (by rw [u,v];exact p) (by rw [tall,eq];exact rf)⟩
  | cons c cs ih =>
    simp only [pathAt,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨⟨black,white⟩,free⟩,next⟩ := ok
    have f := (p.legal c).mp (by rw [eq];exact free)
    have l : Free (raise b H) c := Nat.lt_of_lt_of_le f (by rw [eq];exact le)
    have move := p.drop c f t
    rw [eq] at move
    have back := ih move eq (!t) next
    exact ⟨⟨⟨legal p p.black (by rw [eq];exact black),legal p p.white (by rw [eq];exact white),
      c,l⟩,l,back.1⟩,back.2⟩

theorem trace_win {n : Nat} (ok : Range (test K P) 0 n) (lt : i < n)
    (cs : List (Fin 6)) (start : path (K+2) (P i) cs false 0 0 = true)
    (m : Nat) (hm : K+2 ≤ 2*m) (ev : K%2 = 0) :
    History (empty 6 (2*m)) false cs ∧ WinFor false (trace (empty 6 (2*m)) false cs) := by
  have root : (P i).testH = K+2 ∧ (P i).uniform = true := by
    suffices ∀ (t : Bool) (B W : Nat), path (K+2) (P i) cs t B W = true →
        (P i).testH = K+2 ∧ (P i).uniform = true from this _ _ _ start
    clear start
    induction cs with
    | nil => simp only [path,pathAt,Bool.and_eq_true,beq_iff_eq]; grind
    | cons c cs ih =>
      intro t B W a
      exact ih _ _ _ ((Bool.and_eq_true ..).mp a).2
  exact fromPath (uniform := true) (entry (sound ok lt) root.1 root.2) (H := 2*m)
    ⟨hm,by omega,fun e => by contradiction⟩ (emptyRep 6 (K+2)) rfl cs false start

end C4EvenTheory.Book.Project

/-! ## Rapid -/

/-!
A finite or height-parametric graph can call any previously verified
uniform entry. In particular, after splitting a position at its test
height, the larger child can transfer to a projected strategy. The two
graphs may disagree on the move at that position. The external table
contains only exported entry points. Each must be proved independently.
-/
namespace C4EvenTheory.Book.Rapid
open Bits Wide

variable {P Q : Program} {i n count h : Nat}

def testWith (Q : Program) (count : Nat) (P : Program) (i : Nat) : Bool :=
  let e := P i
  if e.kind == 18 then linked Q count e.args e.testH true e.B e.W
  else if e.kind == 16 then donorCheck e.testH e.B e.W e.args
  else if e.kind == 17 then flipCheck e.testH e.B e.W e.args
  else if e.kind == 0 || e.kind == 8 then Air.test P i
  else Project.freeLeaf e.uniform e.testH e.B e.W e.kind e.args

theorem valid (ext : Earlier Q count) (P : Program) (i : Nat) (prior : Earlier P i)
    (ok : testWith Q count P i = true) : (P i).Valid := by
  intro b H size rep roof
  have par : Roof true b.h H := ⟨roof.high,roof.parity,fun e => by contradiction⟩
  simp only [testWith,←size] at ok
  split at ok
  · exact follow ext ok rep par
  split at ok
  · exact donor_win par rep ok
  split at ok
  · exact flip_ok par rep ok
  split at ok
  · exact Air.valid P i prior ok b H size rep roof
  · exact Project.freeLeaf_ok roof rep ok

theorem soundWith (ext : Earlier Q count) (ok : Range (testWith Q count P) 0 n)
    (lt : i < n) : (P i).Valid :=
  Rules.sound (rules := ⟨testWith Q count,valid ext⟩) ok lt

def none : Program := fun _ => ⟨0,false,0,0,0,0⟩

def test (P : Program) := testWith none 0 P

theorem sound (ok : Range (test P) 0 n) (lt : i < n) : (P i).Valid :=
  soundWith (Q := none) (count := 0) (fun j f => by omega) ok lt

theorem trace_winWith (ext : Earlier Q count) (ok : Range (testWith Q count P) 0 n)
    (lt : i < n) (cs : List (Fin 6)) (start : Project.path h (P i) cs false 0 0 = true)
    (m : Nat) (hm : h ≤ 2*m) (even : h%2 = 0) :
    History (empty 6 (2*m)) false cs ∧ WinFor false (trace (empty 6 (2*m)) false cs) :=
  Project.fromPath (uniform := true) (soundWith ext ok lt) (H := 2*m)
    ⟨hm,by omega,fun e => by contradiction⟩ (emptyRep 6 h) rfl cs false start

theorem trace_win (ok : Range (test P) 0 n) (lt : i < n) (cs : List (Fin 6))
    (start : Project.path h (P i) cs false 0 0 = true)
    (m : Nat) (hm : h ≤ 2*m) (even : h%2 = 0) :
    History (empty 6 (2*m)) false cs ∧ WinFor false (trace (empty 6 (2*m)) false cs) :=
  trace_winWith (Q := none) (count := 0) (fun j f => by omega) ok lt cs start m hm even

theorem fixed (ok : Range (test P) 0 n) (lt : i < n) (cs : List (Fin 6))
    (start : Project.pathAt false h (P i) cs false 0 0 = true) :
    History (empty 6 h) false cs ∧ WinFor false (trace (empty 6 h) false cs) :=
  Project.fromPath (uniform := false) (sound ok lt) (H := h)
    ⟨Nat.le_refl _,rfl,fun _ => rfl⟩ (emptyRep 6 h) rfl cs false start

end C4EvenTheory.Book.Rapid

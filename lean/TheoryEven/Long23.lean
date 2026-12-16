import TheoryEven.Towers
import TheoryEven.Wings
import TheoryEven.CentreSwitch

/-! ## Tower23Stop -/

/-!
After a first attack in file 5, White closes the central tower into the
ordinary phase. A return to the centre leaves 2 and 3 to exchange.
Any Black horizontal after that contact stands above an entire White
horizontal at row 2t+1, even when its immediate predecessor has a gap.
-/
namespace C4EvenTheory.Tower23
open Matching

theorem fiveSide (m t x : Nat) (high : 4 ≤ m) (ht : 1 ≤ t) (lt : t < m)
    (hx : x ≤ m) (c : Fin 6) (allowed : c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (exchange (stack (2*m) t x 0) 5 3) c 5) := by
  have ne : 3 ≠ c := by omega
  have five : c ≠ 5 := by omega
  have swap (q : Board 6) : exchange (exchange q 5 3) c 5 = exchange (exchange q 5 5) c 3 := by
    unfold exchange
    rw [Frontier.commute _ 3 c true false ne, Frontier.commute _ 3 5 true true (by decide),
        Frontier.commute _ c 5 false true five]
  rw [swap,step5]
  exact pairedSide m t x _ high ht lt hx (by omega) c allowed

/-- Allow the earlier White line to be several rows below. -/
theorem deepShadow {w : Nat} {b : Board w}
    (bd : ∀ i, b.ht i ≤ b.h ∧ b.ht i % 2 = b.h % 2)
    (clear : ¬ Four b false) (hit : Four (filled b) true)
    (prior : ∀ cs off z, Pattern cs off →
      (∀ i, z + off i < b.h ∧ (filled b).stone (cs i) (z + off i) = false) →
      ∃ y, y < z ∧ ∀ i, (filled b).stone (cs i) (y + off i) = true) :
    Script b (fun _ => b.h) := by
  have guard : ∀ {a : Board w} {c}, ¬ Four a true →
      Below (play a c false) (filled b) → ¬ Four (play a c false) false := by
    intro a c live sub
    rintro ⟨cs,off,z,pat,cells⟩
    have low : Below a (filled b) := (below_play ..).trans sub
    obtain ⟨y,lt,white⟩ := prior cs off z pat fun i => by
      obtain ⟨_,used,ink⟩ := cells i
      exact ⟨Nat.lt_of_lt_of_le used (sub.le _),(sub.agree _ _ used).symm.trans ink⟩
    apply live
    refine ⟨cs,off,y,pat,fun i => ?_⟩
    obtain ⟨bound,used,_⟩ := cells i
    simp only [play] at bound used
    have inside : y + off i < a.ht (cs i) := by split at used <;> omega
    exact ⟨by omega,inside,(low.agree _ _ inside).trans (white i)⟩
  refine ⟨fun i => (bd i).1,clear,guard,?_⟩
  intro a base safe
  refine forceWhite (Phase b fun _ => b.h) base safe ?_
  intro q s _ live
  have tall := s.low.height
  constructor
  · apply Classical.byContradiction
    intro full
    have le (i : Fin w) : b.h ≤ q.ht i := by
      rw [tall]; exact Nat.le_of_not_lt fun f => full ⟨i,f⟩
    have endgame : Below (filled b) q :=
      ⟨tall,le,fun i y h => (s.high.agree i y (Nat.lt_of_lt_of_le h (le i))).symm⟩
    exact live (endgame.four hit)
  intro c f
  have par := s.parity c
  have even := (bd c).2
  unfold Free at f
  have room : q.ht c + 1 < b.h := by omega
  have sync := s.pair room
  exact ⟨guard live ((below_play ..).trans sync.high), c,
    by simp only [Free,play,ite_true]; omega, .inl sync⟩

private def dark (r x y : Nat) : Prop :=
  (x = 3 ∧ ((y+1 < r ∧ y%2=1) ∨ (r ≤ y ∧ (y%2=0 ∨ y=r+1)))) ∨
  (x ≠ 3 ∧ (y%2=0 ∨ (x=2 ∧ y=1)))

private theorem flats {r z : Nat} (even : r%2=0)
    {cs : Fin 4 → Fin 6} {off : Fin 4 → Nat} (pat : Pattern cs off)
    (line : ∀ i, dark r (cs i).val (z + off i)) :
    r ≤ z ∧ (∀ i, off i = 0) ∧ ∃ i, cs i = 2 := by
  have a := line 0
  have b := line 1
  have c := line 2
  have d := line 3
  rcases pat with ⟨same,up⟩|⟨cols,dir⟩
  · simp only [same,up] at a b c d
    by_cases center : (cs 0).val=3 <;> simp [dark,center] at a b c d <;> omega
  have range := cols 3
  rw [cols 1] at b
  rw [cols 2] at c
  rw [cols 3] at d
  have lim : (cs 0).val=0 ∨ (cs 0).val=1 ∨ (cs 0).val=2 := by omega
  rcases dir with flat|up|down
  · let i : Fin 4 := ⟨2-(cs 0).val,by omega⟩
    refine ⟨?_,flat,i,Fin.ext (by rw [cols];unfold i;simp;omega)⟩
    rcases lim with e|e|e <;> simp [dark,e,flat] at a b c d <;> omega
  · rcases lim with e|e|e <;> simp [dark,e,up] at a b c d <;> omega
  · rcases lim with e|e|e <;> simp [dark,e,down] at a b c d <;> omega

private theorem settle {r : Nat} {b : Board 6} (lo : 4 ≤ r) (even : r%2=0) (hi : r ≤ b.h)
    (bd : ∀ i, b.ht i ≤ b.h ∧ b.ht i % 2 = b.h % 2)
    (two : b.ht 2 ≤ 2)
    (ink : ∀ i z, z < b.h → (filled b).stone i z = false → dark r i.val z) :
    Script b (fun _ => b.h) := by
  have white (i : Fin 6) : (filled b).stone i (r-1) = true := by
    cases e : (filled b).stone i (r-1)
    · have := ink i _ (by omega) e
      unfold dark at this
      omega
    rfl
  apply deepShadow bd
  · rintro ⟨cs,off,z,pat,cells⟩
    have sub : Below b (filled b) := below_capped (fun i => (bd i).1)
    obtain ⟨ge,flat,i,atTwo⟩ := flats (z:=z) even pat fun i =>
      ink _ _ (cells i).1 ((sub.agree _ _ (cells i).2.1).symm.trans (cells i).2.2)
    have := (cells i).2.1
    rw [atTwo,flat] at this
    omega
  · let cs := fun i : Fin 4 => (⟨i.val,by omega⟩ : Fin 6)
    exact ⟨cs,fun _ => 0,r-1,.inr ⟨fun i => (Nat.zero_add i.val).symm,.inl fun _ => rfl⟩,fun i =>
      ⟨by simp only [filled,capped];omega,by simp only [filled,capped];omega,white _⟩⟩
  · intro cs off z pat cells
    obtain ⟨ge,flat,_⟩ := flats (z:=z) even pat fun i => ink _ _ (cells i).1 (cells i).2
    exact ⟨r-1,by omega,fun i => by rw [flat];exact white _⟩

private def stop (m t x : Nat) := exchange (exchange (stack (2*m) t x 0) 5 3) 3 5

private theorem allFiles (u : Fin 6) : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by
  revert u;decide

private theorem post {m t x : Nat} (high : 4 ≤ m) (ht : 1 ≤ t) (lt : t+2 ≤ m) (hx : x ≤ m)
    (i j : Fin 6) (p : i=2 ∧ j=3 ∨ i=3 ∧ j=2) :
    Script (exchange (stop m t x) i j) (fun _ => 2*m) := by
  apply settle (r:=2*t+2) (by omega) (by omega) (by change 2*t+2 ≤ 2*m;omega)
  · intro u
    have files := allFiles u
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases files with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [stop,stack,exchange,play] <;> omega
  · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [stop,stack,exchange,play]
  intro u z lt ink
  have files := allFiles u
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases files with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [dark,filled,capped,stop,stack,exchange,play] at ink ⊢ <;>
    (repeat' split at ink) <;> omega

theorem fiveCenter (m t x : Nat) (high : 4 ≤ m) (ht : 1 ≤ t) (lt : t+2 ≤ m)
    (hx : x ≤ m) :
    WinFor false (exchange (exchange (stack (2*m) t x 0) 5 3) 3 5) := by
  let A := fun i : Fin 6 => decide (i=2 ∨ i=3)
  change WinFor false (stop m t x)
  apply Script.win
  refine compose A (fun _ => 2*m) ⟨2,rfl⟩ ?_ ?_
  · intro i off
    have files := allFiles i
    rcases files with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [A,Local,stop,stack,exchange,play] at off ⊢ <;> omega
  intro i on
  obtain ⟨j,p⟩ : ∃ j : Fin 6, i=2 ∧ j=3 ∨ i=3 ∧ j=2 := by
    simp [A] at on
    rcases on with rfl|rfl
    · exact ⟨3,.inl ⟨rfl,rfl⟩⟩
    exact ⟨2,.inr ⟨rfl,rfl⟩⟩
  have info : A j = true ∧ i≠j ∧ Free (stop m t x) i ∧ Free (stop m t x) j := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [A,Free,stop,stack,exchange,play] <;> omega
  refine ⟨j,info.1,info.2.1,info.2.2.1,info.2.2.2,_,post high ht lt hx i j p,?_⟩
  intro k ki kj
  have inactive : A k = false := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [A,ki,kj]
  simp [waitCut,inactive]

end C4EvenTheory.Tower23

/-! ## Long23 -/

/-!
Three or more central pairs after 23. File 1 can accept arbitrary local
pairs. A move in 5 changes the role of file 3 immediately. A second
move in 5 is met in 2, leading to the exchange, local pair, exchange
script. Only two counters are needed.
-/
namespace C4EvenTheory.Tower23
open Book

/-- One move in 5, followed by a possible block of local pairs in 1.
    This statement also isolates the two nontrivial exits for short towers. -/
theorem afterFive (m t x : Nat) (hm : 4 ≤ m) (lo : 1 ≤ t) (hi : t < m) (hx : x ≤ m)
    (one : x < m → WinFor false (exchange (stack (2*m) t (x+1) 0) 5 3))
    (five : WinFor false (exchange (exchange (stack (2*m) t x 0) 5 3) 5 2)) :
    WinFor false (exchange (stack (2*m) t x 0) 5 3) := by
  let q := stack (2*m) t x 0
  apply attack ⟨5,by simp [Free,exchange,play,stack];omega⟩
  intro c f
  by_cases wing : c = 1
  · subst c
    simp [Free,exchange,play,stack] at f
    apply respond 1 (by simp [Free,exchange,play,stack]; omega)
    change WinFor false (exchange (exchange q 5 3) 1 1)
    have swap : exchange (exchange q 5 3) 1 1 = exchange (exchange q 1 1) 5 3 := by
      unfold exchange
      rw [Frontier.commute _ 3 1 true false (by decide),
          Frontier.commute _ 5 1 false false (by decide),
          Frontier.commute _ 3 1 true true (by decide),
          Frontier.commute _ 5 1 false true (by decide)]
    rw [swap,show exchange q 1 1 = _ from step1 _ _ _ _]
    exact one (by omega)
  by_cases last : c = 5
  · subst c;exact respond 2 (by simp [Free,exchange,play,stack]; omega) five
  apply respond 5 (by simp [Free,exchange,play,stack,Ne.symm last]; omega)
  by_cases tower : c = 3
  · subst c
    simp [Free,exchange,play,stack] at f
    exact fiveCenter m t x hm lo (by omega) hx
  apply fiveSide m t x hm lo hi hx
  omega

theorem longFive (m t : Nat) (hm : 4 ≤ m) (lo : 3 ≤ t) (hi : t < m) :
    ∀ x, x ≤ m → WinFor false (exchange (stack (2*m) t x 0) 5 3) := by
  suffices h : ∀ n x, m - x = n → x ≤ m →
      WinFor false (exchange (stack (2*m) t x 0) 5 3) from fun x => h _ x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x size hx
    apply afterFive m t x hm (by omega) hi hx _ (fiveTwice m t x hm lo hi hx)
    intro h
    exact ih _ (by omega) _ rfl h

/-- The common recursive step of the two-pair and taller cases. -/
theorem grow (m t x : Nat) (hm : 4 ≤ m) (lo : 1 ≤ t) (hi : t < m) (hx : x ≤ m)
    (one : x < m → WinFor false (stack (2*m) t (x+1) 0))
    (three : t+1 < m → WinFor false (stack (2*m) (t+1) x 0))
    (five : WinFor false (exchange (stack (2*m) t x 0) 5 3)) :
    WinFor false (stack (2*m) t x 0) := by
  apply attack ⟨5,by simp [Free,stack];omega⟩
  intro c f
  by_cases a : c = 1
  · subst c
    simp [Free,stack] at f
    apply respond 1 (by simp [Free,play,stack];omega)
    change WinFor false (exchange _ 1 1)
    rw [step1]
    exact one (by omega)
  by_cases b : c = 3
  · subst c
    by_cases last : t = m-1
    · subst t
      exact respond 5 (by simp [Free,play,stack];omega)
        (pairedFinish m x 0 hm hx (by omega) (by decide))
    apply respond 3 (by simp [Free,play,stack];omega)
    change WinFor false (exchange _ 3 3)
    rw [step3]
    exact three (by omega)
  apply respond 3 (by simp [Free,play,stack,Ne.symm b];omega)
  by_cases d : c = 5
  · subst c;exact five
  exact pairedSide m t x 0 hm lo hi hx (by omega) c (by omega)

theorem longTower (m : Nat) (hm : 4 ≤ m) : WinFor false (stack (2*m) 3 0 0) := by
  suffices all : ∀ n t x, 2*m-(t+x) = n → 3 ≤ t → t < m → x ≤ m →
      WinFor false (stack (2*m) t x 0) from all _ _ _ rfl (by decide) hm (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t x size lo hi hx
    apply grow m t x hm (by omega) hi hx _ _ (longFive m t hm lo hi x hx)
    · intro open1; exact ih _ (by omega) _ _ rfl lo hi open1
    · intro open3; exact ih _ (by omega) _ _ rfl (by omega) open3 hx

end C4EvenTheory.Tower23

import TheoryEven.Towers

/-!
After the second attack on file 5, White reserves files 2 and 4 for
three contacts. Exchange, pair locally, exchange. Files 2 and 4 thereby
deny each other the two cells of the dangerous falling diagonal. White
takes the horizontal line through the top White stone in file 3.
-/
namespace C4EvenTheory.Tower23
open Matching

private def active (i : File) : Prop := i = 2 ∨ i = 4
private def file (u : Bool) : File := if u then 4 else 2
private def step (b : Board 6) (cross u : Bool) :=
  exchange b (file u) (file (if cross then !u else u))

private def cut (b : Board 6) (i : File) : Nat :=
  if i = 2 ∨ i = 4 then b.ht i else b.h

private def Ready (b : Board 6) : Prop :=
  8 ≤ b.h ∧ (∀ i, active i → b.ht i ≤ 5) ∧
    (∀ i, ¬active i → b.ht i ≤ b.h ∧ b.ht i % 2 = b.h % 2)

variable {b a : Board 6}

private theorem member (u : Bool) : active (file u) := by cases u <;> unfold active file <;> decide

private theorem agree {i : File} (phase : Phase b (cut b) a) (act : active i) :
    a.ht i = b.ht i :=
  Nat.le_antisymm (by simpa only [cut,capped,ite_eq_left (show i=2 ∨ i=4 from act)]
    using phase.high.le i) (phase.low.le i)

private theorem matchPhase (phase : Phase b (cut b) a) {i j : File} (ai : active i)
    (aj : active j) :
    Phase (exchange b i j) (cut (exchange b i j)) (exchange a i j) := by
  have u := phase.sync (agree phase ai) false
  have ht : (play a i false).ht j = (play b i false).ht j := by
    simp only [play,agree phase aj]
  refine (u.sync ht true).extend ?_
  intro d
  by_cases x : d = j
  · subst d; simp [cut,show j=2 ∨ j=4 from aj,exchange,play]
  by_cases y : d = i
  · subst d; simp [cut,show i=2 ∨ i=4 from ai,exchange,play,x]
  simp [cut,exchange,play,x,y]

/-- One contact in the active pair. Its response may be in the same file. -/
private theorem advance (rd : Ready b) (cross : Bool)
    (children : ∀ u, Script (step b cross u) (cut (step b cross u))) :
    Script b (cut b) := by
  have h := rd.1
  have lo (i) : b.ht i ≤ cut b i := by
    unfold cut
    split
    · exact Nat.le_refl _
    · next e => exact (rd.2.2 i e).1
  have entire : Phase b (cut b) (capped b (cut b)) := by
    refine ⟨below_capped lo, Below.refl _, fun i => ?_⟩
    simp only [capped,cut]
    split
    · rfl
    · next e => exact (rd.2.2 i e).2.symm
  have all := matchPhase entire (member false) (member (if cross then !false else false))
  have sub : Below (capped b (cut b)) (capped (step b cross false) (cut (step b cross false))) :=
    (below_play ..).trans ((below_play ..).trans all.high)
  have clear : ¬ Four b false := fun win =>
    (children false).clear (((below_play ..).trans (below_play ..)).four win)
  refine ⟨lo,clear,fun live g => (children false).guard live (g.trans sub),?_⟩
  intro q phase safe
  refine forceWhite (Phase b (cut b)) phase safe ?_
  intro r p _ live
  have hh := p.low.height
  have small (i) (e : active i) : r.ht i ≤ 5 := by rw [agree p e]; exact rd.2.1 i e
  refine ⟨⟨file false, by have := small _ (member false); unfold Free; omega⟩, fun c f => ?_⟩
  by_cases act : active c
  · obtain ⟨u,rfl⟩ : ∃ u, c = file u := by
      rcases act with e|e
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    let d := file (if cross then !u else u)
    have ad : active d := member _
    have z := matchPhase p (member u) ad
    have guard := (children u).guard live ((below_play ..).trans z.high)
    refine ⟨guard,d,?_,.inr ((children u).resume z (whiteClear guard))⟩
    have := small _ ad
    have := small _ (member u)
    simp only [Free,play]; split <;> omega
  · have eq : cut b c = b.h := ite_eq_right act
    have par := p.parity c
    have := (rd.2.2 c act).2
    unfold Free at f
    have more : r.ht c + 1 < cut b c := by omega
    have step' := p.pair more
    exact ⟨(children false).guard live ((below_play ..).trans (step'.high.trans sub)),
      c,by simp only [Free,play,ite_true]; omega,.inl step'⟩

private def dark (v : Bool) (t c y : Nat) : Prop :=
  if c = 3 then (y < 2*t+1 ∧ y%2 = 1) ∨ (2*t+1 < y ∧ y%2 = 0)
  else if c = 2 then y = 0 ∨ y = 2 ∨ y = 3 ∨ (v = true ∧ y = 4) ∨
    (v = false ∧ y = 5) ∨ (6 ≤ y ∧ y%2 = 0)
  else if c = 4 then y ≤ 1 ∨ (v = false ∧ y = 2) ∨ (v = true ∧ y = 3) ∨ (4 ≤ y ∧ y%2 = 0)
  else if c = 5 then y = 1 ∨ y%2 = 0
  else y%2 = 0

private theorem highLine {cs : Fin 4 → File} {off : Fin 4 → Nat} {v : Bool} {t z : Nat}
    (ht : 3 ≤ t) (pat : Pattern cs off)
    (line : ∀ i, dark v t (cs i).val (z + off i)) :
    (∀ i, off i = 0) ∧ 2*t+1 < z ∧ z%2 = 0 ∧ ∃ i, cs i = 3 := by
  have v3 : (3 : Fin 4).val = 3 := rfl
  have a := line 0
  have b := line 1
  have c := line 2
  have d := line 3
  rcases pat with ⟨same,up⟩ | ⟨cols,slopes⟩
  · rw [same 1] at b
    rw [same 2] at c
    rw [same 3] at d
    by_cases e : (cs 0).val = 3
    · simp [dark,e,up] at a b; omega
    by_cases f : (cs 0).val = 2
    · cases v <;> simp [dark,f,up,v3] at a b c d <;> omega
    by_cases g : (cs 0).val = 4
    · cases v <;> simp [dark,g,up,v3] at a b c d <;> omega
    by_cases r : (cs 0).val = 5 <;> simp [dark,e,f,g,r,up,v3] at a b c d <;> omega
  have lim := cols 3
  have cases : (cs 0).val = 0 ∨ (cs 0).val = 1 ∨ (cs 0).val = 2 := by omega
  rw [cols 1] at b
  rw [cols 2] at c
  rw [cols 3] at d
  rcases slopes with flat | up | dn
  · rcases cases with e|e|e <;> simp [dark,e,flat,v3] at a b c d
    · exact ⟨flat,by omega,by omega,3,by apply Fin.ext; omega⟩
    · exact ⟨flat,by omega,by omega,2,by apply Fin.ext; have := cols 2; omega⟩
    · exact ⟨flat,by omega,by omega,1,by apply Fin.ext; have := cols 1; omega⟩
  · rcases cases with e|e|e <;> cases v <;> simp [dark,e,up,v3] at a b c d <;> omega
  · rcases cases with e|e|e <;> cases v <;> simp [dark,e,dn,v3] at a b c d <;> omega

private def fits (v : Bool) (t : Nat) (b : Board 6) (i : File) : Prop :=
  b.ht i ≤ b.h ∧ b.h%2 = b.ht i%2 ∧
    ∀ y, y < b.h → (filled b).stone i y = false → dark v t i.val y

private theorem pairFinish {t : Nat} (ht : 3 ≤ t) (v : Bool) (top : b.ht 3 = 2*t+2)
    (ok : ∀ i, fits v t b i) : Script b (cut b) := by
  have bd : Bits.Bounds b (fun _ => b.h) :=
    fun i => ⟨(ok i).1,Nat.le_refl _,(ok i).2.1⟩
  have white (i : File) (y : Nat) (lim : y < b.h) (hi : 2*t+1 ≤ y) (odd : y%2 = 1) :
      (filled b).stone i y = true := by
    cases h : (filled b).stone i y
    case true => rfl
    have bad := (ok i).2.2 _ lim h
    unfold dark at bad
    repeat' first | omega | split at bad
  have sh : Bits.Shield b (fun _ => b.h) := by
    refine ⟨bd,?_,?_,?_,fun _ e => (Nat.lt_irrefl _ e).elim⟩
    · rintro ⟨cs,off,z,pat,cells⟩
      have sub : Below b (filled b) := below_capped fun i => (ok i).1
      obtain ⟨flat,high,_,i,e⟩ := highLine ht pat fun i => (ok _).2.2 _ (cells i).1
        ((sub.agree _ _ (cells i).2.1).symm.trans (cells i).2.2)
      have low := (cells i).2.1
      rw [e,top] at low
      omega
    · intro cs off z pat cells
      obtain ⟨flat,high,even,_⟩ := highLine ht pat fun i => (ok _).2.2 _ (cells i).1 (cells i).2.2
      refine ⟨by omega,fun i => ?_⟩
      have lim := (cells i).1
      rw [flat i]
      exact white _ _ (by omega) (by omega) (by omega)
    · have lim : 2*t+1 < b.h := by have := (ok 3).1; omega
      let cs := fun i : Fin 4 => (⟨i.val,by omega⟩ : File)
      exact ⟨cs,fun _ => 0,2*t+1,.inr ⟨fun _ => by simp [cs],.inl fun _ => rfl⟩,
        fun i => ⟨lim,lim,white (cs i) (2*t+1) lim (Nat.le_refl _) (by omega)⟩⟩
  have e : raiseCut b (fun _ => b.h) b.h = fun _ => b.h := by funext i; simp [raiseCut]
  have post : Script b (fun _ => b.h) := by
    simpa only [e,show raise b b.h = b from rfl] using
      ofShield (H := b.h) sh (Nat.le_refl _) rfl fun h => (h rfl).elim
  have below (i) : cut b i ≤ b.h := by unfold cut; split; exact (ok i).1; exact Nat.le_refl _
  have sub : Below (capped b (cut b)) (filled b) := ⟨rfl,below,fun _ _ _ => rfl⟩
  refine ⟨?_,post.clear,fun live h => post.guard live (h.trans sub),
    fun p => post.resume (p.extend below)⟩
  intro i
  unfold cut
  split
  · exact Nat.le_refl _
  · exact (ok i).1

private def start (m t x : Nat) :=
  exchange (exchange (stack (2*m) t x 0) 5 3) 5 2

private def endPos (m t x : Nat) (u v w : Bool) :=
  step (step (step (start m t x) true u) false v) true w

variable {m t x : Nat} {i : File}

private theorem away (n : ¬active i) (b : Board 6) (c u : Bool) :
    (step b c u).ht i = b.ht i ∧
      ∀ y, (filled (step b c u)).stone i y = (filled b).stone i y := by
  have ne (v : Bool) : i ≠ file v := by intro e; subst i; exact n (member _)
  simp [step,filled,capped,exchange,play,ne]

private theorem tower (high : 4 ≤ m) (lt : t < m) (hx : x ≤ m) (v : Bool)
    (n : ¬active i) : fits v t (start m t x) i := by
  have options : ∀ j : File, ¬(j=2 ∨ j=4) → j=0 ∨ j=1 ∨ j=3 ∨ j=5 := by decide +kernel
  rcases options i n with rfl|rfl|rfl|rfl <;>
    simp [fits,dark,filled,capped,start,exchange,play,stack,
      show (3 : File).val = 3 from rfl,show (5 : File).val = 5 from rfl] <;>
    (repeat' apply And.intro) <;> intros <;> (try split at *) <;> omega

private theorem same (u v w : Bool) (n : ¬active i) :
    (endPos m t x u v w).ht i = (start m t x).ht i ∧
    ∀ y, (filled (endPos m t x u v w)).stone i y = (filled (start m t x)).stone i y := by
  simp only [endPos,(away n _ _ _).1,(away n _ _ _).2,and_self,forall_const]

private theorem changeOne {i j k : File} {b q : Board 6}
    (agree : b.ht i = q.ht i ∧ ∀ y, b.stone i y = q.stone i y) :
    (exchange b j k).ht i = (exchange q j k).ht i ∧
      ∀ y, (exchange b j k).stone i y = (exchange q j k).stone i y := by
  simp [exchange,play,agree.1,agree.2]

private theorem localEq (u v w : Bool) (n : active i) :
    (endPos m t x u v w).ht i = (endPos 4 3 0 u v w).ht i ∧
    ∀ y, (filled (endPos m t x u v w)).stone i y = (filled (endPos 4 3 0 u v w)).stone i y := by
  have a : (endPos m t x u v w).ht i = (endPos 4 3 0 u v w).ht i ∧
      ∀ y, (endPos m t x u v w).stone i y = (endPos 4 3 0 u v w).stone i y := by
    unfold endPos step start
    apply changeOne
    apply changeOne
    apply changeOne
    apply changeOne
    apply changeOne
    rcases n with rfl|rfl <;> exact ⟨rfl,fun _ => rfl⟩
  simp [filled,capped,a.1,a.2]

private theorem short (u v w : Bool) (i : File) (n : active i) :
    let b := endPos 4 3 0 u v w
    b.ht i ≤ 6 ∧ b.ht i%2 = 0 ∧
    ∀ y : Fin 6, (filled b).stone i y.val = false → dark v 3 i.val y.val := by
  rcases n with rfl|rfl <;> cases u <;> cases v <;> cases w <;> unfold dark <;> decide +kernel

private theorem ending (high : 4 ≤ m) (lt : t < m) (hx : x ≤ m) (u v w : Bool) (i : File) :
    fits v t (endPos m t x u v w) i := by
  by_cases on : active i
  · obtain ⟨lim,par,ink⟩ := short u v w _ on
    obtain ⟨ht,e⟩ := localEq (m := m) (t := t) (x := x) u v w on
    unfold fits
    rw [ht,show (endPos m t x u v w).h = 2*m from rfl]
    refine ⟨by omega, by omega, ?_⟩
    intro y _ h
    rw [e] at h
    by_cases low : y < 6
    · have f := ink ⟨y,low⟩ h
      rcases on with rfl|rfl <;>
        simpa [dark, show (4 : File).val = 4 from rfl] using f
    have mark : y%2 = 0 := by
      simpa [filled,capped,show ¬ y < (endPos 4 3 0 u v w).ht i by omega,par] using h
    rcases on with rfl|rfl <;> simp [dark,show (4 : File).val = 4 from rfl, mark] <;> omega
  obtain ⟨bd,par,ink⟩ := tower high lt hx v on
  obtain ⟨ht,e⟩ := same (m := m) (t := t) (x := x) u v w on
  unfold fits
  rw [ht]
  refine ⟨bd,par,fun y h s => ink y h ?_⟩
  rwa [e] at s

private theorem ready (high : 4 ≤ m) (lt : t < m) (hx : x ≤ m) (u v : Bool) :
    Ready (start m t x) ∧ Ready (step (start m t x) true u) ∧
      Ready (step (step (start m t x) true u) false v) := by
  have below (i : File) (n : ¬active i) :
      (start m t x).ht i ≤ 2*m ∧ (start m t x).ht i % 2 = (2*m) % 2 :=
    ⟨(tower high lt hx false n).1,(tower high lt hx false n).2.1.symm⟩
  have room : 8 ≤ 2*m := by omega
  refine ⟨⟨room,?_,below⟩,⟨room,?_,?_⟩,⟨room,?_,?_⟩⟩
  · intro i n
    rcases n with rfl|rfl <;> simp [start,exchange,play,stack]
  · intro i n
    rcases n with rfl|rfl <;> cases u <;> simp [step,file,start,exchange,play,stack]
  · intro i n
    rw [(away n _ _ _).1]
    exact below i n
  · intro i n
    rcases n with rfl|rfl <;> cases u <;> cases v <;> simp [step,file,start,exchange,play,stack]
  · intro i n
    rw [(away n _ _ _).1,(away n _ _ _).1]
    exact below i n

/-- Two attacks on file 5, after three or more central pairs. -/
theorem fiveTwice (m t x : Nat) (high : 4 ≤ m) (ht : 3 ≤ t) (lt : t < m) (hx : x ≤ m) :
    WinFor false (exchange (exchange (stack (2*m) t x 0) 5 3) 5 2) := by
  change WinFor false (start m t x)
  refine Script.win (advance (ready high lt hx false false).1 true (fun u =>
    advance (ready high lt hx u false).2.1 false (fun v =>
      advance (ready high lt hx u v).2.2 true (fun w => ?_))))
  change Script (endPos m t x u v w) (cut _)
  refine pairFinish ht v ?_ (ending high lt hx u v w)
  rw [(same u v w (i := 3) (by unfold active; decide)).1]
  rfl

end C4EvenTheory.Tower23

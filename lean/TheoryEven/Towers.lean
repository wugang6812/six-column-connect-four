import TheoryEven.LocalPlans
import TheoryEven.Book

/-! ## TowerGate -/

/-!
In the completed position, the central column is in the opposite phase
up to a possible change at r. The first cross-file response leaves just
one extra Black stone in an odd row outside file 3. We track it by
column k and row v. At the roof the winning stone is in file 5 at row l.
-/
namespace C4EvenTheory.TowerGate
open Matching

variable {m t x y r k v l : Nat} {b : Board 6} {c : Fin 6} {f : Bool}

private def Dark (f : Bool) (r k v l x y : Nat) : Prop :=
  (x = 3 ∧ ((f = true ∧ y = 0) ∨ (y + 1 < r ∧ y % 2 = 1) ∨ (r ≤ y ∧ y % 2 = 0))) ∨
  (x ≠ 3 ∧ (f = false ∨ x ≠ 2 ∨ y ≠ 0) ∧ ((y % 2 = 0 ∧ (x ≠ 5 ∨ y ≠ l)) ∨ (x = k ∧ y = v)))

private abbrev Regime (H r k v l : Nat) : Prop :=
    (r+2 ≤ H ∧ k = 5 ∧ v+1 = H ∧ l = H) ∨
    (r ≤ H ∧ v = 1 ∧ l = H ∧ k ≠ 3 ∧ (r = 4 ∨ k = 0 ∨ k = 2 ∨ k = 4)) ∨
    (r = H + 2 ∧ l+2 ≤ H ∧ l % 2 = 0 ∧ l ≠ 2 ∧
      (((k = 0 ∨ k = 2) ∧ v = 1) ∨ (k = 5 ∧ v = l+1)))

private structure Layout (f : Bool) (b : Board 6) (r k v l : Nat) : Prop where
  high : 8 ≤ b.h
  even : b.h % 2 = 0
  start : 4 ≤ r
  phase : r % 2 = 0
  mode : Regime b.h r k v l
  low : b.ht 2 ≤ 2
  fit : ∀ i, b.ht i ≤ b.h ∧ b.ht i % 2 = 0
  ink : ∀ i y, y < b.h → ((filled b).stone i y = false ↔ Dark f r k v l i.val y)


private theorem oddAt (h : Dark f r k v l x y) (odd : y%2 = 1) :
    (x = 3 ∧ y+1 < r) ∨ (x = k ∧ y = v) := by
  unfold Dark at h;omega

/-- A dark diagonal requires two distinct odd-row exceptions two files
    apart. They must be file 3 and the shifted cell just above file 5. -/
private theorem oddPair {u : Nat} (p : Layout f b r k v l) (bound : y < b.h) (dist : y = u+2 ∨ u = y+2)
    (left : (x = 3 ∧ y+1 < r) ∨ (x = k ∧ y = v))
    (right : (x+2 = 3 ∧ u+1 < r) ∨ (x+2 = k ∧ u = v)) :
    x = 3 ∧ u = l+1 ∧ l%2 = 0 ∧ l ≠ 2 ∧ r = b.h+2 := by
  have f := p.mode; unfold Regime at f
  omega

private theorem diagUp (p : Layout f b r k v l) (cap : y+3 < b.h) (range : x ≤ 2)
    (a : Dark f r k v l x y) (d : Dark f r k v l (x+1) (y+1))
    (g : Dark f r k v l (x+2) (y+2)) (h : Dark f r k v l (x+3) (y+3)) :
    x = 2 ∧ y+2 = l ∧ 4 ≤ l ∧ l%2 = 0 ∧ r = b.h+2 := by
  by_cases e : y%2 = 1
  · have := oddPair (y:=y) p (by omega) (.inr rfl) (oddAt a e) (oddAt g (by omega))
    omega
  have := oddPair (y:=y+1) p (by omega) (.inr rfl) (oddAt d (by omega)) (oddAt h (by omega))
  omega

private theorem diagDn (p : Layout f b r k v l) (cap : y+3 < b.h) (range : x ≤ 2)
    (a : Dark f r k v l x (y+3)) (d : Dark f r k v l (x+1) (y+2))
    (g : Dark f r k v l (x+2) (y+1)) (h : Dark f r k v l (x+3) y) :
    x = 2 ∧ y = l+1 ∧ l%2 = 0 ∧ r = b.h+2 := by
  by_cases e : y%2 = 1
  · have := oddPair (y:=y+2) p (by omega) (.inl rfl) (oddAt d (by omega)) (oddAt h e)
    omega
  have := oddPair (y:=y+3) p (by omega) (.inl rfl) (oddAt a (by omega)) (oddAt g (by omega))
  omega

private theorem vertical (a : Dark f r k v l x y) (d : Dark f r k v l x (y+1))
    (g : Dark f r k v l x (y+2)) (h : Dark f r k v l x (y+3)) : False := by
  by_cases pos : x = 3
  · simp [Dark,pos] at a d g h; omega
  by_cases e : y%2 = 1
  · have := oddAt a e;have := oddAt g (by omega);omega
  have := oddAt d (by omega);have := oddAt h (by omega);omega

private theorem horizontal (p : Layout f b r k v l) (range : x ≤ 2)
    (a : Dark f r k v l x y) (d : Dark f r k v l (x+1) y)
    (g : Dark f r k v l (x+2) y) (h : Dark f r k v l (x+3) y) (ht : y < b.h) :
    r ≤ y ∧ y%2 = 0 ∧ (v = 1 ∨ v+1 = b.h) := by
  by_cases e : y%2 = 1
  · have := oddAt d e;have := oddAt g e;have := oddAt h e;omega
  have center : Dark f r k v l 3 y := by
    rcases (show x+1=3 ∨ x+2=3 ∨ x+3=3 by omega) with eq|eq|eq
    · exact eq ▸ d
    · exact eq ▸ g
    · exact eq ▸ h
  have second : Dark f r k v l 2 y := by
    rcases (show x=2 ∨ x+1=2 ∨ x+2=2 by omega) with eq|eq|eq
    · exact eq ▸ a
    · exact eq ▸ d
    · exact eq ▸ g
  have mode := p.mode; unfold Regime at mode
  cases f <;> simp [Dark] at center second <;> omega


private theorem whiteBool {a : Bool} (ne : ¬a = false) : a = true := by cases a <;> simp_all

private theorem key (p : Layout f b r k v l) {cs : Fin 4 → Fin 6} {o : Fin 4 → Nat}
    {z : Nat} (pat : Pattern cs o)
    (line : ∀ i, z + o i < b.h ∧ (filled b).stone (cs i) (z+o i) = false) :
    (∃ i, cs i = 2 ∧ 2 ≤ z + o i) ∧
      0 < z ∧ ∀ i, (filled b).stone (cs i) (z-1+o i) = true := by
  have start := p.start
  have marks (i) := (p.ink _ _ (line i).1).mp (line i).2
  have white (i : Fin 4) (notDark : ¬ Dark f r k v l (cs i).val (z-1+o i)) :
      (filled b).stone (cs i) (z-1+o i) = true :=
    whiteBool (mt (p.ink _ _ (by have := (line i).1;omega)).mp notDark)
  rcases pat with ⟨flat,up⟩|⟨cols,dir⟩
  · simp only [flat,up] at marks
    exact (vertical (x := (cs 0).val) (y := z) (marks 0) (marks 1) (marks 2) (marks 3)).elim
  have range : (cs 0).val ≤ 2 := by have := cols 3; omega
  have all (i : Fin 4) := marks i
  have d (i : Fin 4) : Dark f r k v l ((cs 0).val+i.val) (z+o i) := by rw [←cols i]; exact all i
  rcases dir with flat|up|dn
  · simp only [flat,Nat.add_zero] at d
    have lar := (line 0).1
    rw [flat 0] at lar
    have r1 := horizontal p range (d 0) (d 1) (d 2) (d 3) lar
    let j : Fin 4 := ⟨2-(cs 0).val,by omega⟩
    have at2 : cs j = 2 := by apply Fin.ext;rw [cols j];unfold j;simp;omega
    refine ⟨⟨j,at2,by omega⟩,by omega,fun i => white i ?_⟩
    rw [flat i];unfold Dark;omega
  · simp only [up] at d
    have r1 := diagUp (y := z) p (by have := (line 3).1; rw [up] at this;omega) range (d 0) (d 1) (d 2) (d 3)
    have f := p.mode; unfold Regime at f
    refine ⟨⟨0,Fin.ext r1.1,by omega⟩,by omega,fun i => white i ?_⟩
    have endMark := oddAt (d 3) (by omega)
    rw [up i,cols i];unfold Dark;omega
  · simp only [dn] at d
    have r1 := diagDn (y := z) p (by have := (line 0).1; rw [dn] at this;omega) range (d 0) (d 1) (d 2) (d 3)
    have f := p.mode; unfold Regime at f
    refine ⟨⟨0,Fin.ext r1.1,by rw [dn 0];omega⟩,by omega,fun i => white i ?_⟩
    rw [dn i,cols i];unfold Dark;omega

private theorem line (p : Layout f b r k v l) : Four (filled b) true := by
  have win {cs : Fin 4 → Fin 6} {o : Fin 4 → Nat} {z : Nat}
      (pat : Pattern cs o) (ink : ∀ i, z + o i < b.h ∧ ¬ Dark f r k v l (cs i).val (z + o i)) :
      Four (filled b) true := by
    refine ⟨cs,o,z,pat,fun i => ⟨(ink i).1,(ink i).1,?_⟩⟩
    exact whiteBool (mt (p.ink _ _ (ink i).1).mp (ink i).2)
  let cs := fun i : Fin 4 => (⟨2+i.val,by omega⟩ : Fin 6)
  have step (i) : (cs i).val = (cs 0).val + i.val := rfl
  have start := p.start
  have high := p.high
  have covered : (r ≤ b.h ∧ (v = 1 ∨ r ≤ v)) ∨ (r = b.h+2 ∧ l+2 ≤ b.h ∧ l%2 = 0 ∧ l ≠ 2 ∧ (((k = 0 ∨ k = 2) ∧ v = 1) ∨ (k=5 ∧ v=l+1))) := by have f := p.mode; unfold Regime at f;omega
  rcases covered with early | late
  · refine win (cs := cs) (o := fun _ => 0) (z := r-1)
      (.inr ⟨step,.inl fun _ => rfl⟩) ?_
    intro i
    change r-1+0 < b.h ∧ ¬ Dark f r k v l (2+i.val) (r-1+0)
    have evenR := p.phase
    unfold Dark;omega
  by_cases bot : l = 0 ∨ l = 4
  · refine win (cs := cs) (o := fun i => 3-i.val) (z := l)
      (.inr ⟨step,.inr (.inr fun _ => rfl)⟩) ?_
    intro i
    change l+(3-i.val) < b.h ∧ ¬ Dark f r k v l (2+i.val) (l+(3-i.val))
    unfold Dark;omega
  refine win (cs := cs) (o := Fin.val) (z := l-3)
    (.inr ⟨step,.inr (.inl fun _ => rfl)⟩) ?_
  intro i
  change l-3+i.val < b.h ∧ ¬ Dark f r k v l (2+i.val) (l-3+i.val)
  unfold Dark;omega

private theorem script (p : Layout f b r k v l) : Script b (fun _ => b.h) := by
  have low (c) := (p.fit c).1
  have safe : ¬ Four b false := by
    rintro ⟨cs,o,z,pat,cells⟩
    have h := key p pat (fun i =>
      ⟨(cells i).1,((below_capped (k := fun _ => b.h) low).agree _ _ (cells i).2.1).symm.trans
        (cells i).2.2⟩)
    obtain ⟨i,eq,ge⟩ := h.1
    have ht := (cells i).2.1
    rw [eq] at ht
    have := p.low
    omega
  have shield : Bits.Shield b (fun _ => b.h) :=
    ⟨fun c => ⟨low c,Nat.le_refl _,p.even.trans (p.fit c).2.symm⟩,safe,
      fun _ _ _ pat f => (key p pat (fun i => ⟨(f i).1,(f i).2.2⟩)).2, line p,
      fun _ lt => (Nat.lt_irrefl _ lt).elim⟩
  have plan := ofShield shield (Nat.le_refl _) rfl (fun ne => (ne rfl).elim)
  have same : raiseCut b (fun _ => b.h) b.h = (fun _ => b.h) := by funext i;simp [raiseCut]
  rw [same] at plan
  exact plan


/-- Pair two odd files on first contact. All other files may already
    contain arbitrary even lengths of the prescribed colour pattern. -/
private structure Gate (f : Bool) (b : Board 6) (r l : Nat) (s d : Fin 6) : Prop where
  high : 8 ≤ b.h
  even : b.h % 2 = 0
  start : 4 ≤ r
  phase : r % 2 = 0
  edge : d ≠ s
  away : s ≠ 3
  other : d ≠ 3
  mode : ∀ i : Fin 6, i = s ∨ i = d → Regime b.h r i.val (b.ht i) l
  low : b.ht 2 ≤ 1
  fit : ∀ i, b.ht i ≤ b.h ∧ ((i = s ∨ i = d) ↔ b.ht i % 2 = 1)
  ink : ∀ i y, y < b.h →
    ((if y < b.ht i then b.stone i y else decide (y%2=1)) = false ↔ Dark f r 6 0 l i.val y)

private theorem Gate.script {s d i j : Fin 6} (p : Gate f b r l s d)
    (left : i = s ∨ i = d) (right : j = s ∨ j = d) (ne : i ≠ j) :
    Script (exchange b i j) (fun _ => b.h) := by
  have oi := (p.fit i).2.mp left
  have oj := (p.fit j).2.mp right
  have ht := p.even
  have fit (a) : (exchange b i j).ht a ≤ b.h ∧ (exchange b i j).ht a % 2 = 0 := by
    obtain ⟨lim,u⟩ := p.fit a
    by_cases ai : a = i
    · subst a;simp [exchange,play,ne];omega
    by_cases aj : a = j
    · subst a;simp [exchange,play,ai];omega
    simp only [exchange,play,ite_eq_right ai,ite_eq_right aj]
    omega
  apply TowerGate.script (f:=f) (r:=r) (k:=i.val) (v:=b.ht i) (l:=l)
  refine ⟨p.high,ht,p.start,p.phase,p.mode i left,?_,fit,?_⟩
  · have := p.low
    simp only [exchange,play]
    split <;> split <;> first | contradiction | omega
  intro a y hy
  have prior := p.ink a y hy
  have eq : Dark f r i.val (b.ht i) l a.val y ↔
      Dark f r 6 0 l a.val y ∨ (a = i ∧ y = b.ht i) := by
    have ind : i.val ≠ 3 := by have := p.other;have := p.away;omega
    have pos : 0 < b.ht i := by omega
    cases f <;> simp [Dark] <;> omega
  rw [eq,←prior]
  have par := (fit a).2
  simp only [filled,capped,par]
  by_cases ai : a = i
  · subst a
    simp only [exchange,play,ne,false_and,ite_false,ite_true,true_and]
    by_cases eq : y = b.ht i
    · simp [eq]
    by_cases h : y < b.ht i
    · simp [h,eq,show y < b.ht i+1 by omega]
    simp [h,eq,show ¬y < b.ht i+1 by omega]
  by_cases aj : a = j
  · subst a
    simp only [exchange,play,ai,false_and,ite_false,ite_true,true_and,or_false]
    by_cases eq : y = b.ht j
    · simp [eq,oj]
    by_cases h : y < b.ht j
    · simp [h,eq,show y < b.ht j+1 by omega]
    simp [h,show ¬y < b.ht j+1 by omega]
  simp only [exchange,play,ai,aj,false_and,ite_false,or_false]
  split
  · rfl
  simp

private theorem Gate.win {s d : Fin 6} (p : Gate f b r l s d) : WinFor false b := by
  let A := fun i => decide (i = s ∨ i = d)
  let k := fun _ : Fin 6 => b.h
  apply Script.win (k := waitCut b A k)
  apply compose A k ⟨s,by simp [A]⟩
  · intro c off
    have fit := p.fit c
    have := p.even
    have po := fit.2
    simp [A] at off
    exact ⟨fit.1,Nat.le_refl _,by unfold k;omega,fun h => (Nat.lt_irrefl _ h).elim⟩
  · intro i on
    have left := of_decide_eq_true on
    obtain ⟨j,right,ne⟩ : ∃ j, (j = s ∨ j = d) ∧ i ≠ j := by
      rcases left with rfl|rfl
      · exact ⟨d,.inr rfl,Ne.symm p.edge⟩
      · exact ⟨s,.inl rfl,p.edge⟩
    have := p.even
    have it := p.fit i
    have jt := p.fit j
    have u := it.2.mp left
    have w := jt.2.mp right
    refine ⟨j,decide_eq_true right,ne,by unfold Free;omega,by unfold Free;omega,
      _,p.script left right ne,?_⟩
    intro u _ _
    unfold waitCut k
    split <;> first | exact (p.fit u).1 | exact Nat.le_refl _



/-- An opening in either 0 or 2, paired moves in the central file and
    arbitrary intervening pairs in 1 and 5. -/
def stack (f : Bool) (s : Fin 6) (H t x y : Nat) : Board 6 :=
  Board.mk H
    (fun i => if i=3 then 2*t+1 else if i=1 then 2*x else if i=5 then 2*y else if i=s then 1 else 0)
    (fun i z => if i=3 then decide (z≤2*t ∧ z%2=0 ∧ (f=false ∨ z≠0)) else if i=1 then decide (z<2*x ∧ z%2=1)
      else if i=5 then decide (z<2*y ∧ z%2=1) else decide (f=true ∧ i=2 ∧ z=0))

variable {s : Fin 6}
private theorem ordinary (op : (s = 0 ∧ f = false) ∨ s = 2) (hx : x ≤ m) (hy : y ≤ m) (h : 4 ≤ m)
    (t : Nat) (i : Fin 6) (ne : i ≠ 3) :
    let a := stack f s (2*m) t x y
    a.ht i ≤ 2*m ∧ (a.ht i%2 = 1 ↔ i = s) ∧
    ∀ z, z < a.ht i → (a.stone i z = false ↔ z%2 = 0 ∧ (f=false ∨ i ≠ 2 ∨ z ≠ 0)) := by
  by_cases one : i = 1
  · subst i; simp [stack]; exact ⟨by omega,by omega,fun _ lt => .inl lt⟩
  by_cases five : i = 5
  · subst i; simp [stack]; exact ⟨by omega,by omega,fun _ lt => .inl lt⟩
  by_cases zero : i = s
  · subst i; rcases op with ⟨rfl,rfl⟩|rfl <;> simp [stack] <;> omega
  simp [stack,ne,one,five,zero]

private theorem fullOrdinary (op : (s = 0 ∧ f = false) ∨ s = 2) (hx : x ≤ m) (hy : y ≤ m) (h : 4 ≤ m)
    (t : Nat) (i : Fin 6) (ne : i ≠ 3) (z : Nat) :
    let a := stack f s (2*m) t x y
    ((if z < a.ht i then a.stone i z else decide (z%2=1)) = false ↔ z%2 = 0 ∧ (f=false ∨ i ≠ 2 ∨ z ≠ 0)) := by
  dsimp only
  split
  · next e => exact (ordinary op hx hy h t i ne).2.2 z e
  next no =>
    simp
    by_cases two : i = 2
    · subst i;rcases op with ⟨rfl,rfl⟩|rfl <;> simp [stack] at no ⊢ <;> omega
    simp [two]

private theorem shift (op : (s = 0 ∧ f = false) ∨ s = 2) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m) (hx : x ≤ m)
    (hy : y ≤ m) (d : Fin 6) (zero : d ≠ s) (three : d ≠ 3)
    (space : (stack f s (2*m) t x y).ht d < 2*m)
    (regime : Regime (2*m) (2*t+2) d.val ((stack f s (2*m) t x y).ht d+1) (2*m)) :
    WinFor false (exchange (stack f s (2*m) t x y) d 3) := by
  apply Gate.win (f:=f) (s:=s) (d:=d) (r:=2*t+2) (l:=2*m)
  refine ⟨by change 8 ≤ 2*m;omega,by change (2*m)%2=0;omega,by omega,by omega,zero,by omega,three,
    ?_,?_,?_,?_⟩
  · rintro i (rfl|rfl)
    · rcases op with ⟨rfl,rfl⟩|rfl <;> simp [Regime,exchange,play,stack,Ne.symm zero] <;> omega
    · simpa only [exchange,play,ite_eq_right three,ite_true]
  · rcases op with ⟨rfl,rfl⟩|rfl <;> simp [exchange,play,stack] <;> (try split) <;> omega
  · intro i
    by_cases center : i = 3
    · subst i;simp [exchange,play,stack,Ne.symm three];omega
    obtain ⟨lim,par,_⟩ := ordinary op hx hy high t i center
    simp only [exchange,play,ite_eq_right center]
    by_cases e : i = d
    · subst i;simp; change (stack f s (2*m) t x y).ht d+1 ≤ 2*m ∧ _;omega
    simp only [e,ite_false,or_false];exact ⟨lim,par.symm⟩
  · intro i z lt
    change z < 2*m at lt
    by_cases center : i = 3
    · subst i
      cases f <;> simp [exchange,play,stack,Ne.symm three,Dark] <;> split <;> omega
    have off : i.val ≠ 3 := by omega
    have real : i.val ≠ 6 := by omega
    simp only [exchange,play,center,false_and,ite_false]
    rw [show Dark f (2*t+2) 6 0 (2*m) i.val z ↔ z%2=0 ∧ (f=false ∨ i ≠ 2 ∨ z ≠ 0) from by
      cases f <;> simp [Dark,off,real,Nat.ne_of_lt lt] <;> omega]
    by_cases e : i = d
    · subst i
      have prev := fullOrdinary op hx hy high t d center z
      have parity := (ordinary op hx hy high t d center).2.1
      by_cases last : z = (stack f s (2*m) t x y).ht d
      · have keep : f=false ∨ d ≠ 2 := by
          rcases op with ⟨_,u⟩|rfl
          · exact .inl u
          exact .inr zero
        have even : (stack f s (2*m) t x y).ht d % 2 = 0 := by omega
        simp [last,even]
        exact keep.imp_right fun h => .inl h
      have e' : z < (stack f s (2*m) t x y).ht d+1 ↔ z < (stack f s (2*m) t x y).ht d := by omega
      simpa only [ite_true,true_and,last,ite_false,e'] using prev
    simpa only [e,false_and,ite_false] using fullOrdinary op hx hy high t i center z

private theorem edge (op : (s = 0 ∧ f = false) ∨ s = 2) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (hx : x ≤ m) (hy : y ≤ m) :
    WinFor false (exchange (stack f s (2*m) t x y) s 3) := by
  apply Script.win (k := fun _ => 2*m)
  apply script (f:=f) (r:=2*t+2) (k:=s.val) (v:=1) (l:=2*m)
  refine ⟨by change 8 ≤ 2*m;omega,by change (2*m)%2=0;omega,by omega,by omega,
    by rcases op with ⟨rfl,rfl⟩|rfl <;> simp [Regime,exchange,play,stack] <;> omega,
    by rcases op with ⟨rfl,rfl⟩|rfl <;> simp [exchange,play,stack],?_,?_⟩
  · intro i
    by_cases three : i=3
    · subst i; rcases op with ⟨rfl,rfl⟩|rfl <;> simp [stack,exchange,play] <;> omega
    by_cases zero : i=s
    · subst i; rcases op with ⟨rfl,rfl⟩|rfl <;> simp [stack,exchange,play] <;> omega
    have := ordinary op hx hy high t i three
    simp only [exchange,play,ite_eq_right zero,ite_eq_right three]; change (stack f s (2*m) t x y).ht i ≤ 2*m ∧ _;omega
  · intro i z lt
    change z < 2*m at lt
    by_cases three : i=3
    · subst i;cases f <;> rcases op with ⟨rfl,_⟩|rfl <;> simp [filled,capped,exchange,play,stack,Dark] <;> split <;> omega
    by_cases zero : i=s
    · subst i;rcases op with ⟨rfl,rfl⟩|rfl
      · simp [filled,capped,exchange,play,stack,Dark];omega
      cases f <;> by_cases bot : z=0 <;> simp [filled,capped,exchange,play,stack,Dark,bot] <;> omega
    have ht : (stack f s (2*m) t x y).ht i%2=0 := by
      have := ordinary op hx hy high t i three;omega
    have no : i.val ≠ 3 := by omega
    have no' : i.val ≠ s.val := by omega
    simp only [filled,capped,exchange,play,zero,three,false_and,ite_false,ht]
    rw [show Dark f (2*t+2) s.val 1 (2*m) i.val z ↔ z%2=0 ∧ (f=false ∨ i ≠ 2 ∨ z ≠ 0) from by
      cases f <;> simp [Dark,no,no',Nat.ne_of_lt lt] <;> omega]
    have prev := fullOrdinary op hx hy high t i three z
    dsimp only at prev
    split at prev <;> split <;> first | assumption | contradiction | simp at prev ⊢ <;> exact prev


theorem pairedSide (op : (s = 0 ∧ f = false) ∨ s = 2) (m t x y : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (hx : x ≤ m) (hy : y ≤ m) (c : Fin 6) (allowed : c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (stack f s (2*m) t x y) c 3) := by
  by_cases eq : c = s
  · subst c; exact edge op high pos fit hx hy
  apply shift op high pos fit hx hy c eq (by omega)
  · rcases allowed with rfl|rfl|rfl <;> simp [stack,eq] <;> omega
  · rcases allowed with rfl|rfl|rfl <;> simp [stack,Regime,eq] <;> omega

theorem highFive (op : (s = 0 ∧ f = false) ∨ s = 2) (m t x : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t+2 ≤ m)
    (hx : x ≤ m) : WinFor false (exchange (stack f s (2*m) t x (m-1)) 5 3) := by
  apply shift op high pos (by omega) hx (by omega) 5 (by omega) (by decide)
  · simp [stack];omega
  · simp [stack,Regime];omega

theorem side (op : (s = 0 ∧ f = false) ∨ s = 2) (m t : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (c : Fin 6) (ne : c ≠ 3) (allowed : t = 1 ∨ c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (stack f s (2*m) t 0 0) c 3) := by
  by_cases zero : c = s
  · subst c;exact edge op high pos fit (by omega) (by omega)
  apply shift op high pos fit (by omega) (by omega) c zero ne
  · simp [stack,ne,zero];omega
  · simp [stack,ne,zero,Regime];omega

theorem pairedFinish (op : (s = 0 ∧ f = false) ∨ s = 2) (m x y : Nat) (high : 4 ≤ m) (hx : x ≤ m) (hy : y < m)
    (ne : y ≠ 1) : WinFor false (exchange (stack f s (2*m) (m-1) x y) 3 5) := by
  apply Gate.win (f:=f) (s:=s) (d:=5) (r:=2*m+2) (l:=2*y)
  refine ⟨by change 8 ≤ 2*m;omega,by change (2*m)%2=0;omega,by omega,by omega,by omega,by omega,by decide,
    ?_,?_,?_,?_⟩
  · rintro i (rfl|rfl) <;> rcases op with ⟨rfl,rfl⟩|rfl <;> simp [Regime,exchange,play,stack] <;> omega
  · rcases op with ⟨rfl,rfl⟩|rfl <;> simp [exchange,play,stack]
  · intro i
    by_cases center : i = 3
    · subst i;simp [exchange,play,stack];omega
    by_cases five : i = 5
    · subst i;simp [exchange,play,stack];omega
    obtain ⟨lim,par,_⟩ := ordinary op hx (Nat.le_of_lt hy) high (m-1) i center
    simp only [exchange,play,ite_eq_right center,five,or_false]
    exact ⟨lim,par.symm⟩
  · intro i z lt
    change z < 2*m at lt
    by_cases center : i = 3
    · subst i
      cases f <;> simp [exchange,play,stack,Dark] <;> split <;> omega
    by_cases five : i = 5
    · subst i
      cases f <;> simp [exchange,play,stack,Dark] <;> split <;> omega
    have off : i.val ≠ 3 := by omega
    have other : i.val ≠ 5 := by omega
    have real : i.val ≠ 6 := by omega
    simp only [exchange,play,center,five,false_and,ite_false]
    rw [show Dark f (2*m+2) 6 0 (2*y) i.val z ↔ z%2=0 ∧ (f=false ∨ i ≠ 2 ∨ z ≠ 0) from by
      cases f <;> simp [Dark,off,real,other] <;> omega]
    exact fullOrdinary op hx (Nat.le_of_lt hy) high (m-1) i center z

end C4EvenTheory.TowerGate

/-! ## TowerBase -/

/-!
A central tower after 03 and t local rounds in file 3. A side attack
permits White to turn the tower from WB to BW. If instead Black fills
it, a White stone at the bottom of file 5 makes a falling diagonal.
-/
namespace C4EvenTheory.Tower
open Book Matching

abbrev File := Fin 6

def spine (H : Nat) : Nat → Board 6
  | 0 => root H 0 3
  | t+1 => exchange (spine H t) 3 3

variable {H m t r : Nat} {b : Board 6} {c k : File} {last : Bool}

@[simp] theorem height (H t : Nat) : (spine H t).h = H := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

@[simp] theorem central (H t : Nat) : (spine H t).ht 3 = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spine,exchange,play,ih]; omega

theorem other (H t : Nat) (ne : c ≠ 3) :
    (spine H t).ht c = (if c = 0 then 1 else 0) ∧
      (spine H t).stone c 0 = false := by
  induction t with
  | zero => simp [spine,root,play,empty,ne]
  | succ t ih => simpa only [spine,exchange,play,ne,false_and,ite_false] using ih

theorem centralInk (H t y : Nat) (low : y < 2*t+1) :
    (spine H t).stone 3 y = false ↔ y%2 = 1 := by
  induction t with
  | zero =>
    have : y = 0 := by omega
    subst y; simp [spine,root,play,empty]
  | succ t ih =>
    simp only [spine,exchange,play,central,ite_true,true_and]
    split
    · next eq => simp;omega
    split
    · next eq => simp;omega
    exact ih (by omega)


/-- The middle stack begins with White. Files 1 and 5 have ordinary pairs,
    and file 0 still has just the opening Black stone. -/
def stack (H t x y : Nat) : Board 6 :=
  Board.mk H
    (fun i => if i=3 then 2*t+1 else if i=1 then 2*x else if i=5 then 2*y else if i=0 then 1 else 0)
    (fun i z => if i=3 then decide (z≤2*t ∧ z%2=0) else if i=1 then decide (z<2*x ∧ z%2=1)
      else if i=5 then decide (z<2*y ∧ z%2=1) else false)

theorem step1 (H t x y : Nat) : exchange (stack H t x y) 1 1 = stack H t (x+1) y := by
  ext c z
  · rfl
  · by_cases e : c = 1
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 1
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step5 (H t x y : Nat) : exchange (stack H t x y) 5 5 = stack H t x (y+1) := by
  ext c z
  · rfl
  · by_cases e : c = 5
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 5
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step3 (H t x y : Nat) : exchange (stack H t x y) 3 3 = stack H (t+1) x y := by
  ext c z
  · rfl
  · by_cases e : c = 3
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 3
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem base (H t : Nat) : stack H t 0 0 = spine H t := by
  induction t with
  | zero =>
    ext c z
    · rfl
    · by_cases e : c = 3
      · subst c; rfl
      by_cases f : c = 0
      · subst c; rfl
      simp [stack,spine,root,play,empty,e,f]
    · by_cases e : c = 3
      · subst c; apply Bool.eq_iff_iff.mpr; simp [stack,spine,root,play,empty];omega
      by_cases f : c = 0 <;> by_cases g : z = 0 <;> simp [stack,spine,root,play,empty,e,f,g]
  | succ t ih => rw [←step3,ih,spine]

end C4EvenTheory.Tower

/-! ## Tower23Base -/

/-!
A central tower after 23 and t local rounds in file 3. A side attack
permits White to turn the tower from WB to BW. If instead Black fills
it, a White stone at the bottom of file 5 makes a falling diagonal.
-/
namespace C4EvenTheory.Tower23
open Book Matching

abbrev File := Fin 6

def spine (H : Nat) : Nat → Board 6
  | 0 => root H 2 3
  | t+1 => exchange (spine H t) 3 3

variable {H m t r : Nat} {b : Board 6} {c k : File} {last : Bool}

@[simp] theorem height (H t : Nat) : (spine H t).h = H := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

@[simp] theorem central (H t : Nat) : (spine H t).ht 3 = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spine,exchange,play,ih]; omega

theorem other (H t : Nat) (ne : c ≠ 3) :
    (spine H t).ht c = (if c = 2 then 1 else 0) ∧
      (spine H t).stone c 0 = false := by
  induction t with
  | zero => simp [spine,root,play,empty,ne]
  | succ t ih => simpa only [spine,exchange,play,ne,false_and,ite_false] using ih

theorem centralInk (H t y : Nat) (low : y < 2*t+1) :
    (spine H t).stone 3 y = false ↔ y%2 = 1 := by
  induction t with
  | zero =>
    have : y = 0 := by omega
    subst y; simp [spine,root,play,empty]
  | succ t ih =>
    simp only [spine,exchange,play,central,ite_true,true_and]
    split
    · next eq => simp;omega
    split
    · next eq => simp;omega
    exact ih (by omega)


/-- The middle stack begins with White. Files 1 and 5 have ordinary pairs,
    and file 2 still has just the opening Black stone. -/
def stack (H t x y : Nat) : Board 6 :=
  Board.mk H
    (fun i => if i=3 then 2*t+1 else if i=1 then 2*x else if i=5 then 2*y else if i=2 then 1 else 0)
    (fun i z => if i=3 then decide (z≤2*t ∧ z%2=0) else if i=1 then decide (z<2*x ∧ z%2=1)
      else if i=5 then decide (z<2*y ∧ z%2=1) else false)

theorem step1 (H t x y : Nat) : exchange (stack H t x y) 1 1 = stack H t (x+1) y := by
  ext c z
  · rfl
  · by_cases e : c = 1
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 1
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step5 (H t x y : Nat) : exchange (stack H t x y) 5 5 = stack H t x (y+1) := by
  ext c z
  · rfl
  · by_cases e : c = 5
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 5
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step3 (H t x y : Nat) : exchange (stack H t x y) 3 3 = stack H (t+1) x y := by
  ext c z
  · rfl
  · by_cases e : c = 3
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 3
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem base (H t : Nat) : stack H t 0 0 = spine H t := by
  induction t with
  | zero =>
    ext c z
    · rfl
    · by_cases e : c = 3
      · subst c; rfl
      by_cases f : c = 2
      · subst c; rfl
      simp [stack,spine,root,play,empty,e,f]
    · by_cases e : c = 3
      · subst c; apply Bool.eq_iff_iff.mpr; simp [stack,spine,root,play,empty];omega
      by_cases f : c = 2 <;> by_cases g : z = 0 <;> simp [stack,spine,root,play,empty,e,f,g]
  | succ t ih => rw [←step3,ih,spine]

end C4EvenTheory.Tower23

/-! ## Tower32Base -/

/-!
A central tower after 32 and t local rounds in file 3. A side attack
permits White to turn the tower from WB to BW. If instead Black fills
it, a White stone at the bottom of file 5 makes a falling diagonal.
-/
namespace C4EvenTheory.Tower32
open Book Matching

abbrev File := Fin 6

def spine (H : Nat) : Nat → Board 6
  | 0 => root H 3 2
  | t+1 => exchange (spine H t) 3 3

variable {H m t r : Nat} {b : Board 6} {c k : File} {last : Bool}

@[simp] theorem height (H t : Nat) : (spine H t).h = H := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

@[simp] theorem central (H t : Nat) : (spine H t).ht 3 = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spine,exchange,play,ih]; omega

theorem other (H t : Nat) (ne : c ≠ 3) :
    (spine H t).ht c = (if c = 2 then 1 else 0) ∧
      (spine H t).stone c 0 = decide (c = 2) := by
  induction t with
  | zero => by_cases e : c = 2 <;> simp [spine,root,play,empty,ne,e]
  | succ t ih => simpa only [spine,exchange,play,ne,false_and,ite_false] using ih

theorem centralInk (H t y : Nat) (low : y < 2*t+1) :
    (spine H t).stone 3 y = false ↔ y%2 = 1 ∨ y = 0 := by
  induction t with
  | zero =>
    have : y = 0 := by omega
    subst y; simp [spine,root,play,empty]
  | succ t ih =>
    simp only [spine,exchange,play,central,ite_true,true_and]
    split
    · next eq => simp;omega
    split
    · next eq => simp;omega
    exact ih (by omega)


/-- The middle stack begins with Black. Files 1 and 5 have ordinary pairs,
    and file 2 still has just the opening White stone. -/
def stack (H t x y : Nat) : Board 6 :=
  Board.mk H
    (fun i => if i=3 then 2*t+1 else if i=1 then 2*x else if i=5 then 2*y else if i=2 then 1 else 0)
    (fun i z => if i=3 then decide (z≤2*t ∧ z%2=0 ∧ z≠0) else if i=1 then decide (z<2*x ∧ z%2=1)
      else if i=5 then decide (z<2*y ∧ z%2=1) else decide (i=2 ∧ z=0))

theorem step1 (H t x y : Nat) : exchange (stack H t x y) 1 1 = stack H t (x+1) y := by
  ext c z
  · rfl
  · by_cases e : c = 1
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 1
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step5 (H t x y : Nat) : exchange (stack H t x y) 5 5 = stack H t x (y+1) := by
  ext c z
  · rfl
  · by_cases e : c = 5
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 5
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem step3 (H t x y : Nat) : exchange (stack H t x y) 3 3 = stack H (t+1) x y := by
  ext c z
  · rfl
  · by_cases e : c = 3
    · subst c;simp [stack,exchange,play]; omega
    simp [stack,exchange,play,e]
  · by_cases e : c = 3
    · subst c
      apply Bool.eq_iff_iff.mpr
      simp [stack,exchange,play]
      omega
    simp [stack,exchange,play,e]

theorem base (H t : Nat) : stack H t 0 0 = spine H t := by
  induction t with
  | zero =>
    ext c z
    · rfl
    · by_cases e : c = 3
      · subst c; rfl
      by_cases f : c = 2
      · subst c; rfl
      simp [stack,spine,root,play,empty,e,f]
    · by_cases e : c = 3
      · subst c; apply Bool.eq_iff_iff.mpr; simp [stack,spine,root,play,empty];omega
      by_cases f : c = 2 <;> by_cases g : z = 0 <;> simp [stack,spine,root,play,empty,e,f,g]
  | succ t ih => rw [←step3,ih,spine]

end C4EvenTheory.Tower32

/-! ## Tower -/

namespace C4EvenTheory.Tower

private theorem model (H t x y : Nat) :
    stack H t x y = TowerGate.stack false 0 H t x y := by
  ext i z
  · rfl
  · rfl
  · simp [stack,TowerGate.stack]

theorem pairedSide (m t x y : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (hx : x ≤ m) (hy : y ≤ m) (c : Fin 6) (allowed : c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (stack (2*m) t x y) c 3) := by
  rw [model]
  exact TowerGate.pairedSide (.inl ⟨rfl,rfl⟩) m t x y high pos fit hx hy c allowed

theorem highFive (m t x : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t+2 ≤ m)
    (hx : x ≤ m) : WinFor false (exchange (stack (2*m) t x (m-1)) 5 3) := by
  rw [model]
  exact TowerGate.highFive (.inl ⟨rfl,rfl⟩) m t x high pos fit hx

theorem side (m t : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (c : Fin 6) (ne : c ≠ 3) (allowed : t = 1 ∨ c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (spine (2*m) t) c 3) := by
  rw [←base]
  rw [model]
  exact TowerGate.side (.inl ⟨rfl,rfl⟩) m t high pos fit c ne allowed

theorem pairedFinish (m x y : Nat) (high : 4 ≤ m) (hx : x ≤ m) (hy : y < m)
    (ne : y ≠ 1) : WinFor false (exchange (stack (2*m) (m-1) x y) 3 5) := by
  rw [model]
  exact TowerGate.pairedFinish (.inl ⟨rfl,rfl⟩) m x y high hx hy ne

theorem finish (m : Nat) (high : 4 ≤ m) :
    WinFor false (exchange (spine (2*m) (m-1)) 3 5) := by
  rw [←base]
  exact pairedFinish m 0 0 high (by omega) (by omega) (by omega)

end C4EvenTheory.Tower

/-! ## Tower32 -/

namespace C4EvenTheory.Tower32

private theorem model (H t x y : Nat) :
    stack H t x y = TowerGate.stack true 2 H t x y := by
  ext i z
  · rfl
  · rfl
  · simp [stack,TowerGate.stack]

theorem pairedSide (m t x y : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (hx : x ≤ m) (hy : y ≤ m) (c : Fin 6) (allowed : c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (stack (2*m) t x y) c 3) := by
  rw [model]
  exact TowerGate.pairedSide (.inr rfl) m t x y high pos fit hx hy c allowed

theorem highFive (m t x : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t+2 ≤ m)
    (hx : x ≤ m) : WinFor false (exchange (stack (2*m) t x (m-1)) 5 3) := by
  rw [model]
  exact TowerGate.highFive (.inr rfl) m t x high pos fit hx

theorem side (m t : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (c : Fin 6) (ne : c ≠ 3) (allowed : t = 1 ∨ c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (spine (2*m) t) c 3) := by
  rw [←base]
  rw [model]
  exact TowerGate.side (.inr rfl) m t high pos fit c ne allowed

theorem pairedFinish (m x y : Nat) (high : 4 ≤ m) (hx : x ≤ m) (hy : y < m)
    (ne : y ≠ 1) : WinFor false (exchange (stack (2*m) (m-1) x y) 3 5) := by
  rw [model]
  exact TowerGate.pairedFinish (.inr rfl) m x y high hx hy ne

theorem finish (m : Nat) (high : 4 ≤ m) :
    WinFor false (exchange (spine (2*m) (m-1)) 3 5) := by
  rw [←base]
  exact pairedFinish m 0 0 high (by omega) (by omega) (by omega)

end C4EvenTheory.Tower32

/-! ## Tower23 -/

namespace C4EvenTheory.Tower23

private theorem model (H t x y : Nat) :
    stack H t x y = TowerGate.stack false 2 H t x y := by
  ext i z
  · rfl
  · rfl
  · simp [stack,TowerGate.stack]

theorem pairedSide (m t x y : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (hx : x ≤ m) (hy : y ≤ m) (c : Fin 6) (allowed : c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (stack (2*m) t x y) c 3) := by
  rw [model]
  exact TowerGate.pairedSide (.inr rfl) m t x y high pos fit hx hy c allowed

theorem highFive (m t x : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t+2 ≤ m)
    (hx : x ≤ m) : WinFor false (exchange (stack (2*m) t x (m-1)) 5 3) := by
  rw [model]
  exact TowerGate.highFive (.inr rfl) m t x high pos fit hx

theorem side (m t : Nat) (high : 4 ≤ m) (pos : 1 ≤ t) (fit : t < m)
    (c : Fin 6) (ne : c ≠ 3) (allowed : t = 1 ∨ c = 0 ∨ c = 2 ∨ c = 4) :
    WinFor false (exchange (spine (2*m) t) c 3) := by
  rw [←base]
  rw [model]
  exact TowerGate.side (.inr rfl) m t high pos fit c ne allowed

theorem pairedFinish (m x y : Nat) (high : 4 ≤ m) (hx : x ≤ m) (hy : y < m)
    (ne : y ≠ 1) : WinFor false (exchange (stack (2*m) (m-1) x y) 3 5) := by
  rw [model]
  exact TowerGate.pairedFinish (.inr rfl) m x y high hx hy ne

theorem finish (m : Nat) (high : 4 ≤ m) :
    WinFor false (exchange (spine (2*m) (m-1)) 3 5) := by
  rw [←base]
  exact pairedFinish m 0 0 high (by omega) (by omega) (by omega)

end C4EvenTheory.Tower23

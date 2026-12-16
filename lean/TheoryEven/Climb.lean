import TheoryEven.Towers
import TheoryEven.Wings

/-! ## TowerTwo -/

/-!
When Black closes the central file with just one ordinary pair on the
right edge, White puts a second White stone there. Pair file 1 until
first contact elsewhere. The four contacts lead to a common diagonal
on files 2 through 5. A Black diagonal one step higher is harmless.
-/
namespace C4EvenTheory.Tower
open Matching

/-- With White at the bottom of file 2, Black may occupy row zero of file 3. -/
def twoDark (edge : Bool) (c y : Nat) : Prop :=
  if c = 3 then y % 2 = 1 ∨ (edge = true ∧ y = 0)
  else if c = 5 then y = 0 ∨ (4 ≤ y ∧ y % 2 = 0) ∨ (edge = true ∧ y = 3)
  else (y % 2 = 0 ∨ (y = 1 ∧ (c = 0 ∨ c = 2 ∨ c = 4))) ∧
    ¬ (edge = true ∧ c = 2 ∧ y = 0)

private theorem onlyHigher {edge : Bool} {cs : Fin 4 → File} {off : Fin 4 → Nat}
    {z : Nat} (pat : Pattern cs off)
    (line : ∀ i, twoDark edge (cs i).val (z + off i)) :
    z = 3 ∧ (∀ i, (cs i).val = 2 + i.val) ∧ (∀ i, off i = 3 - i.val) := by
  have v3 : (3 : Fin 4).val = 3 := rfl
  have a := line 0
  have b := line 1
  have c := line 2
  have d := line 3
  rcases pat with ⟨same, up⟩ | ⟨cols, slopes⟩
  · rw [same 1] at b
    rw [same 2] at c
    rw [same 3] at d
    by_cases e : (cs 0).val = 3
    · simp [twoDark,e,up] at a b c; omega
    by_cases f : (cs 0).val = 5 <;> simp [twoDark,e,f,up] at a b c d <;> omega
  have lim := cols 3
  have cases : (cs 0).val = 0 ∨ (cs 0).val = 1 ∨ (cs 0).val = 2 := by omega
  rw [cols 1] at b
  rw [cols 2] at c
  rw [cols 3] at d
  rcases slopes with flat|up|dn
  · rcases cases with e|e|e <;> cases edge <;> simp [twoDark,e,flat,v3] at a b c d <;> omega
  · rcases cases with e|e|e <;> cases edge <;> simp [twoDark,e,up,v3] at a b c d <;> omega
  · rcases cases with e|e|e <;> simp [twoDark,e,dn,v3] at a b c d
    · omega
    · omega
    exact ⟨by omega,fun i => by rw [cols i,e],dn⟩

def twoFits (edge : Bool) (b : Board 6) (i : File) : Prop :=
  b.ht i ≤ b.h ∧ b.h % 2 = b.ht i % 2 ∧ (i = 2 → b.ht i ≤ 2) ∧
    ∀ y, y < b.h → (filled b).stone i y = false → twoDark edge i.val y

theorem twoScript {b : Board 6} (edge : Bool) (high : 8 ≤ b.h)
    (ok : ∀ i, twoFits edge b i) : Script b (fun _ => b.h) := by
  have bd : Bits.Bounds b (fun _ => b.h) :=
    fun i => ⟨(ok i).1, Nat.le_refl _, (ok i).2.1⟩
  have diag (i : File) (j : Fin 4) (eq : i.val = 2 + j.val) :
      (filled b).stone i (2 + (3 - j.val)) = true := by
    cases h : (filled b).stone i (2 + (3 - j.val))
    case true => rfl
    have u := (ok i).2.2.2 _ (by omega) h
    have j4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases j4 with f|f|f|f <;> simp [twoDark,eq,f] at u
  have shield : Bits.Shield b (fun _ => b.h) := by
    refine ⟨bd,?_,?_,?_,fun _ e => False.elim (Nat.lt_irrefl _ e)⟩
    · rintro ⟨cs,off,z,pat,cells⟩
      have sub : Below b (filled b) := below_capped (fun i => (ok i).1)
      obtain ⟨eq,cols,dn⟩ := onlyHigher pat fun i => (ok _).2.2.2 _ (cells i).1
        ((sub.agree _ _ (cells i).2.1).symm.trans (cells i).2.2)
      have ht := (cells 0).2.1
      have lim := (ok (cs 0)).2.2.1 (Fin.ext (cols 0))
      omega
    · intro cs off z pat cells
      obtain ⟨eq,cols,dn⟩ := onlyHigher pat fun i => (ok _).2.2.2 _ (cells i).1 (cells i).2.2
      refine ⟨by omega,fun i => ?_⟩
      rw [eq,dn]
      exact diag _ _ (cols i)
    · let cs := fun j : Fin 4 => (⟨2+j.val,by omega⟩ : File)
      refine ⟨cs, fun j => 3-j.val, 2, .inr ⟨fun _ => rfl,.inr (.inr fun _ => rfl)⟩,
        fun i => ⟨by simp only [capped]; omega, by simp only [capped]; omega,diag _ i rfl⟩⟩
  have cut : raiseCut b (fun _ => b.h) b.h = fun _ => b.h := by funext i; simp [raiseCut]
  simpa only [cut, show raise b b.h = b from rfl] using ofShield (H := b.h) shield (Nat.le_refl _) rfl fun h => False.elim (h rfl)

private def start (m x : Nat) := exchange (stack (2*m) (m-1) x 1) 3 5

private theorem files (i : File) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide +kernel

variable {m x : Nat}

private theorem stop0 (high : 4 ≤ m) (hx : x ≤ m) :
    Script (exchange (start m x) 0 5) (fun _ => 2*m) := by
  apply twoScript false (by change 8 ≤ 2*m; omega)
  intro i
  rcases files i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [twoFits,twoDark,filled,capped,start,exchange,play,stack,show (3 : File).val = 3 from rfl,
      show (4 : File).val = 4 from rfl,show (5 : File).val = 5 from rfl] <;>
    (repeat' apply And.intro) <;> intros <;> (try split at *) <;> omega

private def active (i : File) : Bool := i == 0 || i == 2 || i == 4 || i == 5
private def pair (k i : File) : Bool := i == 0 || i == k

private def next (b : Board 6) (k : File) (side : Bool) : Board 6 :=
  if side then exchange b k 0 else exchange b 0 k

private def moves (a d k : File) : Prop :=
  (a = 2 ∧ d = 5 ∧ k = 2) ∨ (a = 4 ∧ d = 5 ∧ k = 4) ∨ (a = 5 ∧ d = 2 ∧ k = 2)

private def short (edge : Bool) (b : Board 6) (i : File) : Prop :=
  b.ht i ≤ 4 ∧ b.ht i % 2 = 0 ∧ (i = 2 → b.ht i ≤ 2) ∧
    ∀ y : Fin 4, (filled b).stone i y.val = false → twoDark edge i.val y.val

set_option synthInstance.maxSize 1024 in
private theorem low {a d k : File} (valid : moves a d k) (side : Bool) (i : File)
    (n : i ≠ 1) (p : i ≠ 3) :
    short (a == 5) (next (exchange (start 4 0) a d) k side) i := by
  rcases valid with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    revert side i <;> unfold short twoDark <;> decide +kernel

private theorem outside {a d k : File} (side : Bool) (i : File) (n : i ≠ 1) (p : i ≠ 3) :
    let u := next (exchange (start m x) a d) k side
    let v := next (exchange (start 4 0) a d) k side
    u.ht i = v.ht i ∧ ∀ y, (filled u).stone i y = (filled v).stone i y := by
  cases side <;> simp [next,filled,capped,start,exchange,play,stack,n,p]

private theorem ending (high : 4 ≤ m) (hx : x ≤ m) {a d k : File} (valid : moves a d k)
    (side : Bool) (i : File) :
    twoFits (a == 5) (next (exchange (start m x) a d) k side) i := by
  have tall : (next (exchange (start m x) a d) k side).h = 2*m := by cases side <;> rfl
  by_cases fixed : i = 1 ∨ i = 3
  · have ne : i ≠ a ∧ i ≠ d ∧ i ≠ k ∧ i ≠ 0 := by
      rcases valid with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        rcases fixed with rfl | rfl <;> decide
    obtain ⟨a',d',k',o⟩ := ne
    have eq : twoFits (a == 5) (next (exchange (start m x) a d) k side) i =
        twoFits (a == 5) (start m x) i := by
      cases side <;> simp [twoFits,next,filled,capped,exchange,play,a',d',k',o]
    rw [eq]
    rcases fixed with rfl | rfl <;>
      simp [twoFits,twoDark,filled,capped,start,exchange,play,stack,show (3 : File).val = 3 from rfl] <;>
      (repeat' apply And.intro) <;> intros <;> (try split at *) <;> omega
  obtain ⟨n,p⟩ := not_or.mp fixed
  obtain ⟨lim,par,two,ink⟩ := low valid side i n p
  obtain ⟨ht,e⟩ := outside (m := m) (x := x) (a := a) (d := d) (k := k) side i n p
  unfold twoFits
  rw [ht,tall]
  refine ⟨by omega, by omega, two, ?_⟩
  intro y _ h
  rw [e] at h
  by_cases lt : y < 4
  · exact ink ⟨y,lt⟩ h
  have away : i.val ≠ 3 := fun h => p (Fin.ext h)
  simp [filled,capped,show ¬ y < (next (exchange (start 4 0) a d) k side).ht i by omega,par] at h
  by_cases f : i.val = 5 <;> simp [twoDark,away,f,h] <;> omega

private theorem cross (high : 4 ≤ m) (hx : x ≤ m) {a d k : File} (valid : moves a d k) :
    Contact (start m x) active (waitCut (start m x) active (fun _ => 2*m)) a := by
  let b := exchange (start m x) a d
  have params : active d = true ∧ a ≠ d ∧ Free (start m x) a ∧ Free (start m x) d ∧
      k ≠ 0 ∧ Free b 0 ∧ Free b k ∧ active k = true := by
    unfold b
    rcases valid with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [active,Free,start,exchange,play,stack] <;> omega
  obtain ⟨ad,ne,fa,fd,nk,fz,fk,ak⟩ := params
  have left : ∀ i, twoFits (a == 5) (exchange b 0 k) i := ending high hx valid false
  have right : ∀ i, twoFits (a == 5) (exchange b k 0) i := ending high hx valid true
  have pref : Script b (waitCut b (pair k) (fun _ => 2*m)) := by
    have z : pair k 0 = true := by simp [pair]
    have p : pair k k = true := by simp [pair]
    refine compose (pair k) (fun _ => 2*m) ⟨0,z⟩ ?_ ?_
    · intro i off
      simp [pair] at off
      have h := (left i).1
      have par := (left i).2.1
      simp only [exchange,play,ite_eq_right off.1,ite_eq_right off.2] at h par
      exact ⟨h, Nat.le_refl _, par,fun f => False.elim (Nat.lt_irrefl _ f)⟩
    · intro i on
      simp [pair] at on
      rcases on with rfl|rfl
      · refine ⟨k,p,Ne.symm nk,fz,fk,_,twoScript _ (by change 8 ≤ 2*m; omega) left,?_⟩
        intro j j0 jk
        simp [waitCut,pair,j0,jk]
        exact Nat.le_refl _
      · refine ⟨0,z,nk,fk,fz,_,twoScript _ (by change 8 ≤ 2*m; omega) right,?_⟩
        intro j jk j0
        simp [waitCut,pair,j0,jk]
        exact Nat.le_refl _
  refine ⟨d,ad,ne,fa,fd,_,pref,?_⟩
  intro i ia id
  have e : b.ht i = (start m x).ht i := by simp [b,exchange,play,ia,id]
  cases f : active i
  · have n : pair k i = false := by
      have u : i ≠ 0 := fun h => by subst i; contradiction
      have v : i ≠ k := fun h => by subst i; rw [ak] at f; contradiction
      simp [pair,u,v]
    simp [waitCut,f,n]
  simp only [waitCut,f,ite_true]
  rw [←e]
  apply pref.lo

/-- One pair in file 5, any number of prior pairs in file 1, then Black
    fills file 3. White replies in file 5 and now wins against every attack. -/
theorem twoFinish (m x : Nat) (high : 4 ≤ m) (hx : x ≤ m) :
    WinFor false (exchange (stack (2*m) (m-1) x 1) 3 5) := by
  change WinFor false (start m x)
  apply Script.win
  refine compose active (fun _ => 2*m) ⟨0,rfl⟩ ?_ ?_
  · intro i off
    rcases files i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [active] at off
    all_goals
      simp [Local,start,exchange,play,stack]
      omega
  intro i on
  simp [active] at on
  rcases on with ((rfl|rfl)|rfl)|rfl
  · refine ⟨5,rfl,by decide,?_,?_,_,stop0 high hx,?_⟩
    · change 1 < 2*m; omega
    · change 3 < 2*m; omega
    intro j j0 j5
    unfold waitCut
    split
    · have h := (stop0 high hx).lo j
      simpa only [exchange,play,ite_eq_right j0,ite_eq_right j5] using h
    · exact Nat.le_refl _
  · exact cross high hx (d := 5) (k := 2) (.inl ⟨rfl,rfl,rfl⟩)
  · exact cross high hx (d := 5) (k := 4) (.inr (.inl ⟨rfl,rfl,rfl⟩))
  · exact cross high hx (d := 2) (k := 2) (.inr (.inr ⟨rfl,rfl,rfl⟩))

end C4EvenTheory.Tower

/-! ## Race -/

/-!
A race between files 2 and 4. A Black four across 2,3,4,5 would have to use
both row H−4 in file 2 and row H−2 in file 4. When either of those cells
is two slots above the next attack, switch the phase of both files. When
one of the two cells goes to White, switch back on the next attack there.
-/
namespace C4EvenTheory.Race
open Tower Book
set_option maxHeartbeats 3000000

variable {b q : Board 6} {c d i : File} {u : Nat}

def Lit (b : Board 6) (c : File) := ∀ y, y+1 = b.ht c → b.stone c y = true

structure Short (b : Board 6) (c : File) : Prop where
  end2 : ∀ y, y+2 = b.ht c → b.stone c y = true ∨ b.stone c (y+1) = true
  any3 : ∀ y, y+3 ≤ b.ht c →
    b.stone c y = true ∨ b.stone c (y+1) = true ∨ b.stone c (y+2) = true

private theorem short_step (s : Short b i) (edge : c = i → c ≠ d → Lit b c) :
    Short (exchange b c d) i := by
  by_cases ci : c = i
  · subst i
    by_cases cd : c = d
    · subst d
      constructor
      · intro y eq
        simp [exchange,play] at eq ⊢
        subst y
        simp
      · intro y le
        simp [exchange,play] at le
        by_cases hi : y+3 ≤ b.ht c
        · simpa [exchange,play,show y ≠ b.ht c by omega,show y+1 ≠ b.ht c by omega,
            show y+2 ≠ b.ht c by omega,show y+1 ≠ b.ht c+1 by omega,
            show y+2 ≠ b.ht c+1 by omega,show y ≠ b.ht c+1 by omega] using s.any3 y hi
        by_cases a : y+2 = b.ht c
        · have v := s.end2 y a
          simp [exchange,play,←a] at *
          exact v.imp_left Or.inr
        · right;right
          simp [exchange,play,show y+2 = b.ht c+1 by omega]
    · constructor
      · intro y eq
        simp [exchange,play,cd] at eq
        left
        simpa [exchange,play,cd,show y ≠ b.ht c by omega] using edge rfl cd y (by omega)
      · intro y le
        simp [exchange,play,cd] at le
        by_cases a : y+2 = b.ht c
        · have v := s.end2 y a
          simp [exchange,play,cd,←a] at *
          exact v
        · simpa [exchange,play,cd,show y ≠ b.ht c by omega,show y+1 ≠ b.ht c by omega,a]
            using s.any3 y (by omega)
  by_cases di : i = d
  · subst d
    have ne := Ne.symm ci
    constructor
    · intro y eq
      simp [exchange,play,ne] at eq
      right; simp [exchange,play,ne,show y+1 = b.ht i by omega]
    · intro y le
      simp [exchange,play,ne] at le
      by_cases a : y+2 = b.ht i
      · right;right; simp [exchange,play,ne,a]
      · simpa [exchange,play,ne,show y ≠ b.ht i by omega,show y+1 ≠ b.ht i by omega,a]
          using s.any3 y (by omega)
  constructor
  · simpa [exchange,play,Ne.symm ci,di] using s.end2
  · simpa [exchange,play,Ne.symm ci,di] using s.any3

def Covered (b : Board 6) (c : File) (n : Nat) :=
    ∃ y, y+n=b.h ∧ y < b.ht c ∧ b.stone c y = true

def Zone (b : Board 6) :=
  (b.ht 2 % 2 = 0 ∧ b.ht 4 % 2 = 0 ∧ b.ht 2 + 6 ≤ b.h ∧ b.ht 4 + 4 ≤ b.h ∧
   Lit b 2 ∧ Lit b 4) ∨
  (b.ht 2 % 2 = 1 ∧ b.ht 4 % 2 = 1 ∧ b.ht 2 + 3 ≤ b.h ∧ b.ht 4 + 1 ≤ b.h ∧
   (b.ht 2 + 3 = b.h → Lit b 2) ∧ (b.ht 4 + 1 = b.h → Lit b 4)) ∨
  (b.ht 2 % 2 = 0 ∧ b.ht 4 % 2 = 0 ∧ (Covered b 2 4 ∨ Covered b 4 2) ∧
   (b.ht 2 = b.h → Lit b 2))

def Alternates (b : Board 6) (c : File) :=
  b.ht c % 2 = 0 ∧ ∀ y, y < b.ht c → (b.stone c y = false ↔ y%2 = 0)

structure Good (b : Board 6) : Prop where
  high : 8 ≤ b.h
  ev : b.h % 2 = 0
  bound : ∀ i, b.ht i ≤ b.h
  fixed3 : b.ht 3 = b.h
  fixed5 : b.ht 5 = b.h
  col0 : Alternates b 0
  col1 : Alternates b 1
  col3 : ∀ y, 0 < y → y < b.h → (b.stone 3 y = false ↔ y%2 = 1 ∧ y+1 < b.h)
  col5 : ∀ y, y < b.h → (b.stone 5 y = false ↔ y%2 = 0 ∨ y+1 = b.h)
  short2 : Short b 2
  short4 : Short b 4
  stage : Zone b
  bottom : b.stone 3 0 = false → 0 < b.ht 2 ∧ b.stone 2 0 = true

private theorem alt_step (s : Alternates b i) (edge : c = i ↔ d = i) :
    Alternates (exchange b c d) i := by
  rcases s with ⟨ev,ink⟩
  by_cases e : c = i
  · have f := edge.mp e
    subst c; subst d
    simp only [Alternates,exchange,play,ite_true,true_and]
    refine ⟨by omega,fun y le => ?_⟩
    split
    · simp;omega
    split
    · simp;omega
    exact ink y (by omega)
  have f := mt edge.mpr e
  simpa [Alternates,exchange,play,Ne.symm e,Ne.symm f] using And.intro ev ink

private theorem keep (s : Good b)
    (c3 : c ≠ 3) (c5 : c ≠ 5) (d3 : d ≠ 3) (d5 : d ≠ 5)
    (zero : c = 0 ↔ d = 0) (one : c = 1 ↔ d = 1)
    (fc : Free b c) (fd : Free (play b c false) d)
    (edge : c ≠ d → Lit b c) (next : Zone (exchange b c d)) :
    Good (exchange b c d) := by
  refine ⟨s.high,s.ev,?_,?_,?_,alt_step s.col0 zero,alt_step s.col1 one,?_,?_,
    short_step s.short2 (fun _ => edge),short_step s.short4 (fun _ => edge),next,?_⟩
  · intro i
    have lim := s.bound i
    unfold Free at fc fd
    simp only [exchange,play] at fd ⊢
    split
    · next eq => subst i; omega
    split
    · next eq => subst i;omega
    · exact lim
  · simpa [exchange,play,Ne.symm c3,Ne.symm d3] using s.fixed3
  · simpa [exchange,play,Ne.symm c5,Ne.symm d5] using s.fixed5
  · simpa [exchange,play,Ne.symm c3,Ne.symm d3] using s.col3
  · simpa [exchange,play,Ne.symm c5,Ne.symm d5] using s.col5
  · intro mark
    have sub : Below b (exchange b c d) := (below_play ..).trans (below_play ..)
    obtain ⟨ht,white⟩ := s.bottom (by simpa [exchange,play,Ne.symm c3,Ne.symm d3] using mark)
    exact ⟨Nat.lt_of_lt_of_le ht (sub.le 2), (sub.agree _ _ ht).symm.trans white⟩


private theorem light (b : Board 6) (c d : File) : Lit (exchange b c d) d := by
  intro y e
  unfold exchange at *
  simp only [play,ite_true,true_and] at *
  simp [Nat.add_right_cancel e]

private theorem covered_up (a : Covered b i u) (c d : File) :
    Covered (exchange b c d) i u := by
  have sub : Below b (exchange b c d) := (below_play ..).trans (below_play ..)
  obtain ⟨y,e,h,v⟩ := a
  exact ⟨y,e,Nat.lt_of_lt_of_le h (sub.le _),(sub.agree _ _ h).symm.trans v⟩

private theorem side (g : Good b) (f : Free b c) (side : c = 0 ∨ c = 1) :
    ∃ d, Free (play b c false) d ∧ Good (exchange b c d) := by
  have e := g.ev
  have ev : b.ht c % 2 = 0 := by rcases side with rfl|rfl;exact g.col0.1;exact g.col1.1
  have l : Free (play b c false) c := by simp [Free,play] at *;omega
  refine ⟨c,l,keep g (by rcases side with rfl|rfl <;> decide) (by rcases side with rfl|rfl <;> decide) (by rcases side with rfl|rfl <;> decide) (by rcases side with rfl|rfl <;> decide) Iff.rfl Iff.rfl f l
    (fun ne => (ne rfl).elim) ?_⟩
  simpa [Zone,Lit,Covered,exchange,play,show (2:File) ≠ c by rcases side with rfl|rfl <;> decide,
    show (4:File) ≠ c by rcases side with rfl|rfl <;> decide] using g.stage

private theorem move2 (g : Good b) (f : Free b 2) :
    ∃ d, Free (play b 2 false) d ∧ Good (exchange b 2 d) := by
  have e := g.ev
  have l := f
  unfold Free at l
  have same (h : b.ht 2 + 1 < b.h) (z : Zone (exchange b 2 2)) :
      ∃ d, Free (play b 2 false) d ∧ Good (exchange b 2 d) :=
    ⟨2,by simpa [Free,play],keep g (by decide) (by decide) (by decide) (by decide)
      Iff.rfl Iff.rfl f (by simpa [Free,play]) (fun ne => (ne rfl).elim) z⟩
  have cross (h : b.ht 4 < b.h) (lit : Lit b 2) (z : Zone (exchange b 2 4)) :
      ∃ d, Free (play b 2 false) d ∧ Good (exchange b 2 d) :=
    ⟨4,by simpa [Free,play],keep g (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) f (by simpa [Free,play]) (fun _ => lit) z⟩
  rcases g.stage with ⟨p,q,i,j,v,w⟩|⟨p,q,i,j,v,w⟩|⟨p,q,cov,_⟩
  · by_cases split : b.ht 2 + 6 = b.h
    · apply cross (by omega) v
      right;left
      exact ⟨by simp [exchange,play];omega,by simp [exchange,play];omega,
        by simp [exchange,play];omega,by simp [exchange,play];omega,
        by simp [exchange,play];omega,fun _ => light _ _ _⟩
    apply same (by omega)
    left
    exact ⟨by simp [exchange,play];omega,by simpa [exchange,play],
      by simp [exchange,play];omega,by simpa [exchange,play],light _ _ _,by simpa [Lit,exchange,play]⟩
  · by_cases split : b.ht 2 + 3 = b.h
    · apply cross (by omega) (v split)
      right;right
      refine ⟨by simp [exchange,play];omega,by simp [exchange,play];omega,.inl ?_,
        by simp [exchange,play];omega⟩
      apply covered_up
      exact ⟨b.ht 2 - 1,by have := g.high;omega,by have := g.high;omega,
        v split _ (by have := g.high;omega)⟩
    apply same (by omega)
    right;left
    exact ⟨by simp [exchange,play];omega,by simpa [exchange,play],by simp [exchange,play];omega,
      by simpa [exchange,play],fun _ => light _ _ _,by simpa [Lit,exchange,play]⟩
  · apply same (by omega)
    right;right
    exact ⟨by simp [exchange,play];omega,by simpa [exchange,play],
      cov.imp (fun h => covered_up h ..) (fun h => covered_up h ..),fun _ => light _ _ _⟩

private theorem move4 (g : Good b) (f : Free b 4) :
    ∃ d, Free (play b 4 false) d ∧ Good (exchange b 4 d) := by
  have e := g.ev
  have l := f
  unfold Free at l
  have same (h : b.ht 4 + 1 < b.h) (z : Zone (exchange b 4 4)) :
      ∃ d, Free (play b 4 false) d ∧ Good (exchange b 4 d) :=
    ⟨4,by simpa [Free,play],keep g (by decide) (by decide) (by decide) (by decide)
      Iff.rfl Iff.rfl f (by simpa [Free,play]) (fun ne => (ne rfl).elim) z⟩
  have cross (h : b.ht 2 < b.h) (lit : Lit b 4) (z : Zone (exchange b 4 2)) :
      ∃ d, Free (play b 4 false) d ∧ Good (exchange b 4 d) :=
    ⟨2,by simpa [Free,play],keep g (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) f (by simpa [Free,play]) (fun _ => lit) z⟩
  rcases g.stage with ⟨p,q,i,j,v,w⟩|⟨p,q,i,j,v,w⟩|⟨p,q,cov,last⟩
  · by_cases split : b.ht 4 + 4 = b.h
    · apply cross (by omega) w
      right;left
      exact ⟨by simp [exchange,play];omega,by simp [exchange,play];omega,
        by simp [exchange,play];omega,by simp [exchange,play];omega,fun _ => light _ _ _,
        by simp [exchange,play];omega⟩
    apply same (by omega)
    left
    exact ⟨by simpa [exchange,play],by simp [exchange,play];omega,
      by simpa [exchange,play],by simp [exchange,play];omega,by simpa [Lit,exchange,play],light _ _ _⟩
  · by_cases split : b.ht 4 + 1 = b.h
    · apply cross (by omega) (w split)
      right;right
      refine ⟨by simp [exchange,play];omega,by simp [exchange,play];omega,.inr ?_,fun _ => light _ _ _⟩
      apply covered_up
      exact ⟨b.ht 4 - 1,by have := g.high;omega,by have := g.high;omega,
        w split _ (by have := g.high;omega)⟩
    apply same (by omega)
    right;left
    exact ⟨by simpa [exchange,play],by simp [exchange,play];omega,by simpa [exchange,play],
      by simp [exchange,play];omega,by simpa [Lit,exchange,play],fun _ => light _ _ _⟩
  · apply same (by omega)
    right;right
    exact ⟨by simpa [exchange,play],by simp [exchange,play];omega,
      cov.imp (fun h => covered_up h ..) (fun h => covered_up h ..),by simpa [Lit,exchange,play]⟩


private theorem files (c : File) : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by
  revert c;decide

private theorem fullWin (g : Good b) (full : ∀ c, b.ht c = b.h) : WinFor false b := by
  have high := g.high
  have ev := g.ev
  have endgame : (Covered b 2 4 ∨ Covered b 4 2) ∧ Lit b 2 := by
    rcases g.stage with ⟨_,_,i,_⟩|⟨_,_,i,_⟩|⟨_,_,cov,lit⟩
    · have := full 2;omega
    · have := full 2;omega
    · exact ⟨cov,lit (full 2)⟩
  have a (y : Nat) (hy : y < b.h) : b.stone 0 y = false ↔ y%2 = 0 :=
    g.col0.2 y (by rw [full];exact hy)
  have d (y : Nat) (hy : y < b.h) : b.stone 1 y = false ↔ y%2 = 0 :=
    g.col1.2 y (by rw [full];exact hy)
  have turn {y : Bool} (n : y ≠ false) : y = true := by cases y; exact (n rfl).elim; rfl
  apply WinFor.terminal
  · refine ⟨fun i => ⟨i.val,by omega⟩,fun _ => 0,b.h-1,
      .inr ⟨fun i => (Nat.zero_add i.val).symm,.inl fun _ => rfl⟩,fun i => ⟨by simp;omega,by simp [full];omega,?_⟩⟩
    have four : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases four with rfl|rfl|rfl|rfl
    · exact turn fun z => by have := (a (b.h-1) (by omega)).mp z; omega
    · exact turn fun z => by have := (d (b.h-1) (by omega)).mp z; omega
    · exact endgame.2 (b.h-1) (by rw [full];omega)
    · exact turn fun z => by have := (g.col3 (b.h-1) (by omega) (by omega)).mp z;omega
  · rintro ⟨cs,o,z,pat,cells⟩
    have h0 := cells 0
    have h1 := cells 1
    have h2 := cells 2
    have h3 := cells 3
    rcases pat with ⟨same,up⟩|⟨inc,dir⟩
    · generalize hh : cs 0 = c at h0
      rw [same 1,hh,up 1] at h1
      rw [same 2,hh,up 2] at h2
      rw [up 0] at h0
      change z+0 < b.h ∧ z+0 < b.ht c ∧ b.stone c (z+0) = false at h0
      change z+1 < b.h ∧ z+1 < b.ht c ∧ b.stone c (z+1) = false at h1
      change z+2 < b.h ∧ z+2 < b.ht c ∧ b.stone c (z+2) = false at h2
      rcases files c with rfl|rfl|rfl|rfl|rfl|rfl
      · have := (a _ h0.1).mp h0.2.2;have := (a _ h1.1).mp h1.2.2;omega
      · have := (d _ h0.1).mp h0.2.2;have := (d _ h1.1).mp h1.2.2;omega
      · have t := g.short2.any3 z (by omega)
        simp [Nat.add_zero] at h0
        simp [h0.2.2,h1.2.2,h2.2.2] at t
      · have := (g.col3 _ (by omega) h1.1).mp h1.2.2
        have := (g.col3 _ (by omega) h2.1).mp h2.2.2;omega
      · have t := g.short4.any3 z (by omega)
        simp [Nat.add_zero] at h0
        simp [h0.2.2,h1.2.2,h2.2.2] at t
      · have := (g.col5 _ h0.1).mp h0.2.2;have := (g.col5 _ h1.1).mp h1.2.2;omega
    have u : (cs 1).val = (cs 0).val + 1 := inc 1
    have v : (cs 2).val = (cs 0).val + 2 := inc 2
    have w : (cs 3).val = (cs 0).val + 3 := inc 3
    -- The central stone in row zero may also be Black. A flat four
    -- then meets White in file 2, while a falling four meets White in 0.
    have centre (i : Fin 4) (eq : cs i = 3) : (z+o i)%2 = 1 ∧ z+o i+1 < b.h := by
      have ci := cells i
      rw [eq] at ci
      refine (g.col3 _ ?_ ci.1).mp ci.2.2
      apply Classical.byContradiction
      intro bad
      have mark : b.stone 3 0 = false := by simpa [show z+o i = 0 by omega] using ci.2.2
      have white := (g.bottom mark).2
      have k : (cs i).val = 3 := by rw [eq];rfl
      have := inc i
      rcases dir with flat|rise|fall
      · let j : Fin 4 := ⟨2-(cs 0).val,by omega⟩
        have same : cs j = 2 := Fin.ext (by rw [inc j];change (cs 0).val + (2-(cs 0).val) = 2;omega)
        have sj := (cells j).2.2
        rw [same,flat j,show z = 0 by omega] at sj
        exact Bool.noConfusion (sj.symm.trans white)
      · have := rise i;omega
      · have := fall i
        have start : cs 0 = 0 := Fin.ext (by change _=0;omega)
        have off : o 0 = 3 := fall 0
        rw [start,off] at h0
        have := (a _ h0.1).mp h0.2.2
        omega
    have parity (i j : Fin 4) (e : j.val = i.val + 2) :
        (z+o i)%2 = (z+o j)%2 := by
      rcases dir with flat|rise|fall
      · rw [flat i,flat j]
      · rw [rise i,rise j];omega
      · rw [fall i,fall j];omega
    rcases (show (cs 0).val = 0 ∨ (cs 0).val = 1 ∨ (cs 0).val = 2 by omega) with left|mid|right
    · rw [show cs 1 = 1 from Fin.ext (by change _=1;omega)] at h1
      rw [show cs 3 = 3 from Fin.ext (by change _=3;omega)] at h3
      have := (d _ h1.1).mp h1.2.2
      have := centre 3 (Fin.ext (by change _=3;omega))
      have := parity 1 3 rfl; omega
    · rw [show cs 0 = 1 from Fin.ext mid] at h0
      rw [show cs 2 = 3 from Fin.ext (by change _=3;omega)] at h2
      have := (d _ h0.1).mp h0.2.2
      have := centre 2 (Fin.ext (by change _=3;omega))
      have := parity 0 2 rfl; omega
    rw [show cs 0 = 2 from Fin.ext right] at h0
    rw [show cs 1 = 3 from Fin.ext (by change _=3;omega)] at h1
    rw [show cs 2 = 4 from Fin.ext (by change _=4;omega)] at h2
    rw [show cs 3 = 5 from Fin.ext (by change _=5;omega)] at h3
    have := centre 1 (Fin.ext (by change _=3;omega))
    have := (g.col5 _ h3.1).mp h3.2.2
    have := parity 1 3 rfl
    have ends : z+o 0+4=b.h ∧ z+o 2+2=b.h := by
      rcases dir with flat|rise|fall
      · have := flat 1;have := flat 3; omega
      · have f0 : o 0 = 0 := rise 0
        have f2 : o 2 = 2 := rise 2
        have f3 : o 3 = 3 := rise 3
        omega
      · have f1 : o 1 = 2 := fall 1
        have f3 : o 3 = 0 := fall 3
        omega
    rcases endgame.1 with ⟨y,len,_,white⟩|⟨y,len,_,white⟩
    · rw [show y=z+o 0 by omega,h0.2.2] at white; contradiction
    · rw [show y=z+o 2 by omega,h2.2.2] at white; contradiction

private def room {w : Nat} (b : Board w) (l : List (Fin w)) :=
  (l.map fun c => b.h - b.ht c).sum

private theorem room_drop {w : Nat} {b : Board w} {c : Fin w} {x : Bool} (f : Free b c)
    (l : List (Fin w)) :
    room (play b c x) l ≤ room b l ∧ (c ∈ l → room (play b c x) l < room b l) := by
  induction l with
  | nil => simp [room]
  | cons i l ih =>
    have less := ih.1
    simp only [room, List.map_cons, List.sum_cons, List.mem_cons] at *
    by_cases eq : i = c
    · subst i
      simp only [play, ite_true] at *
      unfold Free at f
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [play, ite_eq_right eq] at *
      exact ⟨by omega, fun h => Nat.add_lt_add_left (ih.2 (h.resolve_left (Ne.symm eq))) _⟩

theorem Good.win (g : Good b) : WinFor false b := by
  suffices aux : ∀ n q, room q (List.finRange 6) = n → Good q → WinFor false q
    from aux _ b rfl g
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q size ok
    by_cases vacant : ∃ c, Free q c
    · apply attack vacant
      intro c f
      have mov : ∃ d, Free (play q c false) d ∧ Good (exchange q c d) := by
        rcases files c with rfl|rfl|rfl|rfl|rfl|rfl
        · exact side ok f (.inl rfl)
        · exact side ok f (.inr rfl)
        · exact move2 ok f
        · exact (Nat.lt_irrefl _ (ok.fixed3 ▸ (show q.ht 3 < q.h from f))).elim
        · exact move4 ok f
        · exact (Nat.lt_irrefl _ (ok.fixed5 ▸ (show q.ht 5 < q.h from f))).elim
      obtain ⟨d,leg,next⟩ := mov
      apply respond d leg
      apply ih _ _ _ rfl next
      rw [←size]
      exact Nat.lt_trans ((room_drop (x := true) leg _).2 (List.mem_finRange d))
        ((room_drop f _).2 (List.mem_finRange c))
    · exact fullWin ok fun i => Nat.le_antisymm (ok.bound i)
        (Nat.le_of_not_gt fun f => vacant ⟨i,f⟩)


/-- Black took both last cells in file 5. White owns the top cell of
    file 3, and can now use the two switches on files 2 and 4. -/
theorem corner (m x : Nat) (high : 4 ≤ m) (hx : x ≤ m) :
    WinFor false (exchange (exchange (stack (2*m) (m-1) x (m-1)) 5 3) 5 0) := by
  apply Good.win
  constructor
  · change 8 ≤ 2*m; omega
  · change (2*m)%2=0;omega
  · intro c
    rcases files c with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [exchange,play,stack] <;> omega
  · simp [exchange,play,stack];omega
  · simp [exchange,play,stack];omega
  · simp [Alternates,exchange,play,stack];omega
  · simp [Alternates,exchange,play,stack];omega
  · simp [exchange,play,stack]
    intro y _ hy
    omega
  · simp [exchange,play,stack]
    intro y hy
    omega
  · constructor <;> simp [exchange,play,stack]
  · constructor <;> simp [exchange,play,stack]
  · left;simp [Lit,exchange,play,stack];omega
  · simp [exchange,play,stack]

end C4EvenTheory.Race

/-! ## Tower32Ends -/

/-!
The mirrored 2322 position has White at (2,0). This removes the rising
Black diagonal through (5,3). When file 3 ends with one pair on file 5,
a single exchange of 2 with 5 suffices to force a descending White four.
If file 5 instead runs out just as the tower does, use the race on 2,4.
-/
namespace C4EvenTheory.Tower32
open Matching

private theorem files (i : File) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide +kernel

private def start (m x : Nat) := exchange (stack (2*m) (m-1) x 1) 3 5

private theorem pair (m x : Nat) (high : 4 ≤ m) (hx : x ≤ m)
    (a d : File) (valid : a = 2 ∧ d = 5 ∨ a = 5 ∧ d = 2) :
    Script (exchange (start m x) a d) (fun _ => 2*m) := by
  apply Tower.twoScript true (by change 8 ≤ 2*m; omega)
  intro i
  rcases valid with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases files i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Tower.twoFits,Tower.twoDark,filled,capped,start,exchange,play,stack,
      show (3 : File).val = 3 from rfl, show (4 : File).val = 4 from rfl,
      show (5 : File).val = 5 from rfl] <;>
    (repeat' apply And.intro) <;> intros <;> (try split at *) <;> omega

theorem twoFinish (m x : Nat) (high : 4 ≤ m) (hx : x ≤ m) :
    WinFor false (exchange (stack (2*m) (m-1) x 1) 3 5) := by
  change WinFor false (start m x)
  let active := fun i : File => i == 2 || i == 5
  apply Script.win
  refine compose active (fun _ => 2*m) ⟨2,rfl⟩ ?_ ?_
  · intro i off
    rcases files i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [active] at off
    all_goals simp [Local,start,exchange,play,stack] <;> omega
  intro i on
  simp [active] at on
  rcases on with rfl|rfl
  · refine ⟨5,rfl,by decide,?_,?_,_,pair m x high hx 2 5 (.inl ⟨rfl,rfl⟩),?_⟩
    · change 1 < 2*m; omega
    · change 3 < 2*m; omega
    intro j j2 j5
    simp [waitCut,active,j2,j5]
  · refine ⟨2,rfl,by decide,?_,?_,_,pair m x high hx 5 2 (.inr ⟨rfl,rfl⟩),?_⟩
    · change 3 < 2*m; omega
    · change 1 < 2*m; omega
    intro j j5 j2
    simp [waitCut,active,j2,j5]

theorem corner (m x : Nat) (high : 4 ≤ m) (hx : x ≤ m) :
    WinFor false (exchange (exchange (stack (2*m) (m-1) x (m-1)) 5 3) 5 2) := by
  apply Race.Good.win
  constructor
  · change 8 ≤ 2*m; omega
  · change (2*m)%2=0;omega
  · intro c
    rcases files c with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [exchange,play,stack] <;> omega
  · simp [exchange,play,stack];omega
  · simp [exchange,play,stack];omega
  · simp [Race.Alternates,exchange,play,stack]
  · simp [Race.Alternates,exchange,play,stack];omega
  · simp [exchange,play,stack];intro y _ hy;omega
  · simp [exchange,play,stack];intro y hy;omega
  · constructor <;> simp [exchange,play,stack] <;> intros <;> omega
  · constructor <;> simp [exchange,play,stack]
  · left;simp [Race.Lit,exchange,play,stack];omega
  · simp [exchange,play,stack]

end C4EvenTheory.Tower32

/-! ## Climb -/

/-! A tower in file 3 and two files 1 and 5 that accept local Black/White
pairs. The proof splits only at their top cells. This separates the geometry
of particular openings from the induction over their three heights. -/
namespace C4EvenTheory.Climb
open Book Tower
abbrev Family := Nat → Nat → Nat → Board 6

structure Plan (m : Nat) (S : Family) (edge : File) : Prop where
  high : 4 ≤ m
  edgeFile : edge=0 ∨ edge=2
  height : ∀ t x y, (S t x y).h = 2*m
  room1 : ∀ t x y, (S t x y).ht 1 = 2*x
  room3 : ∀ t x y, (S t x y).ht 3 = 2*t+1
  room5 : ∀ t x y, (S t x y).ht 5 = 2*y
  sideRoom : ∀ t x y i, i=0 ∨ i=2 ∨ i=4 → (S t x y).ht i ≤ 1
  pair1 : ∀ t x y, exchange (S t x y) 1 1 = S t (x+1) y
  pair3 : ∀ t x y, exchange (S t x y) 3 3 = S (t+1) x y
  pair5 : ∀ t x y, exchange (S t x y) 5 5 = S t x (y+1)
  ordinary : ∀ t x y, 1 ≤ t → t < m → x ≤ m → y ≤ m →
    ∀ i, i=0 ∨ i=2 ∨ i=4 → WinFor false (exchange (S t x y) i 3)
  high5 : ∀ t x, 1 ≤ t → t+2 ≤ m → x ≤ m →
    WinFor false (exchange (S t x (m-1)) 5 3)
  last3 : ∀ x y, x ≤ m → y < m → WinFor false (exchange (S (m-1) x y) 3 5)
  last5 : ∀ x, x ≤ m →
    WinFor false (exchange (exchange (S (m-1) x (m-1)) 5 3) 5 edge)

variable {m : Nat} {S : Family} {e : File}

private theorem Plan.rim (p : Plan m S e) (x : Nat) (hx : x ≤ m) :
    WinFor false (exchange (S (m-1) x (m-1)) 5 3) := by
  have high := p.high
  suffices aux : ∀ n x, m-x = n → x ≤ m →
      WinFor false (exchange (S (m-1) x (m-1)) 5 3) from aux _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k size hk
    let q := S (m-1) k (m-1)
    have space : Free (exchange q 5 3) 5 := by
      simp [q,Free,exchange,play,p.height,p.room5];omega
    apply attack ⟨5,space⟩
    intro c legal
    by_cases wing : c = 1
    · subst c
      simp [Free,exchange,play,q,p.room1,p.height] at legal
      apply respond 1 (by simp [Free,exchange,play,q,p.room1,p.height];omega)
      change WinFor false (exchange (exchange q 5 3) 1 1)
      have swap : exchange (exchange q 5 3) 1 1 = exchange (exchange q 1 1) 5 3 := by
        unfold exchange
        rw [Frontier.commute _ 3 1 true false (by decide),
            Frontier.commute _ 5 1 false false (by decide),
            Frontier.commute _ 3 1 true true (by decide),
            Frontier.commute _ 5 1 false true (by decide)]
      rw [swap,show exchange q 1 1 = _ from p.pair1 _ _ _]
      exact ih _ (by omega) _ rfl (by omega)
    by_cases center : c = 3
    · subst c
      simp [Free,exchange,play,q,p.room3,p.height] at legal;omega
    by_cases last : c = 5
    · subst c
      have lt := p.sideRoom (m-1) k (m-1) e (p.edgeFile.imp_right Or.inl)
      have f : Free (play (exchange q 5 3) 5 false) e := by
        rcases p.edgeFile with rfl|rfl <;> simp [Free,q,exchange,play,p.height] <;> omega
      exact respond e f (p.last5 _ hk)
    have even : c=0 ∨ c=2 ∨ c=4 := by
      rcases six_files c with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
    apply respond 5 (by simp [Free,exchange,play,q,p.height,p.room5,Ne.symm last];omega)
    change WinFor false (exchange (exchange q 5 3) c 5)
    have swap : exchange (exchange q 5 3) c 5 = exchange (exchange q 5 5) c 3 := by
      unfold exchange
      rw [Frontier.commute _ 3 c true false (Ne.symm center),
          Frontier.commute _ 3 5 true true (by decide),Frontier.commute _ c 5 false true last]
    rw [swap,show exchange q 5 5 = _ from p.pair5 _ _ _]
    exact p.ordinary _ _ _ (by omega) (by omega) hk (by omega) _ even

theorem Plan.win (p : Plan m S e) : WinFor false (S 1 0 0) := by
  have high := p.high
  suffices aux : ∀ n t x y, 3*m-(t+x+y) = n → 1 ≤ t → t < m → x ≤ m → y < m →
      WinFor false (S t x y) from aux _ _ _ _ rfl (by omega) (by omega) (by omega) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t x y size lo hi hx hy
    apply attack ⟨3,by rw [Free,p.room3,p.height];omega⟩
    intro c f
    by_cases a : c = 1
    · subst c
      rw [Free,p.room1,p.height] at f
      apply respond 1 (by simp [Free,play,p.room1,p.height];omega)
      change WinFor false (exchange _ 1 1)
      rw [p.pair1]
      exact ih _ (by omega) _ _ _ rfl lo hi (by omega) hy
    by_cases b : c = 3
    · subst c
      by_cases last : t = m-1
      · subst t
        exact respond 5 (by simp [Free,play,p.room5,p.height];omega) (p.last3 x y hx hy)
      apply respond 3 (by simp [Free,play,p.room3,p.height];omega)
      change WinFor false (exchange _ 3 3)
      rw [p.pair3]
      exact ih _ (by omega) _ _ _ rfl (by omega) (by omega) hx hy
    by_cases d : c = 5
    · subst c
      by_cases last : y = m-1
      · subst y
        apply respond 3 (by simp [Free,play,p.room3,p.height];omega)
        by_cases top : t=m-1
        · subst t;exact p.rim x hx
        exact p.high5 t x lo (by omega) hx
      apply respond 5 (by simp [Free,play,p.room5,p.height];omega)
      change WinFor false (exchange _ 5 5)
      rw [p.pair5]
      exact ih _ (by omega) _ _ _ rfl lo hi hx (by omega)
    have even : c=0 ∨ c=2 ∨ c=4 := by
      rcases six_files c with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
    exact respond 3 (by simp [Free,play,p.room3,p.height,Ne.symm b];omega)
      (p.ordinary t x y lo hi hx (by omega) c even)

theorem plan03 (m : Nat) (h : 4 ≤ m) : Plan m (stack (2*m)) 0 := by
  refine ⟨h,Or.inl rfl,fun _ _ _ => rfl,?_,?_,?_,?_,step1 _,step3 _,step5 _,
    fun t x y => pairedSide m t x y h,fun t x => highFive m t x h,?_,
    fun x hx => Race.corner m x h hx⟩
  · intros;simp [stack]
  · intros;simp [stack]
  · intros;simp [stack]
  · rintro t x y c (rfl|rfl|rfl) <;> simp [stack]
  · intro x y hx hy
    by_cases a : y = 1
    · subst y;exact twoFinish m x h hx
    exact pairedFinish m x y h hx hy a

end C4EvenTheory.Climb

namespace C4EvenTheory
open Tower Book

theorem win03_all_even (m : Nat) (hm : 4 ≤ m) : WinFor false (root (2*m) 0 3) := by
  apply of_centre m hm
  apply respond 3 (by simp [Free,root,play,empty];omega)
  have h := (Climb.plan03 m hm).win
  rw [Tower.base] at h
  exact h

end C4EvenTheory

/-! ## Reflect32 -/

/-!
Reflect the attack 2322 to put the climbing file on the right of the
centre. This lets both openings use exactly the same induction on the
remaining space in files 1, 3 and 5.
-/
namespace C4EvenTheory
open Book

theorem plan32 (m : Nat) (h : 4 ≤ m) : Climb.Plan m (Tower32.stack (2*m)) 2 := by
  refine ⟨h,Or.inr rfl,fun _ _ _ => rfl,?_,?_,?_,?_,Tower32.step1 _,Tower32.step3 _,
    Tower32.step5 _,fun t x y => Tower32.pairedSide m t x y h,
    fun t x => Tower32.highFive m t x h,?_,fun x hx => Tower32.corner m x h hx⟩
  · intros;simp [Tower32.stack]
  · intros;simp [Tower32.stack]
  · intros;simp [Tower32.stack]
  · rintro t x y c (rfl|rfl|rfl) <;> simp [Tower32.stack]
  · intro x y hx hy
    by_cases a : y = 1
    · subst y;exact Tower32.twoFinish m x h hx
    exact Tower32.pairedFinish m x y h hx hy a

theorem win2322 (m : Nat) (hm : 4 ≤ m) :
    WinFor false (play (play (root (2*m) 2 3) 2 false) 2 true) := by
  have win := (mirror_win ..).mpr (plan32 m hm).win
  rw [Tower32.base] at win
  simp only [Tower32.spine,exchange,root,mirror_play,mirror_empty] at win
  exact win

theorem next232 (m : Nat) (hm : 4 ≤ m) : Frontier.Next (2*m) 2 3 2 :=
  respond 2 (by simp [Free,root,play,empty]; omega) (win2322 m hm)

end C4EvenTheory

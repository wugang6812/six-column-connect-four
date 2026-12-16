import TheoryEven.Pairing
import TheoryEven.LocalPlans
import TheoryEven.Projection

/-! ## FastFlipGuard -/

/-!
A phase change at row u in file r puts a White stone at u. Any prospective
Black line lies on one side of this change. The ordinary and flipped screens
both end four rows above the original ceiling. Reserve files are cut at the
first Black attack, since White then wins on the next drop.
-/
namespace C4EvenTheory.Flip
variable {w : Nat}

def board (b : Board w) (a : Fin w → Bool) (f : Fin w → Nat → Bool) : Board w :=
  Board.mk b.h (fun i => if a i then b.ht i + 1 else b.h)
    (fun i y => if y < b.ht i then b.stone i y else decide (y % 2 ≠ b.ht i % 2) ^^ f i y)

def Prior (b : Board w) : Prop :=
  ∀ cs off z, Pattern cs off →
    (∀ i, z + off i < b.h ∧ z + off i < b.ht (cs i) ∧ b.stone (cs i) (z+off i) = false) →
      0 < z ∧ ∀ i, b.stone (cs i) (z-1+off i) = true

def snap (b : Board w) (a : Fin w → Bool) (f : Fin w → Bool) :=
  board (raise b (b.h+4)) a (fun i _ => f i)

variable {b : Board w} {a : Fin w → Bool} {r : Fin w} {H u : Nat}

private theorem alternating {f : Fin w → Bool} {c : Fin w} {y : Nat}
    (high : b.ht c < y)
    (here : (board (raise b H) a (fun i _ => f i)).stone c y = false) :
    (board (raise b H) a (fun i _ => f i)).stone c (y - 1) = true := by
  have below : ¬ y - 1 < b.ht c := by omega
  change (if y < b.ht c then b.stone c y else decide (y % 2 ≠ b.ht c % 2) ^^ f c) = false at here
  change (if y-1 < b.ht c then b.stone c (y-1) else decide ((y-1)%2 ≠ b.ht c %2) ^^ f c) = true
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt high))] at here
  rw [ite_eq_right below]
  cases h : f c <;> simp [h] at here ⊢ <;> omega

/-- Above the original ceiling the alternating colors give a White
    predecessor directly. Lower lines fit inside the finite snapshot. -/
theorem liftPrior {f : Fin w → Bool} (valid : ∀ i, b.ht i ≤ b.h)
    (safe : Prior (snap b a f)) :
    Prior (board (raise b H) a (fun i _ => f i)) := by
  intro cs off z pat cells
  by_cases low : z ≤ b.h
  · apply safe cs off z pat
    intro i
    have bound : off i ≤ 3 := by
      rcases pat with ⟨_,e⟩|⟨_,e|e|e⟩ <;> rw [e i] <;> omega
    have h : z + off i < b.h + 4 := by omega
    have ht := (cells i).2.1
    refine ⟨h,?_,(cells i).2.2⟩
    simp only [snap, board, raise] at ht ⊢
    split at ht <;> split <;> first | assumption | contradiction
  · refine ⟨by omega, fun i => ?_⟩
    rw [show z - 1 + off i = z + off i - 1 by omega]
    exact alternating (by have := valid (cs i); omega) (cells i).2.2

private theorem avoid (lo : b.ht r ≤ u) (par : u%2 = b.ht r%2)
    {cs : Fin 4 → Fin w} {off : Fin 4 → Nat} {z : Nat}
    (cells : ∀ i, (board (raise b H) a (fun i y => decide (i = r ∧ u ≤ y))).stone
      (cs i) (z + off i) = false) (i : Fin 4) (eq : cs i = r) : z + off i ≠ u := by
  intro hit
  have f := cells i
  simp [eq, hit, board, raise, Nat.not_lt.mpr lo, par] at f

/-- A nonvertical line meets the switched file at most once. A vertical
    line crossing the switch must contain the inserted White stone. -/
private theorem oneSide {cs : Fin 4 → Fin w} {off : Fin 4 → Nat} {z : Nat}
    (pat : Pattern cs off)
    (miss : ∀ i, cs i = r → z + off i ≠ u) :
    (∀ i, cs i = r → z + off i < u) ∨ (∀ i, cs i = r → u < z + off i) := by
  by_cases none : ∀ i, cs i = r → z + off i < u
  · exact .inl none
  right
  obtain ⟨j, eq, high⟩ : ∃ j, cs j = r ∧ ¬ z + off j < u := by
    apply Classical.byContradiction
    exact fun h => none fun i ir => Classical.byContradiction fun hi => h ⟨i,ir,hi⟩
  intro i ir
  rcases pat with ⟨same, up⟩|⟨inc,_⟩
  · apply Classical.byContradiction
    intro small
    rw [up j] at high
    rw [up i] at small
    let t : Fin 4 := ⟨u-z, by omega⟩
    have e : cs t = r := (same t).trans ((same i).symm.trans ir)
    apply miss t e
    rw [up t]
    change z + (u-z) = u
    omega
  · have index : i = j := by
      apply Fin.ext
      have h := inc i
      have h' := inc j
      rw [ir] at h
      rw [eq] at h'
      omega
    subst j
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt high) (Ne.symm (miss i ir))

/-- If either one of a pair of unmatched files fills, restart its mate
    with a White move. The original and switched snapshots suffice. -/
theorem guard (valid : ∀ i, b.ht i ≤ b.h)
    (ordinary : Prior (snap b a (fun _ => false)))
    (changed : Prior (snap b a (fun i => decide (i = r))))
    (lo : b.ht r ≤ u) (par : u%2 = b.ht r%2) :
    Prior (board (raise b H) a (fun i y => decide (i = r ∧ u ≤ y))) := by
  intro cs off z pat cells
  have miss := avoid lo par (fun i => (cells i).2.2)
  rcases oneSide pat miss with before | after
  · have agree (i : Fin 4) (y : Nat) (bound : y ≤ z + off i) :
        (board (raise b H) a (fun i y => decide (i = r ∧ u ≤ y))).stone (cs i) y =
        (board (raise b H) a (fun _ _ => false)).stone (cs i) y := by
      have no : ¬(cs i = r ∧ u ≤ y) := fun h => by have := before i h.1; omega
      simp only [board, decide_eq_false no]
    obtain ⟨pos, below⟩ := liftPrior (H:=H) valid ordinary cs off z pat
      (fun i => ⟨(cells i).1,(cells i).2.1,
        (agree i _ (Nat.le_refl _)).symm.trans (cells i).2.2⟩)
    exact ⟨pos,fun i => (agree i _ (by omega)).trans (below i)⟩
  · have agree (i : Fin 4) (y : Nat) (bound : z - 1 + off i ≤ y) :
        (board (raise b H) a (fun i y => decide (i = r ∧ u ≤ y))).stone (cs i) y =
        (board (raise b H) a (fun i _ => decide (i = r))).stone (cs i) y := by
      by_cases e : cs i = r
      · have h : u ≤ y := by have := after i e; omega
        simp [board, e, h]
      · simp [board, e]
    obtain ⟨pos, below⟩ := liftPrior (H:=H) valid changed cs off z pat
      (fun i => ⟨(cells i).1,(cells i).2.1,
        (agree i _ (by omega)).symm.trans (cells i).2.2⟩)
    exact ⟨pos,fun i => (agree i _ (Nat.le_refl _)).trans (below i)⟩

end C4EvenTheory.Flip

/-! ## FastFlipGame -/

/-!
Two odd-remainder files are paired locally until one fills. The response in
the other reverses its phase. Each remaining odd file is reserved for a
second-cell threat. With no reserve the plan checks a final White line for
every possible switch. Both cases apply to even heights after a full round.
-/
namespace C4EvenTheory.Flip
variable {w : Nat} {b q t : Board w} {a : Fin w → Bool} {i j : Fin w}

def layer (b : Board w) (a : Fin w → Bool) (j : Fin w) (u : Nat) :=
  board b a (fun c y => decide (c = j ∧ u ≤ y))

structure Plan (b : Board w) (a : Fin w → Bool) (i j : Fin w) : Prop where
  ai : a i = false
  aj : a j = false
  ij : i ≠ j
  valid : ∀ c, b.ht c ≤ b.h
  parity : ∀ c, (a c = true ∨ c = i ∨ c = j) ↔ b.ht c % 2 ≠ b.h % 2
  room : ∀ c, a c = true → b.ht c + 1 < b.h
  shot : ∀ c, a c = true → Target b c (b.ht c + 1)
  guard : ∀ c, c = i ∨ c = j → ∀ u, b.ht c ≤ u → u%2 = b.ht c%2 →
    Prior (layer b a c u)
  finish : (∀ c, a c = false) → ∀ c, c = i ∨ c = j → ∀ u, b.ht c ≤ u → u < b.h →
    u%2 = b.ht c%2 → Four (layer b a c u) true

private theorem Prior.defend {c : Fin w} (prior : Prior t) (live : ¬ Four q true)
    (below : Below (play q c false) t) : ¬ Four (play q c false) false := by
  rintro ⟨cs,o,z,p,cells⟩
  obtain ⟨pos,back⟩ := prior cs o z p fun k =>
    ⟨below.height ▸ (cells k).1,Nat.lt_of_lt_of_le (cells k).2.1 (below.le _),
      (below.agree _ _ (cells k).2.1).symm.trans (cells k).2.2⟩
  apply live
  refine ⟨cs,o,z-1,p,fun k => ?_⟩
  obtain ⟨lim,ht,_⟩ := cells k
  simp only [play] at lim ht
  have used : z-1+o k < q.ht (cs k) := by split at ht <;> omega
  exact ⟨by omega,used,(((below_play ..).trans below).agree _ _ used).trans (back k)⟩

private theorem trigger {a : Fin w} (low : Below b q) (eq : q.ht a = b.ht a)
    (safe : ¬ Four (play q a false) false) (hit : Target b a (b.ht a + 1)) :
    WinFor false (exchange q a a) :=
  .terminal (hit _ ((low.trans (below_play ..)).trans (below_play ..))
    (by simp [exchange,play,eq]) (by simp [exchange,play,eq])) (whiteClear safe)

private def Full (b : Board w) (_ : Fin w) := b.h

private def Keep (b q : Board w) (a : Fin w → Bool) :=
  ∀ c, a c = true → q.ht c = b.ht c

private theorem keepPair {c : Fin w} (h : Keep b q a) (ca : a c = false) :
    Keep b (exchange q c c) a := by
  intro d ad
  have ne : d ≠ c := by intro e; subst d; rw [ca] at ad; contradiction
  simp only [exchange,play,ite_eq_right ne,h d ad]

private theorem post {b z t : Board w} (low : Below b z) (prior : Prior t)
    (valid : ∀ c, z.ht c ≤ z.h)
    (safe : ¬ Four z false)
    (hit : ∀ c, a c = true → Target b c (b.ht c + 1))
    (room : ∀ c, a c = true → b.ht c + 1 < b.h) (eq : Keep b z a)
    (shape : ∀ c, t.ht c = if a c then b.ht c + 1 else b.h)
    (even : ∀ c, a c = false → z.ht c % 2 = b.h % 2)
    (ink : ∀ c y, y < t.ht c → (filled z).stone c y = t.stone c y)
    (h : b.h = t.h)
    (finish : (∀ c, a c = false) → Four t true) : WinFor false z := by
  refine forceWhite (fun q => Phase z (Full z) q ∧ Keep b q a)
    ⟨⟨Below.refl _,below_capped valid,fun _ => rfl⟩,eq⟩ safe ?_
  rintro q ⟨s,hold⟩ _ live
  have height := low.height.trans s.low.height
  constructor
  · apply Classical.byContradiction
    intro stuck
    have full (c) : b.h ≤ q.ht c := height.symm ▸
      (show q.h ≤ q.ht c from Nat.le_of_not_gt fun e => stuck ⟨c,e⟩)
    have none (c) : a c = false := by
      apply Bool.eq_false_iff.mpr
      intro used
      have := full c
      have := room c used
      have := hold c used
      omega
    have sub : Below t q := by
      refine ⟨h.symm.trans height,fun c => ?_,fun c y ht => ?_⟩
      · simpa only [shape,none,Bool.false_eq_true,ite_false] using full c
      have l : y < q.ht c := by rw [shape,ite_eq_right (Bool.eq_false_iff.mp (none c))] at ht
                                exact Nat.lt_of_lt_of_le ht (full c)
      exact ((s.high.agree c y l).trans (ink c y ht)).symm
    exact live (sub.four (finish none))
  intro c f
  have high := s.attack (c := c) (by simpa only [Free,Full,s.low.height] using f)
  have len (i) : (play q c false).ht i ≤ t.ht i := by
    rw [shape]
    split
    · next e => simp only [play,hold i e]; split <;> omega
    · simpa only [capped,Full,← low.height] using high.le i
  have sub : Below (play q c false) t :=
    ⟨height.symm.trans h,len,fun i y l =>
      (high.agree i y l).trans (ink i y (Nat.lt_of_lt_of_le l (len i)))⟩
  have guard := prior.defend live sub
  refine ⟨guard,c,?_,?_⟩
  · cases ac : a c
    · have := (s.parity c).trans (even c ac)
      unfold Free at f
      simp only [Free,play,ite_true];omega
    · have := room c ac
      have := hold c ac
      simp only [Free,play,ite_true];omega
  · cases ac : a c
    · have := (s.parity c).trans (even c ac)
      unfold Free at f
      exact .inl ⟨s.pair (by unfold Full;have := low.height;omega),keepPair hold ac⟩
    · exact .inr (trigger (low.trans s.low) (hold c ac) guard (hit c ac))

private theorem swap (p : Plan b a i j) : Plan b a j i :=
  ⟨p.aj,p.ai,Ne.symm p.ij,p.valid,(fun c => by rw [← p.parity]; exact or_congr_right or_comm),
    p.room,p.shot,(fun c e => p.guard c e.symm),fun none c e => p.finish none c e.symm⟩

private theorem transfer (p : Plan b a i j) (s : Phase b (Full b) q)
    (hold : Keep b q a) (last : q.ht i + 1 = b.h)
    (safe : ¬ Four (play q i false) false) :
    Free (play q i false) j ∧ WinFor false (exchange q i j) := by
  have ne := p.ij
  have same := s.parity j
  have ht := s.low.height
  have room : q.ht j < b.h := by
    have le : q.ht j ≤ b.h := s.high.le j
    have := (p.parity j).mp (.inr (.inr rfl))
    omega
  let z := exchange q i j
  let t := layer b a j (q.ht j)
  have prior : Prior t := p.guard j (.inr rfl) _ (s.low.le _) same
  have eq : Keep b z a := by
    intro c ac
    have ci : c ≠ i := by intro e; subst c; rw [p.ai] at ac; contradiction
    have cj : c ≠ j := by intro e; subst c; rw [p.aj] at ac; contradiction
    simp only [z,exchange,play,ite_eq_right ci,ite_eq_right cj,hold c ac]
  have high (c : Fin w) : z.ht c ≤ z.h := by
    have le : q.ht c ≤ b.h := s.high.le c
    by_cases e : c = i
    · subst c;simp only [z,exchange,play,ite_eq_right ne,ite_true];omega
    simp only [z,exchange,play,ite_eq_right e]; split <;> first | omega | subst c;omega
  refine ⟨by simp only [Free,play,ite_eq_right (Ne.symm ne)];omega,
    post ((s.low.trans (below_play ..)).trans (below_play ..)) prior high
      (whiteClear safe) p.shot p.room eq (fun _ => rfl) ?_ ?_ rfl (fun e => p.finish e j (.inr rfl) _ (s.low.le _) room same)⟩
  · intro c ca
    by_cases ci : c = i
    · subst c; simp [exchange,play,ne,last]
    by_cases cj : c = j
    · subst c
      have := (p.parity j).mp (.inr (.inr rfl))
      simp only [exchange,play,ite_true,ite_eq_right (Ne.symm ne)];omega
    have g : b.ht c%2 = b.h%2 := Classical.byContradiction fun h =>
      by simpa [ca,ci,cj] using (p.parity c).mpr h
    simp [exchange,play,ci,cj,s.parity,g]
  intro c y lim
  have lo := s.low.le c
  by_cases early : y < q.ht c
  · have below : Below q z := (below_play ..).trans (below_play ..)
    have lt := Nat.lt_of_lt_of_le early (below.le _)
    rw [show (filled z).stone c y = z.stone c y by simp [filled,capped,lt],
      ← below.agree c y early,s.high.agree c y early]
    have no : ¬ (c = j ∧ q.ht j ≤ y) := by rintro ⟨rfl,h⟩;omega
    simp only [capped,t,layer,board,decide_eq_false no,Bool.xor_false]
  have later : ¬ y < b.ht c := by omega
  have par := s.parity c
  by_cases cj : c = j
  · subst c
    have late : q.ht j ≤ y := by omega
    by_cases e : y = q.ht j
    · subst y
      simp [filled,capped,exchange,play,Ne.symm ne,t,layer,board,later,same]
    simp [filled,capped,exchange,play,Ne.symm ne,t,layer,board,later,late,
      show ¬ y < q.ht j + 1 by omega]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  by_cases ci : c = i
  · subst c
    have lt : y < b.h := by simpa [t,layer,board,p.ai] using lim
    have e : y = q.ht i := by omega
    subst y
    simp [filled,capped,exchange,play,ne,t,layer,board,later,par]
  simp [filled,capped,exchange,play,ci,cj,t,layer,board,later,early,par]

theorem Plan.resume (p : Plan b a i j) (start : Phase b (fun _ => b.h) q)
    (reserve : ∀ c, a c = true → q.ht c = b.ht c)
    (clear : ¬ Four q false) : WinFor false q := by
  refine forceWhite (fun z => Phase b (Full b) z ∧ Keep b z a)
    ⟨start,reserve⟩ clear ?_
  rintro z ⟨s,hold⟩ _ live
  have height := s.low.height
  have room : z.ht i < b.h := by
    have := (p.parity i).mp (.inr (.inl rfl))
    have := s.parity i
    have lim : z.ht i ≤ b.h := s.high.le i
    omega
  refine ⟨⟨i,by unfold Free; omega⟩,fun c f => ?_⟩
  have high := s.attack (c := c) (by simpa only [Full,height,Free] using f)
  let u := b.ht i + 2*b.h
  let t := layer b a i u
  have prior : Prior t := p.guard i (.inl rfl) u (by unfold u;omega) (by unfold u;omega)
  have sub : Below (play z c false) t := by
    refine ⟨high.height,fun d => ?_,fun d y h => (high.agree d y h).trans ?_⟩
    · cases ad : a d
      · simpa [layer,t,board,ad,capped,Full] using high.le d
      · simp only [layer,t,board,play,ad,hold d ad,ite_true]; split <;> omega
    · have h' : y < b.h := Nat.lt_of_lt_of_le h (high.le _)
      have no : ¬(d = i ∧ u ≤ y) := by unfold u;omega
      simp only [capped,t,layer,board,decide_eq_false no,Bool.xor_false]
  have guard := prior.defend live sub
  refine ⟨guard,?_⟩
  by_cases ca : a c = true
  · have := p.room c ca
    have := hold c ca
    exact ⟨c,by simp only [Free,play,ite_true];omega,.inr (trigger s.low (hold c ca) guard (p.shot c ca))⟩
  unfold Free at f
  by_cases last : z.ht c + 1 = b.h
  · have hit := ((p.parity c).mpr (by have := s.parity c;omega)).resolve_left ca
    rcases hit with rfl|rfl
    · have ans := transfer p s hold last guard
      exact ⟨j,ans.1,.inr ans.2⟩
    · have ans := transfer (swap p) s hold last guard
      exact ⟨i,ans.1,.inr ans.2⟩
  exact ⟨c,by simp only [Free,play,ite_true];omega,
    .inl ⟨s.pair (by unfold Full;omega),keepPair hold (Bool.eq_false_iff.mpr ca)⟩⟩

theorem Plan.locked (p : Plan b a i j) {L : Fin w → Bool}
    (ok : LockOK b L) (s : PassiveCover b L q) (clear : ¬ Four q false) :
    WinFor false q := by
  refine p.resume (s.extend ?_) ?_ clear
  · intro c
    unfold lockLimit
    split <;> first | exact Nat.le_refl _ | exact p.valid c
  · intro c ac
    exact s.unlocked (Bool.eq_false_iff.mpr fun e => (p.parity c).mp (.inl ac) ((ok c).2 e))

end C4EvenTheory.Flip

/-! ## FastFlip -/

/- Three snapshots for a deferred exchange. The packed witness is
   a + 64*i + 512*j, giving a six-bit reserve mask and the exchanging files. -/
namespace C4EvenTheory.Bits.FlipMask
open Book LineTest Flip
variable {b : Board 6} {i j : Col} {a : Col → Bool} {f : Col → Bool} {B W H : Nat}

private theorem mod_three (k : Nat) : 2^k % 3 = k % 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; by_cases e : k % 2 = 0 <;> omega

private theorem stripe (k y : Nat) :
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

def fresh (t k : Nat) (f x : Bool) :=
  let offset := (t + (if f == x then 0 else 1)) % 2
  ((2^(2*k) / 3) <<< offset) &&& ((2^k-1) ^^^ (2^t-1))

theorem fresh_ok {t k : Nat} (lo : t ≤ k) (f x : Bool) (y : Nat) :
    (fresh t k f x).testBit y = true ↔ t ≤ y ∧ y < k ∧
      (decide (y%2 ≠ t%2) ^^ f) = x := by
  simp only [fresh,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,stripe]
  have span : (decide (y < k) ^^ decide (y < t)) = true ↔ t ≤ y ∧ y < k := by
    by_cases d : y < t
    · simp [d,Nat.lt_of_lt_of_le d lo]
    · simp [d];omega
  rw [span]
  cases f <;> cases x <;> simp <;> omega

def join (g : Col → Nat) :=
  g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5

theorem join_ok (g : Col → Nat) (y : Nat) :
    (join g).testBit y = true ↔ ∃ c : Col, (g c).testBit y = true := by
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
    have cases6 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 :=
      (by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) c
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [e]

def paint (h Z : Nat) (t : Col → Nat) (a : Col → Bool) (f : Col → Bool) (x : Bool) :=
  join fun c =>
    let old := (Z >>> ((h+1)*c.val)) % 2^h
    let k := if a c then t c + 1 else h+4
    (old ||| fresh (t c) k (f c) x) <<< ((h+4+1)*c.val)

theorem paint_ok {x : Bool} {Z : Nat} (bd : ∀ c, b.ht c ≤ b.h)
    (p : Mask b x Z) : Mask (snap b a f) x (paint b.h Z b.ht a f x) := by
  let k := fun c : Col => if a c then b.ht c + 1 else b.h+4
  have upper (c) : k c ≤ b.h+4 := by have := bd c; unfold k;split <;> omega
  have lower (c) : b.ht c ≤ k c := by
    have := bd c;unfold k;split <;> omega
  have cell (c : Col) (y : Nat) :
      (((Z >>> ((b.h+1)*c.val)) % 2^b.h) ||| fresh (b.ht c) (k c) (f c) x).testBit y =
        true ↔ y < b.h+4 ∧ y < k c ∧ (snap b a f).stone c y = x := by
    rw [Nat.testBit_or,Bool.or_eq_true,fresh_ok (lower c),Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
    have old : (y < b.h ∧ Z.testBit ((b.h+1)*c.val+y) = true) ↔
        y < b.ht c ∧ b.stone c y = x := by
      by_cases e : y < b.h
      · change (y < b.h ∧ Z.testBit (ix b.h c y) = true) ↔ _
        rw [p.cell c (Nat.le_of_lt e)];simp [e]
      have := bd c
      simp [e,show ¬y < b.ht c by omega]
    rw [old]
    change _ ↔ y < b.h+4 ∧ y < k c ∧
      (if y < b.ht c then b.stone c y else decide (y%2 ≠ b.ht c%2) ^^ f c) = x
    by_cases e : y < b.ht c
    · have v := Nat.lt_of_lt_of_le e (lower c)
      simp [e, v,Nat.lt_of_lt_of_le v (upper c),Nat.not_le.mpr e]
    simp only [e,false_and,false_or,ite_false,Nat.le_of_not_lt e,true_and]
    exact ⟨fun h => ⟨Nat.lt_of_lt_of_le h.1 (upper c),h⟩,fun h => h.2⟩
  intro y
  simp only [paint,join_ok,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,le,u⟩
    exact ⟨c,_,(Nat.add_sub_of_le le).symm,(cell c _).mp u⟩
  · rintro ⟨c,z,rfl,h,l,col⟩
    refine ⟨c,Nat.le_add_right ..,?_⟩
    change ( _ ||| _ : Nat).testBit ((b.h+4+1)*c.val+z-((b.h+4+1)*c.val)) = true
    rw [Nat.add_sub_cancel_left]
    exact (cell c z).mpr ⟨h,l,col⟩

def screen (h B W : Nat) (t : Col → Nat) (a : Col → Bool) (f : Col → Bool) :=
  shadow (h+4) (paint h B t a f false) (paint h W t a f true)

theorem screen_ok (p : Rep b B W)
    (ok : screen b.h B W b.ht a f = true) : Prior (snap b a f) := by
  intro cs off z pat line
  exact prior_line (paint_ok p.bound p.black) (paint_ok p.bound p.white) ok pat line

theorem shot {a : Col} (p : Rep b B W) (high : b.h ≤ H) (room : b.ht a + 1 < b.h)
    (hit : four b.h (W ||| 2^ix b.h a (b.ht a + 1)) = true) :
    Target (raise b H) a (b.ht a + 1) := by
  let q := play b a false
  have rep : Rep q (B ||| landing b.h (B ||| W) a) W :=
    p.drop a (Nat.lt_of_succ_lt room) false
  have openA : Free q a := by simpa [q,Free,play] using room
  have eq : landing q.h ((B ||| landing b.h (B ||| W) a) ||| W) a =
      2^ix b.h a (b.ht a + 1) := by
    unfold Free at openA
    rw [rep.land,ite_eq_left openA];simp [q,play]
  have mask : Mask (play q a true) true (W ||| 2^ix b.h a (b.ht a + 1)) := by
    rw [← eq]
    exact (rep.drop a openA true).white
  obtain ⟨cs,o,z,pat,cells⟩ := (four_iff mask).mp hit
  refine targetOfLine cs o z pat (fun k => Nat.lt_of_lt_of_le (cells k).1 high) ?_
  intro k
  obtain ⟨_,ht,ink⟩ := cells k
  by_cases e : cs k = a
  · rw [e] at ht ink ⊢
    simp only [q,play,ite_true,true_and] at ht ink
    by_cases last : z + o k = b.ht a + 1
    · exact .inl ⟨rfl,last⟩
    simp only [ite_eq_right last] at ink
    split at ink
    · contradiction
    exact .inr ⟨by simp only [raise]; omega,ink⟩
  simp only [q,play,e,false_and,ite_false] at ht ink
  exact .inr ⟨ht,ink⟩


/-- The empty-reserve case needs a guaranteed White line after a switch in r.
    Flipping exactly the suffix starting at u is a single XOR per file. -/
def fill (h W : Nat) (t : Col → Nat) (r : Col) (u : Nat) :=
  W ||| join (fun c =>
    let rev := if c = r then (2^h-1) ^^^ (2^u-1) else 0
    (fresh (t c) h false true ^^^ rev) <<< ((h+1)*c.val))

theorem fill_ok {r : Col} {u : Nat} (p : Rep b B W) (none : ∀ c, a c = false)
    (lo : b.ht r ≤ u) (hi : u ≤ b.h) :
    Mask (layer b a r u) true (fill b.h W b.ht r u) := by
  let rev := fun c : Col => if c = r then (2^b.h-1) ^^^ (2^u-1) else 0
  have cell (c : Col) (y : Nat) :
      (fresh (b.ht c) b.h false true ^^^ rev c).testBit y = true ↔
        b.ht c ≤ y ∧ y < b.h ∧ (layer b a r u).stone c y = true := by
    have flip : (rev c).testBit y = true ↔ c = r ∧ u ≤ y ∧ y < b.h := by
      by_cases eq : c = r
      · simp only [rev,eq,ite_true,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,true_and]
        by_cases h : y < u
        · simp [h,Nat.lt_of_lt_of_le h hi,Nat.not_le.mpr h]
        · simp [h,Nat.le_of_not_lt h]
      simp [rev,eq]
    have before := fresh_ok (p.bound c) false true y
    rw [Nat.testBit_xor]
    by_cases small : y < b.ht c
    · have no : ¬(c = r ∧ u ≤ y ∧ y < b.h) := by rintro ⟨rfl,_,_⟩;omega
      simp [Bool.eq_false_iff.mpr (mt flip.mp no),before,Nat.not_le.mpr small]
    by_cases above : y < b.h
    · have alt : (rev c).testBit y = decide (c = r ∧ u ≤ y) := by
        apply Bool.eq_iff_iff.mpr
        simp [flip,above]
      have plain : (fresh (b.ht c) b.h false true).testBit y = decide (y%2 ≠ b.ht c%2) := by
        apply Bool.eq_iff_iff.mpr
        simp [before,above,Nat.le_of_not_lt small]
      simp [layer,board,small,above,Nat.le_of_not_lt small,alt,plain]
    have no : ¬(c = r ∧ u ≤ y ∧ y < b.h) := by simp [above]
    simp [Bool.eq_false_iff.mpr (mt flip.mp no),before,above]
  intro y
  simp only [fill,Nat.testBit_or,Bool.or_eq_true,join_ok,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq]
  rw [p.white y]
  constructor
  · rintro (⟨c,z,rfl,h,ht,w⟩|⟨c,h,x⟩)
    · exact ⟨c,z,rfl,h,by simp [layer,board,none,h],by simp [layer,board,ht,w]⟩
    obtain ⟨_,lt,ink⟩ := (cell c _).mp x
    exact ⟨c,_,(Nat.add_sub_of_le h).symm,lt,by simpa only [layer,board,none,Bool.false_eq_true,ite_false],ink⟩
  · rintro ⟨c,z,rfl,h,_,ink⟩
    by_cases ht : z < b.ht c
    · exact .inl ⟨c,z,rfl,h,ht,by simpa [layer,board,ht] using ink⟩
    right
    refine ⟨c,Nat.le_add_right ..,?_⟩
    change (_ ^^^ _ : Nat).testBit ((b.h+1)*c.val+z-((b.h+1)*c.val)) = true
    rw [Nat.add_sub_cancel_left]
    exact (cell c z).mpr ⟨Nat.le_of_not_lt ht,h,ink⟩

def ends (h W : Nat) (t : Col → Nat) (r e : Col) :=
  (four h (fill h W t r h) || decide (e.val < 2 ∨ 4 ≤ e.val)) &&
    (List.range h).all (fun u => !decide (t r ≤ u ∧ u%2 = t r%2) || four h (fill h W t r u))

private theorem topLine {r e : Col} {u : Nat} (p : Rep b B W) (none : ∀ c, a c = false)
    (par : H % 2 = b.h % 2)
    (odd : ∀ c, (c = e ∨ c = r) ↔ b.ht c % 2 ≠ b.h % 2)
    (late : b.h ≤ u) (hi : u < H) (edge : e.val < 2 ∨ 4 ≤ e.val) :
    Four (layer (raise b H) a r u) true := by
  let l := if e.val < 2 then 2 else 0
  have start : l = 0 ∨ l = 2 := by unfold l; split <;> simp
  let cs := fun k : Fin 4 => (⟨l+k.val,by omega⟩ : Col)
  refine ⟨cs,fun _ => 0,H-1,.inr ⟨?_,.inl fun _ => rfl⟩,fun k => ?_⟩
  · intro k; simp [cs]
  have clear : cs k ≠ e := by
    intro eq
    have val : l + k.val = e.val := congrArg Fin.val eq
    unfold l at val
    split at val <;> omega
  have low : ¬ H-1 < b.ht (cs k) := by have := p.bound (cs k);omega
  have ht : H - 1 < H := by omega
  have lim : u ≤ H - 1 := by omega
  simp only [layer,board,raise,Nat.add_zero,none,ite_false,Bool.false_eq_true,ht,true_and,
    low,lim,and_true]
  by_cases switched : cs k = r
  · have := (odd _).mp (.inr switched)
    simp [switched] at *;omega
  have h : b.ht (cs k) % 2 = b.h % 2 := Classical.byContradiction fun ne =>
    ((odd _).mpr ne).elim clear switched
  have hn : (H-1)%2 ≠ b.ht (cs k)%2 := by rw [h,←par]; omega
  simp only [decide_eq_false switched,Bool.xor_false]
  exact decide_eq_true hn

private theorem ends_ok {r e : Col} {u : Nat} (p : Rep b B W) (none : ∀ c, a c = false)
    (roof : Roof true b.h H)
    (odd : ∀ c, (c = e ∨ c = r) ↔ b.ht c % 2 ≠ b.h % 2)
    (test : ends b.h W b.ht r e = true)
    (lo : b.ht r ≤ u) (hi : u < H) (same : u%2 = b.ht r%2) :
    Four (layer (raise b H) a r u) true := by
  simp only [ends,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.not_eq_true',decide_eq_false_iff_not] at test
  have small (v) (after : b.ht r ≤ v) (bound : v ≤ b.h) (clipped : v = min u b.h)
      (done : four b.h (fill b.h W b.ht r v) = true) :
      Four (layer (raise b H) a r u) true := by
    obtain ⟨cs,o,z,pat,cells⟩ := (four_iff (fill_ok p none after bound)).mp done
    refine ⟨cs,o,z,pat,fun k => ?_⟩
    have h := roof.high
    have lt : z + o k < b.h := (cells k).1
    have lim : z + o k < H := by omega
    refine ⟨lim,by simp [layer,board,raise,none,lim],?_⟩
    by_cases early : u < b.h
    · have eq : v = u := by omega
      rw [←eq]
      exact (cells k).2.2
    have nu : ¬ (cs k = r ∧ u ≤ z + o k) := by omega
    have nv : ¬ (cs k = r ∧ v ≤ z + o k) := by omega
    have old := (cells k).2.2
    simp only [layer,board,decide_eq_false nu,decide_eq_false nv,raise,Bool.xor_false] at old ⊢
    split at old <;> split <;> first | assumption | contradiction | rw [decide_eq_true_eq] at old ⊢; exact old
  by_cases early : u < b.h
  · exact small u lo (Nat.le_of_lt early) (by omega) ((test.2 u early).resolve_left (fun no => no ⟨lo,same⟩))
  rcases test.1 with line|edge
  · exact small b.h (p.bound _) (Nat.le_refl _) (by omega) line
  · exact topLine p none roof.parity odd (Nat.le_of_not_lt early) hi edge


def check (h B W : Nat) (a : Col → Bool) (i j : Col) :=
  let t := (decode h B W).ht
  decide (a i = false ∧ a j = false ∧ i ≠ j) &&
    !four h B &&
    (List.finRange 6).all (fun c =>
      decide ((a c = true ∨ c = i ∨ c = j) ↔ t c % 2 ≠ h % 2)) &&
    (List.finRange 6).all (fun c =>
      !a c || (decide (t c + 1 < h) && four h (W ||| 2^ix h c (t c + 1)))) &&
    ((List.finRange 6).any a || (ends h W t i j && ends h W t j i)) &&
    screen h B W t a (fun _ => false) &&
    screen h B W t a (fun c => decide (c = i)) &&
    screen h B W t a (fun c => decide (c = j))

theorem result (roof : Roof true b.h H) (p : Rep b B W)
    (test : check b.h B W a i j = true) :
    Plan (raise b H) a i j ∧ ¬ Four (raise b H) false := by
  have len : (decode b.h B W).ht = b.ht := funext (decode_ht p)
  simp only [check,len,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,List.any_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ai,aj,ij⟩,safe⟩,par⟩,hit⟩,full⟩,base⟩,first⟩,second⟩ := test
  have high := roof.high
  have shots (c) (ac : a c = true) := (hit c).resolve_left (by simp [ac])
  refine ⟨⟨ai,aj,ij,fun c => Nat.le_trans (p.bound c) high,?_,?_,?_,?_,?_⟩,?_⟩
  · intro c
    simpa only [raise,roof.parity] using par c
  · exact fun c ac => Nat.lt_of_lt_of_le (shots c ac).1 high
  · exact fun c ac => shot p high (shots c ac).1 (shots c ac).2
  · rintro c (rfl|rfl) u lo alt
    · exact Flip.guard p.bound (screen_ok p base) (screen_ok p first) lo alt
    · exact Flip.guard p.bound (screen_ok p base) (screen_ok p second) lo alt
  · intro none
    have finals := full.resolve_left (by simp [none])
    have odd (c) : (c = i ∨ c = j) ↔ b.ht c % 2 ≠ b.h % 2 := by
      simpa [none] using par c
    rintro c (rfl|rfl) u lo hi alt
    · exact ends_ok p none roof (fun c => or_comm.trans (odd c)) finals.1 lo hi alt
    · exact ends_ok p none roof odd finals.2 lo hi alt
  · rintro ⟨cs,o,z,pat,cells⟩
    apply Bool.eq_false_iff.mp safe
    exact (four_iff p.black).mpr ⟨cs,o,z,pat,
      fun k => ⟨Nat.lt_of_lt_of_le (cells k).2.1 (p.bound _),(cells k).2⟩⟩

end C4EvenTheory.Bits.FlipMask

namespace C4EvenTheory.Bits
open Book
variable {b : Board 6} {B W K H arg : Nat}

def flipCheck (h B W arg : Nat) :=
  FlipMask.check h B W (fun c => arg.testBit c.val) ⟨arg/64%8%6,by omega⟩ ⟨arg/512%8%6,by omega⟩

theorem flip_ok (roof : Roof true b.h H) (p : Rep b B W)
    (ok : flipCheck b.h B W arg = true) : WinFor false (raise b H) := by
  unfold flipCheck at ok
  obtain ⟨plan,safe⟩ := FlipMask.result roof p ok
  exact plan.resume ⟨Below.refl _,below_capped plan.valid,fun _ => rfl⟩ (fun _ _ => rfl) safe

theorem flip_resume (roof : Roof true b.h H) (p : Rep b B W) (size : b.h = K+2)
    (bound : ∀ i, b.ht i ≤ K) (ghost : four b.h (ghostMask K b.h B W) = false)
    (ok : flipCheck b.h B W arg = true) : ProjectedWin b K H := by
  unfold flipCheck at ok
  obtain ⟨plan,_⟩ := FlipMask.result roof p ok
  have h := roof.high
  have par := roof.parity
  have locks : LockOK (raise b H) (projectLocks b K) := by
    intro c
    have := bound c
    simp only [raise,projectLocks,decide_eq_true_eq]
    omega
  intro q cover
  exact plan.locked locks cover (projectSafe size (by omega) bound (ghostSafe p size bound ghost) cover)

end C4EvenTheory.Bits

/-! ## FastDonor -/

/-!
A delayed change of pairing, generalized from the odd-height donor.
The donor d may fill on a Black move. White then plays in the reserved
file r. This changes its parity and every subsequent reply is local.
There may be any number of additional files A with static wins on the
second vacant square. This includes zero or two, as needed on an even
board. Both phases permit late Black lines screened by earlier White ones.
-/
namespace C4EvenTheory.Donor
variable {w : Nat} {b q : Board w} {d r : Fin w} {A : Fin w → Bool}

def held (r : Fin w) (A : Fin w → Bool) (i : Fin w) := i == r || A i

def stops (b : Board w) (A : Fin w → Bool) (i : Fin w) :=
  if A i then b.ht i + 2 else b.h

def finish (b : Board w) (A : Fin w → Bool) := capped b (stops b A)

def Prior (p : Board w) : Prop :=
  ∀ cs o z, Pattern cs o →
    (∀ i, z + o i < p.h ∧ z + o i < p.ht (cs i) ∧ p.stone (cs i) (z+o i) = false) →
    0 < z ∧ ∀ i, p.stone (cs i) (z-1+o i) = true

private theorem Prior.timing {k : Fin w → Nat} (prior : Prior (capped b k)) :
    Timing b k := by
  intro cs o z pat cells last fresh t lo need
  obtain ⟨pos,back⟩ := prior cs o z pat cells
  refine ⟨cs,o,z-1,pat,fun i => ?_⟩
  have high := (cells i).1
  have h := lo (cs i)
  refine ⟨show z-1+o i < b.h by omega,?_,back i⟩
  change z-1+o i < t (cs i)
  rcases need i with old|later
  · omega
  · split at later <;> omega

structure Plan (b : Board w) (d r : Fin w) (A : Fin w → Bool) : Prop where
  dr : d ≠ r
  freeD : A d = false
  freeR : A r = false
  valid : ∀ i, b.ht i ≤ b.h
  odd : ∀ i, (i = d ∨ held r A i = true) ↔ b.ht i % 2 ≠ b.h % 2
  fixed : ∀ i, held r A i = true → b.ht i + 1 < b.h ∧ Target b i (b.ht i + 1)
  first : Prior (finish b (held r A))
  second : Prior (finish (play b r true) A)
  win : Four (finish (play b r true) A) true

private theorem switch (p : Plan b d r A)
    (s : Phase b (stops b (held r A)) q) (last : q.ht d + 1 = b.h)
    (fresh : ∀ i, held r A i = true → q.ht i = b.ht i)
    (guard : ¬ Four (play q d false) false) :
    WinFor false (exchange q d r) := by
  have dr := p.dr
  have rd := Ne.symm dr
  have da := p.freeD
  have ra := p.freeR
  have comm : exchange q d r = play (play q r true) d false := by
    refine Board.ext rfl (funext fun i => ?_) (funext fun i => funext fun y => ?_)
    · by_cases e : i = r <;> by_cases f : i = d <;> simp [exchange,play,e,f] <;> grind
    · by_cases e : i = r
      · subst i; simp [exchange,play,rd]
      by_cases f : i = d
      · subst i; simp [exchange,play,dr]
      simp [exchange,play,e,f]
  let z := play (play q r true) d false
  let k := stops (play b r true) A
  have safe : ¬ Four z false := by unfold z; rw [← comm];exact whiteClear guard
  rw [comm]
  have same := fresh r (by simp [held])
  have hr := (p.fixed r (by simp [held])).1
  have t : Phase (play b r true) k (play q r true) := by
    refine (s.sync same true).extend ?_
    intro c
    by_cases e : c = r
    · subst c; simp [k,stops,ra,play]; omega
    simp [k,stops,held,play,e]
  have high : Below z (finish (play b r true) A) :=
    t.attack (by simp [k,stops,da,play,dr]; omega)
  have low : Below b z := (s.low.trans (below_play ..)).trans (below_play ..)
  have anchor (i) (ai : A i = true) : z.ht i = b.ht i ∧ k i = b.ht i + 2 := by
    have ed : i ≠ d := fun e => by rw [e,da] at ai; contradiction
    have er : i ≠ r := fun e => by rw [e,ra] at ai; contradiction
    have eq := fresh i (by simp [held,ai])
    simp [z,play,er,ed,eq,k,stops,ai]
  have bound (i) : z.ht i ≤ k i ∧ k i ≤ z.h ∧ k i % 2 = z.ht i % 2 := by
    have height := low.height
    refine ⟨high.le i,?_⟩
    cases ai : A i
    · have cap : k i = b.h := by simp [k,stops,ai,play]
      rw [cap,←height]
      by_cases f : i = d
      · subst i; simp [z,play,dr,last]
      by_cases g : i = r
      · subst i
        have := (p.odd r).mp (.inr (by simp [held]))
        simp [z,play,rd,same]; omega
      have par : b.ht i % 2 = b.h % 2 :=
        Classical.byContradiction fun u => by simpa [held,ai,f,g] using (p.odd i).mpr u
      simp [z,play,f,g,s.parity,par]
    · obtain ⟨eq,cap⟩ := anchor i ai
      have := (p.fixed i (by simp [held,ai])).1
      omega
  have final : Below (capped z k) (finish (play b r true) A) := by
    refine ⟨high.height,fun _ => Nat.le_refl _,fun i y h => ?_⟩
    by_cases e : y < z.ht i
    · exact (ite_eq_left e).trans (high.agree _ _ e)
    have f : i ≠ d := by
      rintro rfl
      simp [k,stops,capped,da,play] at h
      simp [z,play,dr,last] at e
      omega
    change (capped z k).stone i y = (capped (play b r true) k).stone i y
    rw [← t.ink i y]
    simp [z,play,f,capped]
  have back : Below (finish (play b r true) A) (capped z k) :=
    ⟨final.height.symm,fun _ => Nat.le_refl _,fun i y h => (final.agree i y h).symm⟩
  have prior : Prior (capped z k) := by
    intro cs o y pat cell
    obtain ⟨pos,below⟩ := p.second cs o y pat fun i =>
      ⟨final.height ▸ (cell i).1,(cell i).2.1,
        (final.agree _ _ (cell i).2.1).symm.trans (cell i).2.2⟩
    refine ⟨pos,fun i => (final.agree _ _ ?_).trans (below i)⟩
    have := (cell i).2.1
    omega
  refine oplLT z k bound safe prior.timing (back.four p.win) ?_
  intro i lt
  have ai : A i = true := by
    cases f : A i
    · simp [k,stops,f,play,←low.height] at lt
    · rfl
  obtain ⟨eq,cap⟩ := anchor i ai
  have target := (p.fixed i (by simp [held,ai])).2
  apply target.cap low (by omega) (by omega)
  · intro c
    split
    · next f => subst c; exact (bound i).1
    · exact Nat.le_refl _
  · simp [cap]

theorem Plan.resume (p : Plan b d r A) (start : Phase b (stops b (held r A)) q)
    (clear : ¬ Four q false) : WinFor false q := by
  refine forceWhite (Phase b (stops b (held r A))) start clear ?_
  intro z s quiet live
  have height := s.low.height
  have fresh (c : Fin w) (e : held r A c = true) : z.ht c = b.ht c := by
    have hi : z.ht c ≤ b.ht c + 2 := by
      simpa only [capped,stops,ite_eq_left e] using s.high.le c
    have lo := s.low.le c
    have par := s.parity c
    apply Classical.byContradiction
    intro neg
    have lt : b.ht c + 1 < z.ht c := by omega
    apply live ((p.fixed c e).2 _ s.low lt ?_)
    refine (s.high.agree c _ lt).trans ?_
    simp only [capped,ite_eq_right (show ¬ b.ht c + 1 < b.ht c by omega),decide_eq_true_eq]; omega
  have free (c) (e : held r A c = true) : z.ht c + 1 < z.h := by
    rw [fresh c e,←height]
    exact (p.fixed c e).1
  have hr : held r A r = true := by simp [held]
  refine ⟨⟨r,Nat.lt_of_succ_lt (free _ hr)⟩,fun c f => ?_⟩
  have more : z.ht c < stops b (held r A) c := by
    unfold stops
    split
    · next e => rw [fresh c e]; omega
    · rw [height]; exact f
  have guard := p.first.timing.guard s quiet live more
  refine ⟨guard,?_⟩
  by_cases e : held r A c = true
  · have shot := (p.fixed c e).2
    refine ⟨c,by simpa [Free,play] using free c e,.inr (.terminal
      (shot _ ((s.low.trans (below_play ..)).trans (below_play ..)) ?_ ?_)
      (whiteClear guard))⟩ <;> simp [play,fresh c e]
  simp only [stops,ite_eq_right e] at more
  by_cases last : z.ht c + 1 = b.h
  · have ne : c = d := ((p.odd c).mpr (by have := s.parity c; omega)).resolve_right e
    subst c
    have g := free r hr
    refine ⟨r,by simp [Free,play,Ne.symm p.dr];omega,.inr (switch p s last fresh guard)⟩
  refine ⟨c,by simp only [Free,play,ite_true];omega,.inl (s.pair ?_)⟩
  simp only [stops,ite_eq_right e];omega

theorem Plan.cover (p : Plan b d r A) {L : Fin w → Bool} (ok : LockOK b L)
    (safe : ∀ q, PassiveCover b L q → ¬ Four q false) : CoverWin b L := by
  intro z s
  refine p.resume (s.extend ?_) (safe z s)
  intro c
  cases f : L c
  · simp [lockLimit,f,stops];split <;> first | omega | exact p.valid c
  · have ne : ¬ held r A c = true :=
      fun e => (p.odd c).mp (.inr e) ((ok c).2 f)
    simp [lockLimit,f,stops,ne]

end C4EvenTheory.Donor
namespace C4EvenTheory.Bits
open Book LineTest Donor
variable {b : Board 6} {B W H arg : Nat} {d r : Col} {A : Col → Bool}

/-- The shadow check from the phase-flip proof also applies to a donor.
    The extra cell above each reserved file is necessarily White. -/
private theorem donorPrior (p : Rep b B W)
    (test : FlipMask.screen b.h B W b.ht A (fun _ => false) = true) :
    Prior (finish (raise b H) A) := by
  have pass := Flip.liftPrior (H := H) p.bound (FlipMask.screen_ok p test)
  intro cs o z pat cells
  have ink (c : Col) (y : Nat) :
      (Flip.board (raise b H) A (fun _ _ => false)).stone c y =
      (finish (raise b H) A).stone c y := by
    simp [Flip.board,finish,capped]
  obtain ⟨pos,back⟩ := pass cs o z pat fun i => by
    obtain ⟨lim,ht,x⟩ := cells i
    refine ⟨lim,?_,(ink _ _).trans x⟩
    cases e : A (cs i)
    · simpa [Flip.board,e,finish,capped,stops] using ht
    · have top : z+o i < b.ht (cs i)+2 := by
        simpa [finish,capped,stops,e,raise] using ht
      have ne : z+o i ≠ b.ht (cs i)+1 := by
        intro eq
        have col : (finish (raise b H) A).stone (cs i) (z+o i) = true := by
          rw [eq]
          refine (ite_eq_right (show ¬ b.ht (cs i)+1 < b.ht (cs i) by omega)).trans ?_
          apply decide_eq_true; simp only [raise]; omega
        exact Bool.noConfusion (x.symm.trans col)
      simp only [Flip.board,e,ite_true,raise]
      omega
  exact ⟨pos,fun i => (ink _ _).symm.trans (back i)⟩

private theorem plainFinish (p : Rep b B W) (le : b.h ≤ H)
    (none : ∀ c, A c = false) (hit : four b.h (FlipMask.fill b.h W b.ht 0 b.h) = true) :
    Four (finish (raise b H) A) true := by
  obtain ⟨cs,o,z,pat,cells⟩ :=
    (four_iff (FlipMask.fill_ok p none (p.bound 0) (Nat.le_refl _))).mp hit
  refine ⟨cs,o,z,pat,fun i => ?_⟩
  have low : z + o i < b.h := (cells i).1
  have hi := Nat.lt_of_lt_of_le low le
  refine ⟨hi,by simp [finish,capped,stops,none,raise,hi],?_⟩
  have co := (cells i).2.2
  rw [Flip.layer,Flip.board] at co
  simp only [Nat.not_le.mpr low,and_false,decide_false,Bool.xor_false] at co
  exact co

private def donorTrial (h B W : Nat) (d r : Col) (A : Col → Bool) : Bool :=
  let t := (decode h B W).ht
  let W' := W ||| landing h (B ||| W) r
  let t' := (decode h B W').ht
  let R := held r A
  decide (d ≠ r ∧ A d = false ∧ A r = false) && !four h B &&
  ((List.finRange 6).all (fun c => decide ((c = d ∨ R c = true) ↔ t c % 2 ≠ h % 2))) &&
  ((List.finRange 6).all (fun c =>
    if R c then decide (t c + 1 < h) && four h (W ||| 2^ix h c (t c+1)) else true)) &&
  FlipMask.screen h B W t R (fun _ => false) &&
  FlipMask.screen h B W' t' A (fun _ => false) &&
  ((List.finRange 6).any A || four h (FlipMask.fill h W' t' 0 h))

private theorem donorTrial_ok (roof : Roof true b.h H) (p : Rep b B W)
    (cert : donorTrial b.h B W d r A = true) :
    Plan (raise b H) d r A ∧ ¬ Four (raise b H) false := by
  have len : (decode b.h B W).ht = b.ht := funext (decode_ht p)
  simp only [donorTrial,len,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨dr,da,ra⟩,clear⟩,par⟩,protectedFiles⟩,pre⟩,post⟩,victory⟩ := cert
  have high := roof.high
  have fix (c) (e : held r A c = true) :
      b.ht c + 1 < b.h ∧ Target (raise b H) c (b.ht c + 1) := by
    have hit := protectedFiles c
    simp only [e,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact ⟨hit.1,FlipMask.shot p high hit.1 hit.2⟩
  have room := (fix r (by simp [held])).1
  let W' := W ||| landing b.h (B ||| W) r
  let v := play b r true
  have u : Rep v B W' := p.drop r (Nat.lt_of_succ_lt room) true
  have len' : (decode b.h B W').ht = v.ht := funext (decode_ht u)
  rw [len'] at post victory
  refine ⟨⟨dr,da,ra,fun i => Nat.le_trans (p.bound i) high,?_,?_,
    donorPrior p pre,donorPrior u post,?_⟩,?_⟩
  · intro c
    simpa only [raise,roof.parity] using par c
  · exact fun c e => ⟨Nat.lt_of_lt_of_le (fix c e).1 high,(fix c e).2⟩
  · by_cases existsA : ∃ i, A i = true
    · obtain ⟨a,ha⟩ := existsA
      have ne : a ≠ r := by rintro rfl;rw [ha] at ra;contradiction
      have goal := (fix a (by simp [held,ha])).2
      apply goal.cap (below_play (raise b H) r true)
      · simp [play,raise,ne]
      · simp [play,raise,ne];omega
      · intro i
        have lo := Nat.le_trans (u.bound i) high
        change v.ht i ≤ stops (raise v H) A i
        simp only [stops,raise];split <;> omega
      · simp [stops,play,raise,ha,ne]
    · have none (i) : A i = false := Bool.eq_false_iff.mpr (fun g => existsA ⟨i,g⟩)
      have no : ¬ (List.finRange 6).any A = true :=
        fun e => existsA (by simpa using e)
      exact plainFinish u high none (victory.resolve_left no)
  · rintro ⟨cs,o,z,pat,cells⟩
    apply Bool.eq_false_iff.mp clear
    exact (four_iff p.black).mpr ⟨cs,o,z,pat,
      fun k => ⟨Nat.lt_of_lt_of_le (cells k).2.1 (p.bound _),(cells k).2⟩⟩

/-- Pack the donor, release file and bit mask of the other reserved files
    as 1 + d + 8*r + 64*A. -/
def donorCheck (h B W arg : Nat) :=
  let t := arg-1
  donorTrial h B W ⟨t%8%6,by omega⟩ ⟨t/8%8%6,by omega⟩
    (fun c => (t/64).testBit c.val)

theorem donor_ok {L : Col → Bool}
    (roof : Roof true b.h H) (p : Rep b B W) (ok : LockOK (raise b H) L)
    (cert : donorCheck b.h B W arg = true)
    (safe : ∀ q, PassiveCover (raise b H) L q → ¬ Four q false) :
    CoverWin (raise b H) L :=
  (donorTrial_ok roof p cert).1.cover ok safe

theorem donor_win (roof : Roof true b.h H) (p : Rep b B W)
    (cert : donorCheck b.h B W arg = true) : WinFor false (raise b H) := by
  obtain ⟨plan,clear⟩ := donorTrial_ok roof p cert
  have ok : LockOK (raise b H) (fun _ => false) :=
    fun i => ⟨plan.valid i,fun e => Bool.noConfusion e⟩
  exact plan.resume (ok.start.extend (fun i => by
    simp [lockLimit,stops];split <;> first | omega | exact plan.valid i)) clear

end C4EvenTheory.Bits

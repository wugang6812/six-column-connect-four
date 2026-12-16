import TheoryEven.Game
import TheoryEven.Pairing

/-! ## Bits -/

namespace C4EvenTheory.Bits
variable {w : Nat}

/-- One extra zero bit per file separates the diagonals. -/
def ix (h c y : Nat) := (h+1)*c+y

def Mask (b : Board w) (x : Bool) (z : Nat) : Prop :=
  ∀ i, z.testBit i = true ↔ ∃ c : Fin w, ∃ y, i = ix b.h c y ∧
    y < b.h ∧ y < b.ht c ∧ b.stone c y = x

structure Rep (b : Board w) (B W : Nat) : Prop where
  bound : ∀ c, b.ht c ≤ b.h
  black : Mask b false B
  white : Mask b true W

def run (z d : Nat) : Nat :=
  let t := z &&& (z >>> d)
  t &&& (t >>> (d+d))

def four (h z : Nat) : Bool :=
  (run z 1 ||| run z (h+1) ||| run z h ||| run z (h+2)) != 0

def file (h c : Nat) := (2^h - 1) <<< ((h+1)*c)

def landing (h a c : Nat) :=
  let m := a &&& file h c
  (m ^^^ ((m <<< 1) ||| 2^((h+1)*c))) &&& file h c

variable {b : Board w} {B W z : Nat} {x : Bool}

theorem unique {h c d y r : Nat} (hy : y ≤ h) (hr : r ≤ h)
    (e : ix h c y = ix h d r) : c = d ∧ y = r := by
  unfold ix at e
  have aux (i j : Nat) (lt : i < j) : (h+1)*i + (h+1) ≤ (h+1)*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  rcases Nat.lt_trichotomy c d with l|rfl|l
  · have := aux _ _ l; omega
  · omega
  · have := aux _ _ l; omega

theorem Mask.cell (m : Mask b x z) (c : Fin w) {y : Nat} (hy : y ≤ b.h) :
    z.testBit (ix b.h c y) = true ↔ y < b.h ∧ y < b.ht c ∧ b.stone c y = x := by
  rw [m]; constructor
  · rintro ⟨d,r,e,hr,g⟩
    obtain ⟨eq,rfl⟩ := unique hy (Nat.le_of_lt hr) e
    cases Fin.ext eq
    exact ⟨hr,g⟩
  · exact fun a => ⟨c,y,rfl,a⟩


private theorem nonzero (n : Nat) : n ≠ 0 ↔ ∃ i, n.testBit i = true := by
  constructor
  · intro ne
    apply Classical.byContradiction; intro no
    apply ne
    apply Nat.eq_of_testBit_eq
    intro i
    have e : n.testBit i ≠ true := fun e => no ⟨i,e⟩
    simp [Bool.eq_false_iff.mpr e]
  · rintro ⟨i,hi⟩ rfl
    simp at hi

private theorem run_iff (n d : Nat) :
    run n d ≠ 0 ↔ ∃ k, ∀ i : Fin 4, n.testBit (k + d * i.val) = true := by
  rw [nonzero]
  simp only [run, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  apply exists_congr
  intro k
  constructor
  · rintro ⟨⟨a,b'⟩,c,d'⟩ i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    rcases this with rfl|rfl|rfl|rfl
    · exact a
    · rwa [show k + d * (1 : Fin 4).val = d + k by change k+d*1=_; omega]
    · rwa [show k + d * (2 : Fin 4).val = d+d+k by change k+d*2=_; omega]
    · rwa [show k + d * (3 : Fin 4).val = d+(d+d+k) by change k+d*3=_; omega]
  · intro h
    refine ⟨⟨h 0,?_⟩,?_,?_⟩
    · rw [show d+k = k+d*(1 : Fin 4).val by change _=k+d*1; omega]; exact h 1
    · rw [show d+d+k = k+d*(2 : Fin 4).val by change _=k+d*2; omega]; exact h 2
    · rw [show d+(d+d+k) = k+d*(3 : Fin 4).val by change _=k+d*3; omega]; exact h 3

private theorem or_ne (a n : Nat) : a ||| n ≠ 0 ↔ a ≠ 0 ∨ n ≠ 0 := by
  simp only [nonzero, Nat.testBit_or, Bool.or_eq_true, exists_or]

private theorem step {h c r y t d : Nat} (hy : y < h) (ht : t < h)
    (e : ix h r t = ix h c y + d) :
    (d = 1 → r = c ∧ t = y + 1) ∧
    (d = h + 1 → r = c + 1 ∧ t = y) ∧
    (d = h → r = c + 1 ∧ t + 1 = y) ∧
    (d = h + 2 → r = c + 1 ∧ t = y + 1) := by
  have nxt : ix h (c+1) 0 = ix h c 0 + (h+1) := by simp [ix, Nat.mul_succ]
  unfold ix at *
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_⟩
  · exact unique (Nat.le_of_lt ht) hy (by unfold ix; omega)
  · exact unique (Nat.le_of_lt ht) (Nat.le_of_lt hy) (by unfold ix; omega)
  · by_cases yy : y = 0
    · have := unique (Nat.le_of_lt ht) (Nat.le_refl h)
        (show ix h r t = ix h c h by unfold ix; omega)
      omega
    · have := unique (Nat.le_of_lt ht) (by omega : y-1 ≤ h)
        (show ix h r t = ix h (c+1) (y-1) by unfold ix; omega)
      omega
  · exact unique (Nat.le_of_lt ht) hy (by unfold ix; omega)

private theorem from_run (m : Mask b x z) (d : Nat)
    (dir : d = 1 ∨ d = b.h+1 ∨ d = b.h ∨ d = b.h+2)
    (nz : run z d ≠ 0) : Four b x := by
  obtain ⟨k,bits⟩ := (run_iff _ _).mp nz
  have sq := fun i => (m _).mp (bits i)
  let cs := fun i => (sq i).choose
  let ys := fun i => (sq i).choose_spec.choose
  have info (i : Fin 4) : k + d * i.val = ix b.h (cs i) (ys i) ∧ ys i < b.h ∧
      ys i < b.ht (cs i) ∧ b.stone (cs i) (ys i) = x := (sq i).choose_spec.choose_spec
  have adv (i j : Fin 4) (s : j.val = i.val + 1) :=
    step (info i).2.1 (info j).2.1
      (show ix b.h (cs j) (ys j) = ix b.h (cs i) (ys i) + d by
        rw [← (info i).1, ← (info j).1, s, Nat.mul_succ, Nat.add_assoc])
  have a := adv 0 1 rfl
  have g := adv 1 2 rfl
  have t := adv 2 3 rfl
  have aux (off : Fin 4 → Nat) (base : Nat) (pat : Pattern cs off)
      (eq : ∀ i, base + off i = ys i) : Four b x :=
    ⟨cs,off,base,pat,fun i => by rw [eq i]; exact (info i).2⟩
  have fourCases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases dir with h|h|h|h
  · have e := a.1 h; have f := g.1 h; have u := t.1 h
    apply aux (fun i => i.val) (ys 0) (.inl ⟨?_,fun _ => rfl⟩)
    · intro i; rcases fourCases i with rfl|rfl|rfl|rfl <;> omega
    · intro i; rcases fourCases i with rfl|rfl|rfl|rfl <;> omega
  · have e := a.2.1 h; have f := g.2.1 h; have u := t.2.1 h
    apply aux (fun _ => 0) (ys 0) (.inr ⟨?_,.inl fun _ => rfl⟩)
    all_goals intro i; rcases fourCases i with rfl|rfl|rfl|rfl <;> omega
  · have e := a.2.2.1 h; have f := g.2.2.1 h; have u := t.2.2.1 h
    apply aux (fun i => 3 - i.val) (ys 3) (.inr ⟨?_,.inr (.inr fun _ => rfl)⟩)
    all_goals intro i; rcases fourCases i with rfl|rfl|rfl|rfl <;> omega
  · have e := a.2.2.2 h; have f := g.2.2.2 h; have u := t.2.2.2 h
    apply aux (fun i => i.val) (ys 0) (.inr ⟨?_,.inr (.inl fun _ => rfl)⟩)
    all_goals intro i; rcases fourCases i with rfl|rfl|rfl|rfl <;> omega

theorem four_iff (m : Mask b x z) : four b.h z = true ↔ Four b x := by
  simp only [four, bne_iff_ne, or_ne]
  constructor
  · rintro (((v|f)|g)|t)
    · exact from_run m _ (.inl rfl) v
    · exact from_run m _ (.inr (.inl rfl)) f
    · exact from_run m _ (.inr (.inr (.inl rfl))) g
    · exact from_run m _ (.inr (.inr (.inr rfl))) t
  · rintro ⟨cs,off,r,pat,occ⟩
    have place (d k : Nat) (eq : ∀ i : Fin 4, k+d*i.val = ix b.h (cs i) (r+off i)) :
        run z d ≠ 0 :=
      (run_iff _ _).mpr ⟨k, fun i => (m _).mpr ⟨cs i,r+off i,eq i,occ i⟩⟩
    rcases pat with ⟨c,f⟩|⟨c,f|f|f⟩
    · refine .inl (.inl (.inl (place _ (ix b.h (cs 0) r) ?_)))
      intro i; simp [ix,c i,f i,Nat.add_assoc]
    · refine .inl (.inl (.inr (place _ (ix b.h (cs 0) r) ?_)))
      intro i; unfold ix; rw [c i,f i,Nat.mul_add]; omega
    · refine .inr (place _ (ix b.h (cs 0) r) ?_)
      intro i; unfold ix; rw [c i,f i,Nat.mul_add, Nat.succ_mul (b.h + 1)]; omega
    · refine .inl (.inr (place _ (ix b.h (cs 0) (r+3)) ?_))
      intro i; unfold ix; rw [c i,f i,Nat.mul_add, Nat.succ_mul b.h i.val]; omega


theorem file_bit (h c i : Nat) :
    (file h c).testBit i = true ↔ ∃ y, i = ix h c y ∧ y < h := by
  simp only [file,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,ix]
  constructor
  · exact fun ⟨a,b'⟩ => ⟨_,(Nat.add_sub_of_le a).symm,b'⟩
  · rintro ⟨y,rfl,e⟩; omega

theorem Rep.occ (p : Rep b B W) (c : Fin w) (y : Nat) (hy : y ≤ b.h) :
    (B ||| W).testBit (ix b.h c y) = true ↔ y < b.ht c := by
  rw [Nat.testBit_or, Bool.or_eq_true, p.black.cell c hy, p.white.cell c hy]
  have := p.bound c
  cases b.stone c y <;> simp <;> omega

theorem Rep.land (p : Rep b B W) (c : Fin w) :
    landing b.h (B ||| W) c = if b.ht c < b.h then 2 ^ ix b.h c (b.ht c) else 0 := by
  let m := (B ||| W) &&& file b.h c
  have bit (y : Nat) (l : y < b.h) : m.testBit (ix b.h c y) = decide (y < b.ht c) := by
    have f := (file_bit b.h c (ix b.h c y)).mpr ⟨y,rfl,l⟩
    simp only [m,Nat.testBit_and,f,Bool.and_true]
    exact Bool.eq_iff_iff.mpr (by rw [p.occ c _ (Nat.le_of_lt l),decide_eq_true_eq])
  have prev (y : Nat) (l : y < b.h) :
      ((m <<< 1) ||| 2 ^ ((b.h+1)*c.val)).testBit (ix b.h c y) = decide (y ≤ b.ht c) := by
    rw [Nat.testBit_or,Nat.testBit_two_pow, Nat.testBit_shiftLeft]
    cases y with
    | zero => simp [ix]
    | succ y =>
      rw [show ix b.h c (y+1) - 1 = ix b.h c y by unfold ix; omega, bit y (by omega)]
      simp [ix, Nat.succ_le_iff]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  change ((_ ^^^ _) &&& file b.h c).testBit i = _
  rw [Nat.testBit_and]
  by_cases f : (file b.h c).testBit i = true
  · obtain ⟨y,rfl,l⟩ := (file_bit ..).mp f
    rw [f,Bool.and_true,Nat.testBit_xor,bit y l,prev y l]
    split
    · rw [Nat.testBit_two_pow]; simp [ix]
      rcases Nat.lt_trichotomy y (b.ht c) with l'|eq|g
      · simp [l',Nat.le_of_lt l',Nat.ne_of_gt l']
      · simp [eq]
      · simp [Nat.not_lt_of_ge (Nat.le_of_lt g),Nat.not_le_of_gt g,Nat.ne_of_lt g]
    · simp; omega
  · rw [Bool.eq_false_iff.mpr f,Bool.and_false]
    split
    next h =>
      rw [Nat.testBit_two_pow]
      have ne : ix b.h c (b.ht c) ≠ i := fun e => f ((file_bit ..).mpr ⟨_,e.symm,h⟩)
      simp [ne]
    · simp

theorem Rep.legal (p : Rep b B W) (c : Fin w) :
    landing b.h (B ||| W) c ≠ 0 ↔ Free b c := by
  rw [p.land]
  unfold Free
  split <;> simp_all

theorem Rep.drop (p : Rep b B W) (c : Fin w) (legal : Free b c) (a : Bool) :
    Rep (play b c a) (if a then B else B ||| landing b.h (B ||| W) c)
      (if a then W ||| landing b.h (B ||| W) c else W) := by
  have aux (n : Nat) (v : Bool) (mask : Mask b v n) :
      Mask (play b c a) v (if a = v then n ||| landing b.h (B ||| W) c else n) := by
    intro i
    rw [p.land, ite_eq_left (show b.ht c < b.h from legal)]
    have splitEq : (if a = v then n ||| 2 ^ ix b.h c (b.ht c) else n).testBit i = true ↔
        n.testBit i = true ∨ a = v ∧ ix b.h c (b.ht c) = i := by
      by_cases av : a = v <;> simp [av,Nat.testBit_or,Nat.testBit_two_pow]
    rw [splitEq,mask]
    constructor
    · rintro (⟨d,y,rfl,hy,l,s⟩ | ⟨rfl,rfl⟩)
      · refine ⟨d,y,rfl,hy,?_,?_⟩
        · simp only [play]; split <;> omega
        · simp [play, Nat.ne_of_lt l, s]
      · exact ⟨c,b.ht c,rfl,legal,by simp [play],by simp [play]⟩
    · rintro ⟨d,y,rfl,hy,l,s⟩
      simp only [play] at l s ⊢
      by_cases eq : d = c ∧ y = b.ht d
      · obtain ⟨rfl,rfl⟩ := eq
        exact .inr ⟨by simpa using s,rfl⟩
      · refine .inl ⟨d,y,rfl,hy,?_,by simpa [eq] using s⟩
        split at l <;> omega
  refine ⟨fun d => ?_,?_,?_⟩
  · have := p.bound d
    simp only [play]; split
    next e => subst d; exact legal
    · exact this
  · cases a <;> exact aux _ false p.black
  · cases a <;> exact aux _ true p.white

theorem emptyRep (w h : Nat) : Rep (empty w h) 0 0 :=
  ⟨fun _ => Nat.zero_le _,fun _ => by simp [empty],fun _ => by simp [empty]⟩

end C4EvenTheory.Bits

/-! ## BitLeaf -/

/-!
An alternating file can be checked without iterating over rows. The low
`t` bits of the occupied file are all ones, so adding one gives `2^t`.
Reduction modulo three detects the parity of `t`. The set bits of
`2^t / 3` are exactly those positions below `t` with the parity of `t`.
XOR with the corresponding word for the proposed cap leaves precisely
Black's future cells. White's future cells are one row higher.
-/

namespace C4EvenTheory.Bits

def capAt (caps c : Nat) := (caps >>> (4 * c)) % 16
private def topBit (h A c : Nat) := ((A >>> ((h+1)*c)) % 2^h) + 1

def extraB (h A caps c : Nat) :=
  (2 ^ capAt caps c / 3 ^^^ topBit h A c / 3) <<< ((h+1)*c)

private def fileOK (h A W caps c : Nat) : Bool :=
  let t := topBit h A c
  let k := capAt caps c
  let u := 2^k
  decide (k ≤ h) && decide (t ≤ u) && (t % 3 == u % 3) &&
    ((k == h) || four h (W ||| (extraB h A caps c <<< 1)))

def eachFile (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => eachFile f n && f n

private def joinFiles (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => joinFiles f n ||| f n

def oplCheck (h B W caps : Nat) : Bool :=
  let A := B ||| W
  let z := joinFiles (extraB h A caps) 6
  eachFile (fileOK h A W caps) 6 && !four h (B ||| z) && four h (W ||| (z <<< 1))

theorem each_spec {f : Nat → Bool} {n : Nat} (ok : eachFile f n = true)
    (c : Fin n) : f c = true := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ n ih =>
    obtain ⟨smaller, last⟩ := (Bool.and_eq_true _ _).mp ok
    by_cases e : c.val = n
    · rwa [e]
    · exact ih smaller ⟨c, by omega⟩

private theorem join_spec (f : Nat → Nat) (n i : Nat) :
    (joinFiles f n).testBit i = true ↔ ∃ c : Fin n, (f c).testBit i = true := by
  induction n with
  | zero => simp [joinFiles]
  | succ n ih =>
    rw [joinFiles, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨c,h⟩ | h)
      · exact ⟨c.castSucc, h⟩
      · exact ⟨Fin.last _, h⟩
    · rintro ⟨c,h⟩
      by_cases e : c.val = n
      · exact .inr (e ▸ h)
      · exact .inl ⟨⟨c, by omega⟩, h⟩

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

private theorem strip_diff {t k : Nat} (ord : t ≤ k) (par : t % 2 = k % 2) (y : Nat) :
    (2^k / 3 ^^^ 2^t / 3).testBit y = true ↔ t ≤ y ∧ y < k ∧ y % 2 = t % 2 := by
  rw [Nat.testBit_xor]
  have h := strip k y
  have g := strip t y
  cases e : (2^k / 3).testBit y <;> cases d : (2^t / 3).testBit y <;>
    simp [e, d] at h g ⊢ <;> omega

variable {w : Nat} {b : Board w} {B W caps : Nat}

private theorem topBit_eq (p : Rep b B W) (c : Fin w) :
    topBit b.h (B ||| W) c = 2^(b.ht c) := by
  have e : ((B ||| W) >>> ((b.h+1)*c.val)) % 2^b.h = 2^(b.ht c) - 1 := by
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
  unfold topBit
  rw [e, Nat.sub_add_cancel (Nat.two_pow_pos _)]

private def AddMask (b : Board w) (k : Fin w → Nat) (x : Bool) (z : Nat) : Prop :=
  ∀ i, z.testBit i = true ↔ ∃ c : Fin w, ∃ y, i = ix b.h c y ∧
    b.ht c ≤ y ∧ y < k c ∧ decide (y % 2 ≠ b.ht c % 2) = x

def Bounds (b : Board w) (k : Fin w → Nat) : Prop :=
  ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2

variable {k : Fin w → Nat} {z : Nat}

private theorem extra_spec (p : Rep b B W) (c : Fin w) (i : Nat)
    (lo : b.ht c ≤ capAt caps c) (par : capAt caps c % 2 = b.ht c % 2) :
    (extraB b.h (B ||| W) caps c).testBit i = true ↔
      ∃ y, i = ix b.h c y ∧ b.ht c ≤ y ∧ y < capAt caps c ∧
        decide (y % 2 ≠ b.ht c % 2) = false := by
  simp only [extraB, topBit_eq p c, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, strip_diff lo par.symm, decide_eq_false_iff_not, Decidable.not_not, ix]
  constructor
  · intro h
    exact ⟨i - (b.h + 1) * c.val, by omega, h.2⟩
  · rintro ⟨y, eq, h⟩
    omega

private theorem add_join (p : Rep b B W)
    (bd : Bounds b (fun c => capAt caps c)) :
    AddMask b (fun c => capAt caps c) false (joinFiles (extraB b.h (B ||| W) caps) w) := by
  intro i
  rw [join_spec]
  exact exists_congr fun c => extra_spec p c i (bd c).1 (bd c).2.2

private theorem add_single (p : Rep b B W)
    (c : Fin w) (lo : b.ht c ≤ capAt caps c) (par : capAt caps c % 2 = b.ht c % 2) :
    AddMask b (fun j => if j = c then capAt caps c else b.ht j) false
      (extraB b.h (B ||| W) caps c) := by
  intro i
  rw [extra_spec p c i lo par]
  constructor
  · rintro ⟨y,e,t,u,v⟩
    exact ⟨c,y,e,t,by simpa only [ite_true],v⟩
  · rintro ⟨j,y,e,t,u,v⟩
    by_cases eq : j = c
    · subst j
      exact ⟨y,e,t,by simpa only [ite_true] using u,v⟩
    · simp only [ite_eq_right eq] at u
      omega

private theorem AddMask.up (m : AddMask b k false z) (bd : Bounds b k) :
    AddMask b k true (z <<< 1) := by
  intro i
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, m]
  simp only [decide_eq_true_eq,
    decide_eq_false_iff_not, Decidable.not_not, ix]
  constructor
  · rintro ⟨_, c,y,eq,t,u,v⟩
    have := (bd c).2.2
    exact ⟨c,y+1, by omega, by omega, by omega, by omega⟩
  · rintro ⟨c,y,eq,t,u,v⟩
    exact ⟨by omega,c,y-1,by omega,by omega,by omega,by omega⟩

private theorem cap_mask {x : Bool} {a : Nat} (m : Mask b x a)
    (add : AddMask b k x z) (bd : Bounds b k) : Mask (capped b k) x (a ||| z) := by
  intro i
  rw [Nat.testBit_or, Bool.or_eq_true, m, add]
  simp only [capped]
  constructor
  · rintro (⟨c,y,e,h,t,v⟩ | ⟨c,y,e,t,u,v⟩)
    · exact ⟨c,y,e,h,Nat.lt_of_lt_of_le t (bd c).1, by rw [ite_eq_left t, v]⟩
    · exact ⟨c,y,e,Nat.lt_of_lt_of_le u (bd c).2.1,u,by rw [ite_eq_right (Nat.not_lt.mpr t),v]⟩
  · rintro ⟨c,y,e,h,t,v⟩
    split at v
    · next old => exact .inl ⟨c,y,e,h,old,v⟩
    · next fresh => exact .inr ⟨c,y,e,Nat.le_of_not_lt fresh,t,v⟩

theorem one_hit (p : Rep b B W) (c : Fin w) (lo : b.ht c ≤ capAt caps c)
    (hi : capAt caps c ≤ b.h) (par : capAt caps c % 2 = b.ht c % 2)
    (ok : four b.h (W ||| (extraB b.h (B ||| W) caps c <<< 1)) = true) :
    Four (capped b (fun j => if j = c then capAt caps c else b.ht j)) true := by
  have short : Bounds b (fun j => if j = c then capAt caps c else b.ht j) := by
    intro j
    by_cases e : j = c
    · subst j
      simp only [ite_true]
      exact ⟨lo, hi, par⟩
    · simp only [ite_eq_right e]
      exact ⟨Nat.le_refl _, p.bound j, trivial⟩
  have one := add_single (caps := caps) p c lo par
  exact (four_iff (cap_mask p.white (one.up short) short)).mp ok

def completion (h B W caps : Nat) := joinFiles (extraB h (B ||| W) caps) 6

def planCheck (h B W caps : Nat) :=
  eachFile (fileOK h (B ||| W) W caps) 6 &&
    four h (W ||| (completion h B W caps <<< 1))

theorem plan_data {b : Board 6} {B W caps : Nat} (p : Rep b B W)
    (ok : planCheck b.h B W caps = true) :
    let K := fun c : Fin 6 => capAt caps c
    let Z := completion b.h B W caps
    Bounds b K ∧ Mask (capped b K) false (B ||| Z) ∧
      Mask (capped b K) true (W ||| (Z <<< 1)) ∧ Four (capped b K) true ∧
      ∀ c, K c < b.h → Four (capped b (fun d => if d = c then K c else b.ht d)) true := by
  dsimp only
  obtain ⟨checks,hit⟩ := (Bool.and_eq_true ..).mp ok
  let K := fun c : Fin 6 => capAt caps c
  have localOK (c : Fin 6) : b.ht c ≤ K c ∧ K c ≤ b.h ∧ K c % 2 = b.ht c % 2 ∧
      (K c = b.h ∨ four b.h (W ||| (extraB b.h (B ||| W) caps c <<< 1)) = true) := by
    have h := each_spec checks c
    simp only [fileOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      topBit_eq p c, Nat.pow_le_pow_iff_right (by decide : 1 < 2), mod_three] at h
    obtain ⟨⟨⟨bound, lower⟩, parity⟩, stop⟩ := h
    exact ⟨lower, bound, (Nat.succ.inj parity).symm, stop⟩
  have bd : Bounds b K := fun c => ⟨(localOK c).1,(localOK c).2.1,(localOK c).2.2.1⟩
  have add := add_join (caps := caps) p bd
  refine ⟨bd,cap_mask p.black add bd,cap_mask p.white (add.up bd) bd,
    (four_iff (cap_mask p.white (add.up bd) bd)).mp hit,?_⟩
  · intro c stop
    have urgent := (localOK c).2.2.2.resolve_left (Nat.ne_of_lt stop)
    exact one_hit (caps := caps) p c (bd c).1 (bd c).2.1 (bd c).2.2 urgent

theorem opl_data_at {b : Board 6} {B W caps : Nat} (p : Rep b B W)
    (ok : oplCheck b.h B W caps = true) :
    let K := fun c : Fin 6 => capAt caps c
    Bounds b K ∧
      (¬ Four (capped b K) false) ∧ Four (capped b K) true ∧
      ∀ c, K c < b.h → Four (capped b (fun d => if d = c then K c else b.ht d)) true := by
  dsimp only
  simp only [oplCheck, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨checks, clear⟩, hit⟩ := ok
  obtain ⟨bd,mb,_,win,stop⟩ := plan_data (caps := caps) p ((Bool.and_eq_true ..).mpr ⟨checks,hit⟩)
  exact ⟨bd,fun black => Bool.noConfusion (clear.symm.trans ((four_iff mb).mpr black)),win,stop⟩

theorem opl_data {b : Board 6} {B W caps : Nat} (p : Rep b B W)
    (ok : oplCheck b.h B W caps = true) : ∃ K, Bounds b K ∧
      (¬ Four (capped b K) false) ∧ Four (capped b K) true ∧
      ∀ c, K c < b.h → Four (capped b (fun d => if d = c then K c else b.ht d)) true :=
  ⟨_, opl_data_at p ok⟩

theorem opl_sound {b : Board 6} {B W caps : Nat} (p : Rep b B W)
    (ok : oplCheck b.h B W caps = true) : WinFor false b := by
  obtain ⟨k,u,v,s,t⟩ := opl_data p ok
  exact opl b k u v s t

end C4EvenTheory.Bits

/-! ## BitCross -/

/-!
The two post-exchange plans each use six four-bit cap fields. The next
two three-bit fields name the active files. The cap of every other file
must work before the exchange, without relying on either active move.
-/

namespace C4EvenTheory.Bits

def leftFile (caps : Nat) := (caps >>> 48) % 8
def rightFile (caps : Nat) := (caps >>> 51) % 8

private def beforeOK (h B W caps c : Nat) : Bool :=
  c == leftFile caps || c == rightFile caps ||
    (capAt caps c == capAt (caps >>> 24) c &&
      (capAt caps c == h || four h (W ||| (extraB h (B ||| W) caps c <<< 1))))

def crossBy (test : Nat → Nat → Nat → Nat → Bool) (h B W caps : Nat) : Bool :=
  let i := leftFile caps
  let j := rightFile caps
  let x := landing h (B ||| W) i
  let y := landing h (B ||| W) j
  decide (i < 6) && decide (j < 6) && i != j && x != 0 && y != 0 &&
    test h (B ||| x) (W ||| y) caps &&
    test h (B ||| y) (W ||| x) (caps >>> 24) &&
    eachFile (beforeOK h B W caps) 6

def crossCheck := crossBy oplCheck

variable {b : Board 6} {B W caps : Nat}

theorem Rep.exchange_mask (p : Rep b B W) (i j : Fin 6) (ne : i ≠ j)
    (fi : Free b i) (fj : Free b j) :
    Rep (exchange b i j) (B ||| landing b.h (B ||| W) i) (W ||| landing b.h (B ||| W) j) := by
  let u := play b i false
  let P := B ||| landing b.h (B ||| W) i
  have first : Rep u P W := p.drop i fi false
  have ht : u.ht j = b.ht j := ite_eq_right (Ne.symm ne)
  have free : Free u j := by unfold Free; rw [ht]; exact fj
  have second : Rep (exchange b i j) P (W ||| landing u.h (P ||| W) j) :=
    first.drop j free true
  have same : landing u.h (P ||| W) j = landing b.h (B ||| W) j := by
    rw [first.land, p.land, ht]
    rfl
  rwa [same] at second

private theorem after_ok (p : Rep b B W) (ok : oplCheck b.h B W caps = true) :
    OPL b (fun c => capAt caps c) := by
  obtain ⟨v,s,h,u⟩ := opl_data_at p ok
  exact ⟨v,s,h,u⟩

theorem crossBy_data {test : Nat → Nat → Nat → Nat → Bool}
    {F : Board 6 → (Fin 6 → Nat) → Prop}
    (finish : ∀ {a : Board 6} {X Y u : Nat}, Rep a X Y → test a.h X Y u = true →
      F a (fun c => capAt u c))
    (fit : ∀ {a : Board 6} {k}, F a k → Bounds a k)
    (p : Rep b B W) (ok : crossBy test b.h B W caps = true) :
    let r := fun c : Fin 6 => capAt caps c
    let t := fun c : Fin 6 => capAt (caps >>> 24) c
    ∃ i j : Fin 6, i.val = leftFile caps ∧ j.val = rightFile caps ∧
      i ≠ j ∧ Free b i ∧ Free b j ∧
      (∀ c, c ≠ i → c ≠ j → b.ht c ≤ r c ∧ r c ≤ b.h ∧
        r c % 2 = b.ht c % 2 ∧ r c ≤ r c ∧ r c ≤ t c ∧ (r c < b.h →
          Four (capped b (fun d => if d = c then r c else b.ht d)) true)) ∧
      F (exchange b i j) r ∧ F (exchange b j i) t := by
  simp only [crossBy, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨li,lj⟩,distinct⟩,x⟩,y⟩,ij⟩,ji⟩,files⟩ := ok
  let i : Fin 6 := ⟨leftFile caps,li⟩
  let j : Fin 6 := ⟨rightFile caps,lj⟩
  have ne : i ≠ j := fun h => distinct (congrArg Fin.val h)
  have fi := (p.legal i).mp x
  have fj := (p.legal j).mp y
  have left := finish (u := caps) (p.exchange_mask i j ne fi fj) ij
  have right := finish (u := caps >>> 24) (p.exchange_mask j i (Ne.symm ne) fj fi) ji
  refine ⟨i,j,rfl,rfl,ne,fi,fj,?_,left,right⟩
  intro c ci cj
  have e : c.val ≠ leftFile caps := fun eq => ci (Fin.ext eq)
  have d : c.val ≠ rightFile caps := fun eq => cj (Fin.ext eq)
  have passive := each_spec files c
  simp only [beforeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,e,d,false_or] at passive
  have bound := fit left c
  simp only [exchange,play,ite_eq_right ci,ite_eq_right cj] at bound
  refine ⟨bound.1,bound.2.1,bound.2.2,Nat.le_refl _,Nat.le_of_eq passive.1,fun lt => ?_⟩
  exact one_hit (caps := caps) p c bound.1 bound.2.1 bound.2.2
    (passive.2.resolve_left (Nat.ne_of_lt lt))

theorem cross_data (p : Rep b B W) (ok : crossCheck b.h B W caps = true) :
    let r := fun c : Fin 6 => capAt caps c
    let t := fun c : Fin 6 => capAt (caps >>> 24) c
    ∃ i j : Fin 6, i.val = leftFile caps ∧ j.val = rightFile caps ∧
      i ≠ j ∧ Free b i ∧ Free b j ∧
      (∀ c, c ≠ i → c ≠ j → b.ht c ≤ r c ∧ r c ≤ b.h ∧
        r c % 2 = b.ht c % 2 ∧ r c ≤ r c ∧ r c ≤ t c ∧ (r c < b.h →
          Four (capped b (fun d => if d = c then r c else b.ht d)) true)) ∧
      OPL (exchange b i j) r ∧ OPL (exchange b j i) t := by
  exact crossBy_data (F := OPL) (test := oplCheck) (fun q e => after_ok q e)
    (fun a => a.bounds) p ok

theorem cross_sound (p : Rep b B W) (ok : crossCheck b.h B W caps = true) :
    WinFor false b := by
  obtain ⟨i,j,_,_,ne,fi,fj,passive,left,right⟩ := cross_data p ok
  exact cross b i j _ _ _ ne fi fj passive left right

end C4EvenTheory.Bits

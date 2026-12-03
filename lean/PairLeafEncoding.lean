import AirMonotonicity
import ClippingTheorem

namespace PairLeaf180
namespace Encoding

/-! A gap at p is immediately before old row p, with zero-based rows.
    p = ht means insertion above the last stone. The air code is ht + 2.
    The two colour bits refer to absolute row parity. Thus this also
    represents either phase of an alternating inserted pair. -/

structure GapShape (b : Board6) where
  level : Fin 6 → Nat
  valid : ∀ c, level c ≤ b.ht c ∨ level c = b.ht c + 2
  evenBlack : Fin 6 → Bool
  oddBlack : Fin 6 → Bool

structure Chain (b : Board6) (k : Nat) where
  shape : Fin k → GapShape b
  sorted : ∀ (i j : Fin k), i.val ≤ j.val →
    ∀ c, (shape i).level c ≤ (shape j).level c

structure Frame (h k : Nat) where
  base : Board6
  chain : Chain base k
  fits : ∀ c, base.ht c ≤ h
  even : h % 2 = 0

variable {h k : Nat} {b : Board6} {u : Bool}

def levelAt (s : Chain b k) (c : Fin 6) (i : Nat) : Nat :=
  if hi : i < k then (s.shape ⟨i, hi⟩).level c else b.ht c + 2

theorem levelAt_mono (s : Chain b k) (c : Fin 6)
    {i j : Nat} (hij : i ≤ j) (hj : j < k) :
    levelAt s c i ≤ levelAt s c j := by
  have hi : i < k := by omega
  simpa only [levelAt, dite_eq_left hi, dite_eq_left hj] using
    s.sorted ⟨i, hi⟩ ⟨j, hj⟩ hij c

def cutN (f : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if f t ≤ r then t + 1 else cutN f r t

def weight (f : Nat → Nat) (r : Nat) (n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => weight f r n t + (if f t ≤ r then n t else 0)

theorem cutN_le (f : Nat → Nat) (r t : Nat) : cutN f r t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    by_cases ht : f t ≤ r <;> simp [cutN, ht] <;> omega

theorem cutN_spec (f : Nat → Nat) (r t : Nat) :
    (∀ i j, i ≤ j → j < t → f i ≤ f j) →
    ∀ i, i < t → (i < cutN f r t ↔ f i ≤ r) := by
  induction t with
  | zero => intro _ i hi; omega
  | succ t ih =>
    intro hm i hi
    by_cases ht : f t ≤ r
    · rw [cutN, ite_eq_left ht]
      exact ⟨fun _ => Nat.le_trans (hm i t (by omega) (by omega)) ht,
             fun _ => hi⟩
    · rw [cutN, ite_eq_right ht]
      by_cases hit : i < t
      · exact ih (fun a j haj hj => hm a j haj (by omega)) i hit
      · have ei : i = t := by omega
        subst i
        have hc := cutN_le f r t
        omega

theorem weight_all (f : Nat → Nat) (r : Nat) (n : Nat → Nat) (t : Nat) :
    (∀ i, i < t → f i ≤ r) → weight f r n t = sumPrefix n t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hall
    have hh := ih (fun i hi => hall i (by omega))
    simp [weight, sumPrefix, hall t (by omega), hh]

theorem weight_cut (f : Nat → Nat) (r : Nat) (n : Nat → Nat) (t : Nat) :
    (∀ i j, i ≤ j → j < t → f i ≤ f j) →
    weight f r n t = sumPrefix n (cutN f r t) := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hm
    by_cases ht : f t ≤ r
    · have hh := weight_all f r n t (fun i hi =>
        Nat.le_trans (hm i t (by omega) (by omega)) ht)
      simp [weight, cutN, ht, sumPrefix, hh]
    · have hh := ih (fun i j hij hj => hm i j hij (by omega))
      simp [weight, cutN, ht, hh]

theorem stone_gap_prefix (s : Chain b k) (c : Fin 6) (r : Nat) (i : Fin k) :
    i.val < cutN (levelAt s c) r k ↔ (s.shape i).level c ≤ r := by
  have hh := cutN_spec (levelAt s c) r k
    (fun _ _ hij hj => levelAt_mono s c hij hj) i.val i.isLt
  simpa only [levelAt, dite_eq_left i.isLt] using hh

theorem prior_gap_weight (s : Chain b k) (c : Fin 6) (n : Nat → Nat)
    (j : Fin k) :
    weight (levelAt s c) ((s.shape j).level c) n j.val =
      sumPrefix n j.val := by
  apply weight_all
  intro i hi
  have hik : i < k := Nat.lt_trans hi j.isLt
  simpa only [levelAt, dite_eq_left hik] using
    s.sorted ⟨i, hik⟩ j (Nat.le_of_lt hi) c

def rowOf (s : Chain b k) (n : Nat → Nat) (c : Fin 6) (r : Nat) : Nat :=
  r + 2 * weight (levelAt s c) r n k

theorem rowOf_anchor (s : Chain b k) (n : Nat → Nat) (c : Fin 6) (r : Nat) :
    rowOf s n c r = r + 2 * sumPrefix n (cutN (levelAt s c) r k) := by
  unfold rowOf
  rw [weight_cut (levelAt s c) r n k
    (fun _ _ hij hj => levelAt_mono s c hij hj)]

def gapBase (s : Chain b k) (c : Fin 6) (j : Fin k) : Nat :=
  min ((s.shape j).level c) (b.ht c)

/- Original stones occupy their shifted rows. An active gap j occupies
   the half-open interval with prefix indices j and j+1. Zero copies
   give the empty interval. -/
def ink (s : Chain b k) (n : Nat → Nat) (c : Fin 6) (x : Nat) : Prop :=
  (∃ i : Fin (b.ht c),
    b.stoneB c i.val = true ∧ x = rowOf s n c i.val) ∨
  (∃ j : Fin k,
    (s.shape j).level c ≤ b.ht c ∧
    gapBase s c j + 2 * sumPrefix n j.val ≤ x ∧
    x < gapBase s c j + 2 * sumPrefix n (j.val + 1) ∧
    ((x % 2 = 1 ∧ (s.shape j).oddBlack c = true) ∨
     (x % 2 ≠ 1 ∧ (s.shape j).evenBlack c = true)))

noncomputable def seriesBoard (b : Board6) (s : Chain b k)
    (n : Nat → Nat) : Board6 := by
  classical
  exact { ht := fun c => rowOf s n c (b.ht c)
          stoneB := fun c x => decide (ink s n c x) }

noncomputable abbrev Frame.board (g : Frame h k) (n : Nat → Nat) : Board6 :=
  seriesBoard g.base g.chain n

theorem board_ink (g : Frame h k) (n : Nat → Nat) (c : Fin 6) (x : Nat) :
    (g.board n).stoneB c x = true ↔ ink g.chain n c x := by
  classical
  simp [Frame.board, seriesBoard]

@[simp] theorem board_parity (g : Frame h k) (n : Nat → Nat) (c : Fin 6) :
    (g.board n).ht c % 2 = g.base.ht c % 2 := by
  change (g.base.ht c + 2 * weight _ _ _ _) % 2 = _
  omega

def ceiling (h k : Nat) (n : Nat → Nat) (air : Nat) : Nat :=
  h + 2 * sumPrefix n k + 2 * air

theorem board_fits (g : Frame h k) (n : Nat → Nat) (air : Nat) (c : Fin 6) :
    (g.board n).ht c ≤ ceiling h k n air := by
  change rowOf g.chain n c (g.base.ht c) ≤ _
  rw [rowOf_anchor]
  have hs := sumPrefix_mono n (cutN_le (levelAt g.chain c) (g.base.ht c) k)
  have hb := g.fits c
  unfold ceiling
  omega

def Frame.matching (g : Frame h k) (n : Nat → Nat) (M : CrossPairing g.base) :
    CrossPairing (g.board n) where
  partner := M.partner
  partner_invol := by
    intro c hc
    exact M.partner_invol c (by simpa only [board_parity] using hc)
  partner_ne := by
    intro c hc
    exact M.partner_ne c (by simpa only [board_parity] using hc)
  partner_odd := by
    intro c hc
    rw [board_parity]
    exact M.partner_odd c (by simpa only [board_parity] using hc)

def Frame.pull (g : Frame h k) (n : Nat → Nat) (M : CrossPairing (g.board n)) :
    CrossPairing g.base where
  partner := M.partner
  partner_invol := by
    intro c hc
    exact M.partner_invol c (by simpa only [board_parity] using hc)
  partner_ne := by
    intro c hc
    exact M.partner_ne c (by simpa only [board_parity] using hc)
  partner_odd := by
    intro c hc
    simpa only [board_parity] using
      M.partner_odd c (by simpa only [board_parity] using hc)

@[simp] theorem matching_pull (g : Frame h k) (n : Nat → Nat)
    (M : CrossPairing (g.board n)) : g.matching n (g.pull n M) = M := by
  cases M
  rfl

theorem orient_iff (g : Frame h k) (n : Nat → Nat) (M : CrossPairing g.base)
    (o : Fin 6 → Bool) :
    ValidOrient (g.board n) (g.matching n M) o ↔ ValidOrient g.base M o := by
  simp only [ValidOrient, Frame.matching, board_parity]

/- Finite enumerations, including all 16 masks and all 64 orientations. -/

structure Cover (α : Type) where
  xs : List α
  mem : ∀ a, a ∈ xs

def fins : (d : Nat) → Cover (Fin d)
  | 0 => ⟨[], fun i => Fin.elim0 i⟩
  | d + 1 =>
    ⟨0 :: (fins d).xs.map Fin.succ, by
      intro i
      cases i using Fin.cases
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr
          (Or.inr (List.mem_map.mpr ⟨_, (fins d).mem _, rfl⟩))⟩

def bits : Cover Bool :=
  ⟨[false, true], by intro a; cases a <;> simp⟩

private def addHead {α : Type} {d : Nat} (a : α) (f : Fin d → α) :
    Fin (d + 1) → α := Fin.cases a f

def tables {α : Type} (s : Cover α) : (d : Nat) → Cover (Fin d → α)
  | 0 =>
    ⟨[fun i => Fin.elim0 i], by
      intro f
      have hh : f = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      exact List.mem_cons.mpr (Or.inl hh)⟩
  | d + 1 =>
    ⟨s.xs.flatMap (fun a => (tables s d).xs.map (addHead a)), by
      intro f
      apply List.mem_flatMap.mpr
      refine ⟨f 0, s.mem _, List.mem_map.mpr ?_⟩
      refine ⟨fun i => f i.succ, (tables s d).mem _, ?_⟩
      funext i
      cases i using Fin.cases <;> rfl⟩

inductive Line where
  | v  (c : Fin 6)
  | hz (c : Fin 3)
  | up (c : Fin 3)
  | dn (c : Fin 3)

def lines : Cover Line :=
  ⟨(fins 6).xs.map Line.v ++ (fins 3).xs.map Line.hz ++
   (fins 3).xs.map Line.up ++ (fins 3).xs.map Line.dn, by
    intro a
    cases a <;> simp [List.mem_map, (fins 6).mem, (fins 3).mem]⟩

private theorem colOK (c : Fin 3) : c.val + 3 < 6 := by omega

def Line.win (a : Line) (y : Nat) : Window4 :=
  match a with
  | .v c  => ⟨.vert, c.val, y, c.isLt⟩
  | .hz c => ⟨.horiz, c.val, y, colOK c⟩
  | .up c => ⟨.diagUp, c.val, y, colOK c⟩
  | .dn c => ⟨.diagDown, c.val, y, colOK c⟩

def Line.col (a : Line) (i : Fin 4) : Fin 6 := (a.win 0).col i

def Line.dy (a : Line) (i : Fin 4) : Nat :=
  match a with
  | .v _ | .up _ => i.val
  | .hz _ => 0
  | .dn _ => 3 - i.val

theorem dy_le (a : Line) (i : Fin 4) : a.dy i ≤ 3 := by
  cases a <;> simp only [Line.dy] <;> omega

@[simp] theorem win_col (a : Line) (y : Nat) (i : Fin 4) :
    (a.win y).col i = a.col i := by cases a <;> rfl

@[simp] theorem win_row (a : Line) (y : Nat) (i : Fin 4) :
    (a.win y).row i = y + a.dy i := by cases a <;> rfl

theorem covers_window (w : Window4) : ∃ (a : Line) (y : Nat), a.win y = w := by
  rcases w with ⟨d,c,y,hc⟩
  cases d with
  | vert => exact ⟨.v ⟨c,hc⟩, y, rfl⟩
  | horiz =>
    change c + 3 < 6 at hc
    exact ⟨.hz ⟨c,by omega⟩, y, rfl⟩
  | diagUp =>
    change c + 3 < 6 at hc
    exact ⟨.up ⟨c,by omega⟩, y, rfl⟩
  | diagDown =>
    change c + 3 < 6 at hc
    exact ⟨.dn ⟨c,by omega⟩, y, rfl⟩

private theorem cells4 (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro f; exact ⟨f 0, f 1, f 2, f 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    have e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases e with e | e | e | e
    · have h' : i = 0 := Fin.ext e
      simpa only [h'] using h0
    · have h' : i = 1 := Fin.ext e
      simpa only [h'] using h1
    · have h' : i = 2 := Fin.ext e
      simpa only [h'] using h2
    · have h' : i = 3 := Fin.ext e
      simpa only [h'] using h3

def FourAt (P : Fin 6 → Nat → Prop) (r : Nat) : Prop :=
  ∃ a : Line, ∀ i : Fin 4, P (a.col i) (r + a.dy i)

theorem four_iff (P : Fin 6 → Nat → Prop) :
    hasFourProp P ↔ ∃ r : Nat, FourAt P r := by
  constructor
  · intro h4
    rcases h4 with hv | hh | hu | hd
    · obtain ⟨c,r,hs⟩ := hv
      exact ⟨r, .v c, (cells4 _).mpr hs⟩
    · obtain ⟨c,hc,r,hs⟩ := hh
      exact ⟨r, .hz ⟨c,by omega⟩, (cells4 _).mpr hs⟩
    · obtain ⟨c,hc,r,hs⟩ := hu
      exact ⟨r, .up ⟨c,by omega⟩, (cells4 _).mpr hs⟩
    · obtain ⟨c,hc,r,hs⟩ := hd
      exact ⟨r, .dn ⟨c,by omega⟩, (cells4 _).mpr hs⟩
  · rintro ⟨r,a,hs⟩
    have hh := (cells4 _).mp hs
    cases a with
    | v c  => exact Or.inl ⟨c,r,hh⟩
    | hz c => exact Or.inr (Or.inl ⟨c.val,colOK c,r,hh⟩)
    | up c => exact Or.inr (Or.inr (Or.inl ⟨c.val,colOK c,r,hh⟩))
    | dn c => exact Or.inr (Or.inr (Or.inr ⟨c.val,colOK c,r,hh⟩))

/- Syntax with construction-time bounds. u=false excludes varZ. -/

structure F (h k : Nat) (u : Bool) where
  raw : BExpr h k
  bounded : ExprBound 5 raw
  clean : u = false → ExprNoVar Term.varZ raw

def Sat (n : Nat → Nat) (y z : Nat) (p : F h k u) : Prop :=
  evalBExpr n (y : Int) (z : Int) p.raw

noncomputable def flag (P : Prop) : F h k u := by
  classical
  exact if P then ⟨.tt, True.intro, fun _ => True.intro⟩
             else ⟨.ff, True.intro, fun _ => True.intro⟩

@[simp] theorem sat_flag (P : Prop) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (flag P : F h k u) ↔ P := by
  classical
  by_cases hp : P <;> simp [flag, hp, Sat, evalBExpr]

def both (p q : F h k u) : F h k u :=
  ⟨.conj p.raw q.raw, ⟨p.bounded,q.bounded⟩, fun e => ⟨p.clean e,q.clean e⟩⟩

def eitherF (p q : F h k u) : F h k u :=
  ⟨.disj p.raw q.raw, ⟨p.bounded,q.bounded⟩, fun e => ⟨p.clean e,q.clean e⟩⟩

def negF (p : F h k u) : F h k u := ⟨.neg p.raw,p.bounded,p.clean⟩

@[simp] theorem sat_both (n : Nat → Nat) (y z : Nat) (p q : F h k u) :
    Sat n y z (both p q) ↔ Sat n y z p ∧ Sat n y z q := Iff.rfl

@[simp] theorem sat_either (n : Nat → Nat) (y z : Nat) (p q : F h k u) :
    Sat n y z (eitherF p q) ↔ Sat n y z p ∨ Sat n y z q := Iff.rfl

@[simp] theorem sat_neg (n : Nat → Nat) (y z : Nat) (p : F h k u) :
    Sat n y z (negF p) ↔ ¬ Sat n y z p := Iff.rfl

def impF (p q : F h k u) : F h k u := eitherF (negF p) q

@[simp] theorem sat_imp (n : Nat → Nat) (y z : Nat) (p q : F h k u) :
    Sat n y z (impF p q) ↔ (Sat n y z p → Sat n y z q) := by
  change (¬ Sat n y z p ∨ Sat n y z q) ↔ _
  constructor
  · intro hh hp
    exact hh.elim (fun hn => False.elim (hn hp)) id
  · intro hh
    by_cases hp : Sat n y z p
    · exact Or.inr (hh hp)
    · exact Or.inl hp

def equivF (p q : F h k u) : F h k u := both (impF p q) (impF q p)

@[simp] theorem sat_equiv (n : Nat → Nat) (y z : Nat) (p q : F h k u) :
    Sat n y z (equivF p q) ↔ (Sat n y z p ↔ Sat n y z q) := by
  simp only [equivF, sat_both, sat_imp]
  exact ⟨fun a => ⟨a.1,a.2⟩, fun a => ⟨a.mp,a.mpr⟩⟩

noncomputable def anyList {α : Type} (f : α → F h k u) : List α → F h k u
  | [] => flag False
  | a :: as => eitherF (f a) (anyList f as)

private theorem sat_anyList {α : Type} (f : α → F h k u)
    (n : Nat → Nat) (y z : Nat) (xs : List α) :
    Sat n y z (anyList f xs) ↔ ∃ x ∈ xs, Sat n y z (f x) := by
  induction xs with
  | nil => simp [anyList]
  | cons a xs ih =>
    change (Sat n y z (f a) ∨ Sat n y z (anyList f xs)) ↔ _
    rw [ih]
    constructor
    · rintro (ha | ⟨x,hx,hp⟩)
      · exact ⟨a,List.mem_cons.mpr (Or.inl rfl),ha⟩
      · exact ⟨x,List.mem_cons.mpr (Or.inr hx),hp⟩
    · rintro ⟨x,hx,hp⟩
      rcases List.mem_cons.mp hx with e | e
      · subst x; exact Or.inl hp
      · exact Or.inr ⟨x,e,hp⟩

noncomputable def anyC {α : Type} (s : Cover α) (f : α → F h k u) :=
  anyList f s.xs

@[simp] theorem sat_anyC {α : Type} (s : Cover α) (f : α → F h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (anyC s f) ↔ ∃ x, Sat n y z (f x) := by
  rw [anyC, sat_anyList]
  exact ⟨fun ⟨x,_,hp⟩ => ⟨x,hp⟩, fun ⟨x,hp⟩ => ⟨x,s.mem x,hp⟩⟩

noncomputable def allC {α : Type} (s : Cover α) (f : α → F h k u) :=
  negF (anyC s (fun x => negF (f x)))

@[simp] theorem sat_allC {α : Type} (s : Cover α) (f : α → F h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (allC s f) ↔ ∀ x, Sat n y z (f x) := by
  simp only [allC, sat_neg, sat_anyC]
  constructor
  · intro hn x
    exact Classical.byContradiction fun hx => hn ⟨x,hx⟩
  · intro hp he
    obtain ⟨x,hx⟩ := he
    exact hx (hp x)

structure Loc (h k : Nat) (u : Bool) where
  t : Term h k
  d : Nat
  small : d ≤ 4
  clean : u = false → t ≠ Term.varZ

def Loc.val (a : Loc h k u) (n : Nat → Nat) (y z : Nat) : Nat :=
  (match a.t with
   | .anchor p => p.a + 2 * sumPrefix n p.idx
   | .varY => y
   | .varZ => z) + a.d

private theorem cast_val (a : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    (a.val n y z : Int) = evalTerm n y z a.t + (a.d : Int) := by
  rcases a with ⟨t,d,hs,hc⟩
  cases t <;> simp [Loc.val, evalTerm, evalAnchor] <;> omega

def leF (a b : Loc h k u) : F h k u :=
  ⟨.atom (.diff a.t b.t ((b.d : Int) - (a.d : Int))), by
     change -(5 : Int) ≤ (b.d : Int) - (a.d : Int) ∧
       (b.d : Int) - (a.d : Int) ≤ 5
     have ha := a.small
     have hb := b.small
     omega,
   fun e => ⟨a.clean e,b.clean e⟩⟩

@[simp] theorem sat_le (a b : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (leF a b) ↔ a.val n y z ≤ b.val n y z := by
  change (evalTerm n y z a.t - evalTerm n y z b.t ≤
    (b.d : Int) - (a.d : Int)) ↔ _
  have ha := cast_val a n y z
  have hb := cast_val b n y z
  omega

def ltF (a b : Loc h k u) := negF (leF b a)
def eqF (a b : Loc h k u) := both (leF a b) (leF b a)

@[simp] theorem sat_lt (a b : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (ltF a b) ↔ a.val n y z < b.val n y z := by
  simp only [ltF, sat_neg, sat_le]
  omega

@[simp] theorem sat_eq (a b : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (eqF a b) ↔ a.val n y z = b.val n y z := by
  simp only [eqF, sat_both, sat_le]
  omega

def oddF (a : Loc h k u) : F h k u :=
  ⟨.atom (.mod2 a.t (decide (a.d % 2 = 0))), True.intro, a.clean⟩

@[simp] theorem sat_odd (a : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (oddF a) ↔ a.val n y z % 2 = 1 := by
  change (evalTerm n y z a.t % 2 = (if decide (a.d % 2 = 0) then 1 else 0)) ↔ _
  have hh := cast_val a n y z
  by_cases hd : a.d % 2 = 0 <;> simp [hd] <;> omega

def aLoc (p : Anchor h k) (d : Nat) (hd : d ≤ 4) : Loc h k u :=
  ⟨.anchor p,d,hd,by intro _ e; cases e⟩

def yLoc (d : Nat) (hd : d ≤ 4) : Loc h k u :=
  ⟨.varY,d,hd,by intro _ e; cases e⟩

def zLoc (d : Nat) (hd : d ≤ 4) : Loc h k true :=
  ⟨.varZ,d,hd,by intro e; cases e⟩

def byRow (a : Line) (i : Fin 4) : Loc h k u :=
  yLoc (a.dy i) (by have := dy_le a i; omega)

def byNext (a : Line) (i : Fin 4) : Loc h k u :=
  yLoc (a.dy i + 1) (by have := dy_le a i; omega)

def wzRow (a : Line) (i : Fin 4) : Loc h k true :=
  zLoc (a.dy i) (by have := dy_le a i; omega)

@[simp] theorem val_byRow (a : Line) (i : Fin 4) (n : Nat → Nat) (y z : Nat) :
    (byRow a i : Loc h k u).val n y z = y + a.dy i := rfl

@[simp] theorem val_byNext (a : Line) (i : Fin 4) (n : Nat → Nat) (y z : Nat) :
    (byNext a i : Loc h k u).val n y z = (y + a.dy i) + 1 := by
  change y + (a.dy i + 1) = _
  omega

@[simp] theorem val_wzRow (a : Line) (i : Fin 4) (n : Nat → Nat) (y z : Nat) :
    (wzRow a i : Loc h k true).val n y z = z + a.dy i := rfl

def oldL (g : Frame h k) (c : Fin 6) (r : Nat) (hr : r ≤ h) : Loc h k u :=
  aLoc ⟨r,cutN (levelAt g.chain c) r k,hr,cutN_le _ _ _⟩ 0 (by decide)

@[simp] theorem val_old (g : Frame h k) (c : Fin 6) (r : Nat) (hr : r ≤ h)
    (n : Nat → Nat) (y z : Nat) :
    (oldL g c r hr : Loc h k u).val n y z = rowOf g.chain n c r := by
  rw [rowOf_anchor]
  rfl

def topL (g : Frame h k) (c : Fin 6) : Loc h k u :=
  oldL g c (g.base.ht c) (g.fits c)

@[simp] theorem val_top (g : Frame h k) (c : Fin 6) (n : Nat → Nat) (y z : Nat) :
    (topL g c : Loc h k u).val n y z = (g.board n).ht c :=
  val_old g c (g.base.ht c) (g.fits c) n y z

def roundL (g : Frame h k) (c : Fin 6) : Loc h k u :=
  aLoc ⟨g.base.ht c + g.base.ht c % 2,
        cutN (levelAt g.chain c) (g.base.ht c) k,
        by have hf := g.fits c; have he := g.even; omega,
        cutN_le _ _ _⟩ 0 (by decide)

@[simp] theorem val_round (g : Frame h k) (c : Fin 6) (n : Nat → Nat) (y z : Nat) :
    (roundL g c : Loc h k u).val n y z =
      (g.board n).ht c + (g.board n).ht c % 2 := by
  rw [board_parity]
  change (g.base.ht c + g.base.ht c % 2) +
    2 * sumPrefix n (cutN (levelAt g.chain c) (g.base.ht c) k) =
    rowOf g.chain n c (g.base.ht c) + g.base.ht c % 2
  rw [rowOf_anchor]
  omega

def edgeL (g : Frame h k) (c : Fin 6) (j : Fin k) (t : Nat) (ht : t ≤ k) :
    Loc h k u :=
  aLoc ⟨gapBase g.chain c j,t,Nat.le_trans (Nat.min_le_right _ _) (g.fits c),ht⟩
    0 (by decide)

@[simp] theorem val_edge (g : Frame h k) (c : Fin 6) (j : Fin k)
    (t : Nat) (ht : t ≤ k) (n : Nat → Nat) (y z : Nat) :
    (edgeL g c j t ht : Loc h k u).val n y z =
      gapBase g.chain c j + 2 * sumPrefix n t := rfl

def capL (h k : Nat) (e : Fin 2) : Loc h k u :=
  aLoc ⟨h,k,Nat.le_refl _,Nat.le_refl _⟩ (2 * e.val) (by omega)

@[simp] theorem val_cap (e : Fin 2) (n : Nat → Nat) (y z : Nat) :
    (capL h k e : Loc h k u).val n y z = ceiling h k n e.val := rfl

/- Cell predicates. -/

noncomputable section

def inkE (g : Frame h k) (c : Fin 6) (r : Loc h k u) : F h k u :=
  eitherF
    (anyC (fins (g.base.ht c)) fun i =>
      both (flag (g.base.stoneB c i.val = true))
        (eqF r (oldL g c i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits c)))))
    (anyC (fins k) fun j =>
      both (flag ((g.chain.shape j).level c ≤ g.base.ht c))
        (both (leF (edgeL g c j j.val (Nat.le_of_lt j.isLt)) r)
          (both (ltF r (edgeL g c j (j.val + 1) j.isLt))
            (eitherF
              (both (oddF r) (flag ((g.chain.shape j).oddBlack c = true)))
              (both (negF (oddF r)) (flag ((g.chain.shape j).evenBlack c = true)))))))

@[simp] theorem sat_ink (g : Frame h k) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (inkE g c r) ↔ (g.board n).stoneB c (r.val n y z) = true := by
  rw [board_ink]
  simp only [inkE, ink, sat_either, sat_anyC, sat_both, sat_flag, sat_eq,
    val_old, sat_le, val_edge, sat_lt, sat_odd, sat_neg]

def blackE (g : Frame h k) (c : Fin 6) (r : Loc h k u) :=
  both (ltF r (topL g c)) (inkE g c r)

def whiteE (g : Frame h k) (c : Fin 6) (r : Loc h k u) :=
  both (ltF r (topL g c)) (negF (inkE g c r))

@[simp] theorem sat_black (g : Frame h k) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (blackE g c r) ↔ isBlackStone (g.board n) c (r.val n y z) := by
  simp only [blackE, isBlackStone, sat_both, sat_lt, val_top, sat_ink]

@[simp] theorem sat_white (g : Frame h k) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (whiteE g c r) ↔ isWhiteStone (g.board n) c (r.val n y z) := by
  simp only [whiteE, isWhiteStone, sat_both, sat_lt, val_top, sat_neg, sat_ink]
  cases (g.board n).stoneB c (r.val n y z) <;> simp

def upperE (g : Frame h k) (e : Fin 2) (c : Fin 6) (r : Loc h k u) :=
  both (leF (roundL g c) r) (both (ltF r (capL h k e)) (oddF r))

def lowerE (g : Frame h k) (e : Fin 2) (c : Fin 6) (r : Loc h k u) :=
  both (leF (roundL g c) r) (both (ltF r (capL h k e)) (negF (oddF r)))

def crossE (g : Frame h k) (c : Fin 6) (r : Loc h k u) :=
  both (flag (g.base.ht c % 2 = 1)) (eqF r (topL g c))

@[simp] theorem sat_upper (g : Frame h k) (e : Fin 2) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (upperE g e c r) ↔
      isUpperVert (ceiling h k n e.val) (g.board n) c (r.val n y z) := by
  simp only [upperE, isUpperVert, sat_both, sat_le, sat_lt, sat_odd,
    val_round, val_cap]

@[simp] theorem sat_lower (g : Frame h k) (e : Fin 2) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (lowerE g e c r) ↔
      isLowerVert (ceiling h k n e.val) (g.board n) c (r.val n y z) := by
  simp only [lowerE, isLowerVert, sat_both, sat_le, sat_lt, sat_neg, sat_odd,
    val_round, val_cap]
  have hh : (¬ r.val n y z % 2 = 1) ↔ r.val n y z % 2 = 0 := by omega
  rw [hh]

@[simp] theorem sat_cross (g : Frame h k) (c : Fin 6) (r : Loc h k u)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (crossE g c r) ↔ isCrossCell (g.board n) c (r.val n y z) := by
  simp only [crossE, isCrossCell, sat_both, sat_flag, sat_eq, val_top, board_parity]

abbrev Orient := Fin 6 → Bool
abbrev Mask := Fin 4 → Bool

def fullE (g : Frame h k) (e : Fin 2) (o : Orient) (c : Fin 6) (r : Loc h k u) :=
  eitherF (whiteE g c r)
    (eitherF (upperE g e c r) (both (crossE g c r) (flag (o c = true))))

def candE (g : Frame h k) (e : Fin 2) (o : Orient) (c : Fin 6) (r : Loc h k u) :=
  eitherF (blackE g c r)
    (eitherF (lowerE g e c r) (both (crossE g c r) (flag (o c = false))))

@[simp] theorem sat_full (g : Frame h k) (e : Fin 2) (o : Orient) (c : Fin 6)
    (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (fullE g e o c r) ↔
      Wfull (ceiling h k n e.val) (g.board n) o c (r.val n y z) := by
  simp only [fullE, Wfull, sat_either, sat_white, sat_upper, sat_both,
    sat_cross, sat_flag]

@[simp] theorem sat_cand (g : Frame h k) (e : Fin 2) (o : Orient) (c : Fin 6)
    (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (candE g e o c r) ↔
      candB (ceiling h k n e.val) (g.board n) o c (r.val n y z) := by
  simp only [candE, candB, sat_either, sat_black, sat_lower, sat_both,
    sat_cross, sat_flag]

def forcedE (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2) (o : Orient)
    (a : Line) (last : Fin 4) (c : Fin 6) (r : Loc h k true) : F h k true :=
  let verticallyForced := anyC (fins 4) fun i =>
    both (flag (a.col i = c))
      (both (leF (topL g c) (byRow a i))
        (eitherF (ltF r (byRow a i))
          (both (flag (i ≠ last))
            (both (leF (roundL g c) (byRow a i)) (leF r (byNext a i))))))
  let crossForced := anyC (fins 4) fun i =>
    let d := a.col i
    both (flag (d = c ∨ d = M.partner c))
      (eitherF (ltF (topL g d) (byRow a i))
        (both (eqF (byRow a i) (topL g d))
          (both (flag (g.base.ht d % 2 = 1)) (flag (i ≠ last)))))
  eitherF (whiteE g c r)
    (eitherF (both (upperE g e c r) verticallyForced)
      (both (crossE g c r) (both (flag (o c = true)) crossForced)))

@[simp] theorem sat_forced (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (last : Fin 4) (c : Fin 6)
    (r : Loc h k true) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (forcedE g M e o a last c r) ↔
      forcedWhite (ceiling h k n e.val) (g.board n) (g.matching n M) o
        (a.win y) last c (r.val n y z) := by
  simp only [forcedE, forcedWhite, Frame.matching, sat_either, sat_white,
    sat_both, sat_upper, sat_cross, sat_flag, sat_anyC, sat_le, sat_lt,
    sat_eq, val_top, val_round, val_byRow, val_byNext, win_col, win_row,
    board_parity]

def freeE (g : Frame h k) (a : Line) (i : Fin 4) : F h k false :=
  leF (topL g (a.col i)) (byRow a i)

def maskE (g : Frame h k) (a : Line) (m : Mask) : F h k false :=
  allC (fins 4) fun i => equivF (flag (m i = true)) (freeE g a i)

def MaskAt (b : Board6) (w : Window4) (m : Mask) : Prop :=
  ∀ i, m i = true ↔ b.ht (w.col i) ≤ w.row i

@[simp] theorem sat_mask (g : Frame h k) (a : Line) (m : Mask)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (maskE g a m) ↔ MaskAt (g.board n) (a.win y) m := by
  simp only [maskE, freeE, MaskAt, sat_allC, sat_equiv, sat_flag, sat_le,
    val_top, val_byRow, win_col, win_row]

def candAll (g : Frame h k) (e : Fin 2) (o : Orient) (a : Line) : F h k false :=
  allC (fins 4) fun i => candE g e o (a.col i) (byRow a i)

def Candidates (H : Nat) (b : Board6) (o : Orient) (w : Window4) : Prop :=
  ∀ i : Fin 4, candB H b o (w.col i) (w.row i)

@[simp] theorem sat_candidates (g : Frame h k) (e : Fin 2) (o : Orient)
    (a : Line) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (candAll g e o a) ↔
      Candidates (ceiling h k n e.val) (g.board n) o (a.win y) := by
  simp only [candAll, Candidates, sat_allC, sat_cand, val_byRow, win_col, win_row]

def gravityE (g : Frame h k) (a : Line) (last : Fin 4) : F h k false :=
  both (freeE g a last)
    (allC (fins 4) fun i =>
      impF (freeE g a i)
        (impF (flag (a.col i = a.col last)) (leF (byRow a i) (byRow a last))))

@[simp] theorem sat_gravity (g : Frame h k) (a : Line) (last : Fin 4)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (gravityE g a last) ↔ ValidGravityLast (g.board n) (a.win y) last := by
  simp only [gravityE, freeE, ValidGravityLast, sat_both, sat_allC, sat_imp,
    sat_flag, sat_le, val_top, val_byRow, win_col, win_row]

def witnessE (cell : Fin 6 → Loc h k true → F h k true) : F h k true :=
  anyC lines fun a => allC (fins 4) fun i => cell (a.col i) (wzRow a i)

@[simp] theorem sat_fullWitness (g : Frame h k) (e : Fin 2) (o : Orient)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (witnessE (fullE g e o)) ↔
      FourAt (Wfull (ceiling h k n e.val) (g.board n) o) z := by
  simp only [witnessE, FourAt, sat_anyC, sat_allC, sat_full, val_wzRow]

@[simp] theorem sat_forcedWitness (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (last : Fin 4)
    (n : Nat → Nat) (y z : Nat) :
    Sat n y z (witnessE (forcedE g M e o a last)) ↔
      FourAt (forcedWhite (ceiling h k n e.val) (g.board n) (g.matching n M)
        o (a.win y) last) z := by
  simp only [witnessE, FourAt, sat_anyC, sat_allC, sat_forced, val_wzRow]

/- Guard the two integer quantifiers independently. -/

structure ValidSentence5 (h k : Nat) where
  phi : BExpr h k
  psi : BExpr h k
  noZ : ExprNoVar Term.varZ phi
  phiBound : ExprBound 5 phi
  psiBound : ExprBound 5 psi

def ValidSentence5.Holds (s : ValidSentence5 h k) (n : Nat → Nat) : Prop :=
  ∀ y : Int, evalBExpr n y 0 s.phi → ∃ z : Int, evalBExpr n y z s.psi

abbrev nonnegE (t : Term h k) : BExpr h k :=
  .atom (.diff (.anchor ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩) t 0)

def natS (p : F h k false) (q : F h k true) : ValidSentence5 h k where
  phi := .conj (nonnegE .varY) p.raw
  psi := .conj (nonnegE .varZ) q.raw
  noZ := by
    exact ⟨⟨(fun he => by cases he), (fun he => by cases he)⟩, p.clean rfl⟩
  phiBound := ⟨⟨by omega, by omega⟩, p.bounded⟩
  psiBound := ⟨⟨by omega, by omega⟩, q.bounded⟩

theorem natS_ok (p : F h k false) (q : F h k true) (n : Nat → Nat) :
    (natS p q).Holds n ↔
      ∀ y : Nat, Sat n y 0 p → ∃ z : Nat, Sat n y z q := by
  have hg (t : Term h k) (y z : Int) :
      evalBExpr n y z (nonnegE t) ↔ 0 ≤ evalTerm n y z t := by
    change (0 : Int) - evalTerm n y z t ≤ 0 ↔ _
    omega
  unfold ValidSentence5.Holds natS Sat
  simp only [evalBExpr, evalAtom, evalTerm, evalAnchor, sumPrefix]
  constructor
  · intro f y hp
    obtain ⟨z,hz,hq⟩ := f (y : Int) ⟨by omega,hp⟩
    cases z with
    | ofNat z => exact ⟨z,hq⟩
    | negSucc z => omega
  · intro f y hp
    cases y with
    | ofNat y =>
      obtain ⟨z,hq⟩ := f y hp.2
      exact ⟨(z : Int),by omega,hq⟩
    | negSucc y =>
      have hh := hp.1
      omega

def fullS (g : Frame h k) (e : Fin 2) (o : Orient) : ValidSentence5 h k :=
  natS (flag True) (witnessE (fullE g e o))

def preE (g : Frame h k) (e : Fin 2) (o : Orient) (a : Line) (m : Mask) :=
  both (maskE g a m) (candAll g e o a)

def emptyS (g : Frame h k) (e : Fin 2) (o : Orient) (a : Line) (m : Mask) :=
  natS (preE g e o a m) (flag (∃ i, m i = true))

def forceS (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2)
    (o : Orient) (a : Line) (m : Mask) (last : Fin 4) :=
  natS (both (preE g e o a m) (gravityE g a last))
    (witnessE (forcedE g M e o a last))

private theorem fullS_ok (g : Frame h k) (e : Fin 2) (o : Orient)
    (n : Nat → Nat) :
    (fullS g e o).Holds n ↔ hasFourProp (Wfull (ceiling h k n e.val) (g.board n) o) := by
  rw [fullS, natS_ok, four_iff]
  simp only [sat_flag, sat_fullWitness]
  exact ⟨fun f => f 0 True.intro, fun hh _ _ => hh⟩

private theorem emptyS_ok (g : Frame h k) (e : Fin 2) (o : Orient)
    (a : Line) (m : Mask) (n : Nat → Nat) :
    (emptyS g e o a m).Holds n ↔
      ∀ y : Nat, (MaskAt (g.board n) (a.win y) m ∧
        Candidates (ceiling h k n e.val) (g.board n) o (a.win y)) →
        ∃ i, m i = true := by
  simp only [emptyS, natS_ok, preE, sat_both, sat_mask, sat_candidates, sat_flag]
  constructor
  · intro f y hp
    exact (f y hp).elim (fun _ h' => h')
  · intro f y hp
    exact ⟨0,f y hp⟩

private theorem forceS_ok (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (m : Mask) (last : Fin 4)
    (n : Nat → Nat) :
    (forceS g M e o a m last).Holds n ↔
      ∀ y : Nat, ((MaskAt (g.board n) (a.win y) m ∧
        Candidates (ceiling h k n e.val) (g.board n) o (a.win y)) ∧
        ValidGravityLast (g.board n) (a.win y) last) →
        hasFourProp (forcedWhite (ceiling h k n e.val) (g.board n)
          (g.matching n M) o (a.win y) last) := by
  simp only [forceS, natS_ok, preE, sat_both, sat_mask, sat_candidates,
    sat_gravity, sat_forcedWitness, four_iff]

def Runs (xs : List (ValidSentence5 h k)) (n : Nat → Nat) : Prop :=
  ∀ s ∈ xs, s.Holds n

def gather {α : Type} (c : Cover α) (f : α → List (ValidSentence5 h k)) :=
  c.xs.flatMap f

private theorem runs_gather {α : Type} (c : Cover α)
    (f : α → List (ValidSentence5 h k)) (n : Nat → Nat) :
    Runs (gather c f) n ↔ ∀ a, Runs (f a) n := by
  constructor
  · intro hh a s hs
    exact hh s (List.mem_flatMap.mpr ⟨a,c.mem a,hs⟩)
  · intro hh s hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    exact hh a s ha

private theorem runs_cons (s : ValidSentence5 h k) (xs : List (ValidSentence5 h k))
    (n : Nat → Nat) : Runs (s :: xs) n ↔ s.Holds n ∧ Runs xs n := by
  constructor
  · intro hh
    exact ⟨hh s (List.mem_cons.mpr (Or.inl rfl)),
      fun t ht => hh t (List.mem_cons.mpr (Or.inr ht))⟩
  · rintro ⟨hs,hx⟩ t ht
    rcases List.mem_cons.mp ht with e | e
    · subst t; exact hs
    · exact hx t e

private theorem runs_one (s : ValidSentence5 h k) (n : Nat → Nat) :
    Runs [s] n ↔ s.Holds n := by simp [Runs]

private theorem runs_nil (n : Nat → Nat) :
    Runs ([] : List (ValidSentence5 h k)) n := fun _ h => by cases h

def orientPack (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2)
    (o : Orient) : List (ValidSentence5 h k) :=
  fullS g e o :: gather lines (fun a =>
    gather (tables bits 4) (fun m =>
      emptyS g e o a m :: gather (fins 4) (fun last => [forceS g M e o a m last])))

private theorem orientPack_ok (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (n : Nat → Nat) :
    Runs (orientPack g M e o) n ↔
      hasFourProp (Wfull (ceiling h k n e.val) (g.board n) o) ∧
      ∀ w : Window4, Candidates (ceiling h k n e.val) (g.board n) o w →
        (∃ i : Fin 4, (g.board n).ht (w.col i) ≤ w.row i) ∧
        ∀ last, ValidGravityLast (g.board n) w last →
          hasFourProp (forcedWhite (ceiling h k n e.val) (g.board n)
            (g.matching n M) o w last) := by
  have hcons_one (s : ValidSentence5 h k) :
      Runs [s] n ↔ s.Holds n := runs_one s n
  simp only [orientPack, runs_cons, runs_gather, fullS_ok,
    emptyS_ok, forceS_ok, runs_nil, and_true]
  constructor
  · rintro ⟨hf,rest⟩
    refine ⟨hf,?_⟩
    intro w hc
    obtain ⟨a,y,ew⟩ := covers_window w
    subst w
    let m : Mask := fun i =>
      decide ((g.board n).ht ((a.win y).col i) ≤ (a.win y).row i)
    have hm : MaskAt (g.board n) (a.win y) m := by
      intro i
      simp [m]
    obtain ⟨he,hw⟩ := rest a m
    obtain ⟨i,hi⟩ := he y ⟨hm,hc⟩
    exact ⟨⟨i,(hm i).mp hi⟩, fun last hl => hw last y ⟨⟨hm,hc⟩,hl⟩⟩
  · rintro ⟨hf,rest⟩
    refine ⟨hf,?_⟩
    intro a m
    constructor
    · rintro y ⟨hm,hc⟩
      obtain ⟨i,hi⟩ := (rest _ hc).1
      exact ⟨i,(hm i).mpr hi⟩
    · rintro last y ⟨⟨_,hc⟩,hl⟩
      exact (rest _ hc).2 last hl

def encoding (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2) :
    List (ValidSentence5 h k) := by
  classical
  exact gather (tables bits 6) fun o =>
    if ValidOrient g.base M o then orientPack g M e o else []

theorem pairleaf_encoding_iff (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (n : Nat → Nat) :
    PairLeafProp (ceiling h k n e.val) (g.board n) (g.matching n M) ↔
      Runs (encoding g M e) n := by
  classical
  rw [encoding, runs_gather]
  constructor
  · intro hp o
    by_cases ho : ValidOrient g.base M o
    · rw [ite_eq_left ho, orientPack_ok]
      exact hp.2.2 o ((orient_iff g n M o).mpr ho)
    · rw [ite_eq_right ho]
      intro s hs
      cases hs
  · intro hh
    refine ⟨?_,board_fits g n e.val,?_⟩
    · have he := g.even
      unfold ceiling
      omega
    · intro o ho
      have hb := (orient_iff g n M o).mp ho
      have hs := hh o
      rw [ite_eq_left hb, orientPack_ok] at hs
      exact hs

theorem pairleaf_encoding_board_iff (g : Frame h k) (n : Nat → Nat)
    (M : CrossPairing (g.board n)) (e : Fin 2) :
    PairLeafProp (ceiling h k n e.val) (g.board n) M ↔
      Runs (encoding g (g.pull n M) e) n := by
  simpa only [matching_pull] using pairleaf_encoding_iff g (g.pull n M) e n

/- Clip the same formula list on both sides, then lift through matchings. -/

def InPool (g : Frame h k) (pool : List (CrossPairing g.base))
    (n : Nat → Nat) (air : Nat) : Prop :=
  ∃ M ∈ pool, PairLeafProp (ceiling h k n air) (g.board n) (g.matching n M)

theorem fixed_transport (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2)
    (n m : Nat → Nat) (hs : ∀ s : ValidSentence5 h k, s.Holds n ↔ s.Holds m) :
    PairLeafProp (ceiling h k n e.val) (g.board n) (g.matching n M) ↔
    PairLeafProp (ceiling h k m e.val) (g.board m) (g.matching m M) := by
  rw [pairleaf_encoding_iff g M e n, pairleaf_encoding_iff g M e m]
  exact ⟨fun f s hm => (hs s).mp (f s hm), fun f s hm => (hs s).mpr (f s hm)⟩

theorem pool_half_iff (g : Frame h k) (pool : List (CrossPairing g.base))
    (n : Nat → Nat) (e : Fin 2) :
    InPool g pool n e.val ↔ InPool g pool (clipVec (h / 2 + 16) n) e.val := by
  apply exists_matching_clipping_iff
  intro M _
  apply fixed_transport
  intro s
  exact clipping_half_plus_16_iff n g.even s.phi s.psi s.noZ s.phiBound s.psiBound

theorem pool_full_iff (g : Frame h k) (pool : List (CrossPairing g.base))
    (n : Nat → Nat) (e : Fin 2) :
    InPool g pool n e.val ↔ InPool g pool (clipVec (h + 16) n) e.val := by
  apply exists_matching_clipping_iff
  intro M _
  apply fixed_transport
  intro s
  exact clipping_full_plus_16_iff n s.phi s.psi s.noZ s.phiBound s.psiBound

def legalMap (b : Board6) (p : Fin 6 → Fin 6) : Prop :=
  (∀ c, b.ht c % 2 = 1 → p (p c) = c) ∧
  (∀ c, b.ht c % 2 = 1 → p c ≠ c) ∧
  (∀ c, b.ht c % 2 = 1 → b.ht (p c) % 2 = 1)

def matchings (b : Board6) : List (CrossPairing b) := by
  classical
  exact (tables (fins 6) 6).xs.flatMap fun p =>
    if hp : legalMap b p then [⟨p,hp.1,hp.2.1,hp.2.2⟩] else []

theorem mem_matchings (M : CrossPairing b) : M ∈ matchings b := by
  classical
  rcases M with ⟨p,hi,hn,ho⟩
  have hp : legalMap b p := ⟨hi,hn,ho⟩
  unfold matchings
  apply List.mem_flatMap.mpr
  exact ⟨p,(tables (fins 6) 6).mem p,by simp [hp]⟩

def Possible (g : Frame h k) (n : Nat → Nat) (air : Nat) : Prop :=
  ∃ M : CrossPairing (g.board n), PairLeafProp (ceiling h k n air) (g.board n) M

theorem possible_pool (g : Frame h k) (n : Nat → Nat) (air : Nat) :
    Possible g n air ↔ InPool g (matchings g.base) n air := by
  constructor
  · rintro ⟨M,hp⟩
    exact ⟨g.pull n M,mem_matchings _,by simpa only [matching_pull] using hp⟩
  · rintro ⟨M,_,hp⟩
    exact ⟨g.matching n M,hp⟩

def pad (v : Fin k → Nat) (i : Nat) : Nat :=
  if hi : i < k then v ⟨i,hi⟩ else 0

def Box (g : Frame h k) (K : Nat) : Prop :=
  ∀ (v : Fin k → Fin (K + 1)) (e : Fin 2),
    Possible g (pad (fun i => (v i).val)) e.val

private theorem cone_of_clip (g : Frame h k) (K : Nat)
    (hc : ∀ (n : Nat → Nat) (e : Fin 2),
      InPool g (matchings g.base) n e.val ↔
      InPool g (matchings g.base) (clipVec K n) e.val)
    (box : Box g K) (v : Fin k → Nat) (air : Nat) :
    Possible g (pad v) air := by
  let w : Fin k → Fin (K + 1) := fun i =>
    ⟨min (v i) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hv : clipVec K (pad v) = pad (fun i => (w i).val) := by
    funext i
    by_cases hi : i < k <;> simp [clipVec, pad, hi, w]
  have seed (e : Fin 2) : Possible g (pad v) e.val := by
    apply (possible_pool g (pad v) e.val).mpr
    apply (hc (pad v) e).mpr
    rw [hv]
    exact (possible_pool g _ e.val).mp (box w e)
  cases air with
  | zero => exact seed 0
  | succ d =>
    obtain ⟨M,hM⟩ := seed 1
    refine ⟨M,?_⟩
    induction d with
    | zero => exact hM
    | succ d ih =>
      have step :
          ceiling h k (pad v) (d + 1 + 1) = ceiling h k (pad v) (d + 1) + 2 := by
        unfold ceiling
        omega
      rw [step]
      apply air_monotonicity (M := M) (H := ceiling h k (pad v) (d + 1)) _ ih
      intro c
      have hf := board_fits g (pad v) 0 c
      unfold ceiling at hf ⊢
      omega

theorem full_cone_pairleaf_soundness (g : Frame h k)
    (box : Box g (h / 2 + 16)) (v : Fin k → Nat) (air : Nat) :
    ∃ M : CrossPairing (seriesBoard g.base g.chain (pad v)),
      PairLeafProp (ceiling h k (pad v) air)
        (seriesBoard g.base g.chain (pad v)) M :=
  cone_of_clip g (h / 2 + 16) (pool_half_iff g (matchings g.base)) box v air

theorem full_cone_pairleaf_soundness_conservative (g : Frame h k)
    (box : Box g (h + 16)) (v : Fin k → Nat) (air : Nat) :
    Possible g (pad v) air :=
  cone_of_clip g (h + 16) (pool_full_iff g (matchings g.base)) box v air

end
end Encoding

export Encoding (seriesBoard pairleaf_encoding_iff full_cone_pairleaf_soundness
  full_cone_pairleaf_soundness_conservative)

end PairLeaf180

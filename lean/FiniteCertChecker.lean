import SpecSanity
import Lean.Elab.Print

/-!
# Finite six-column strategy certificates

Rows in a bit mask are numbered from zero. A set bit denotes Black. Physical
positions use one-based rows and `true` denotes White to move. A record describes
a Black turn. A reply contains the White column and the evidence for the
resulting Black turn. All coordinates in a certificate are zero-based.
-/

namespace PairLeaf180.AllEven

open SW

/-- Force a closed numeral once before passing it to several kernel computations. -/
def force {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] private theorem force_apply {α : Sort u} (n : Nat) (k : Nat → α) :
    force n k = k n := by cases n <;> rfl

inductive CTree (α : Type u) where
  | leaf
  | node (left : CTree α) (entry : α) (right : CTree α)

def treeAllOK (check : α → Bool) : CTree α → Bool
  | .leaf => true
  | .node l v r => check v && treeAllOK check l && treeAllOK check r

/-- Compare the entry to the desired key. A balanced tree takes logarithmically
many comparisons. Misordered entries can cause a miss, but never a false proof. -/
def treeLookup? (cmp : α → Ordering) : CTree α → Option α
  | .leaf => none
  | .node l v r =>
    match cmp v with
    | .lt => treeLookup? cmp r
    | .eq => some v
    | .gt => treeLookup? cmp l

theorem treeAllOK_node {check : α → Bool} {l r : CTree α} {v : α}
    (hv : check v = true) (hl : treeAllOK check l = true) (hr : treeAllOK check r = true) :
    treeAllOK check (.node l v r) = true := by simp [treeAllOK, hv, hl, hr]

theorem treeLookup?_checked {check : α → Bool} {cmp : α → Ordering} {t : CTree α} {v : α}
    (all : treeAllOK check t = true) (found : treeLookup? cmp t = some v) : check v = true := by
  induction t with
  | leaf => simp [treeLookup?] at found
  | node l a r il ir =>
    simp only [treeAllOK, Bool.and_eq_true] at all
    simp only [treeLookup?] at found
    split at found
    · exact ir all.2 found
    · cases found; exact all.1.1
    · exact il all.1.2 found

private def six (a b c d e f : α) (i : Col) : α :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private theorem six_cases (c : Col) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
  simp only [Fin.ext_iff]
  change c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 ∨ c.val = 5
  omega

private def forceSix {α : Sort u} (f : Col → Nat) (k : (Col → Nat) → α) : α :=
  force (f 0) fun a => force (f 1) fun b => force (f 2) fun c =>
  force (f 3) fun d => force (f 4) fun e => force (f 5) fun g => k (six a b c d e g)

@[simp] private theorem forceSix_eq {α : Sort u} (f : Col → Nat) (k : (Col → Nat) → α) :
    forceSix f k = k f := by
  simp only [forceSix, force_apply]
  apply congrArg k
  funext i
  rcases six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Six Black masks and six occupied heights, in the field order used by Stage 3. -/
@[ext] structure Pos6 where
  bm : Col → Nat
  ht : Col → Nat

def Pos6.ofFields (b0 b1 b2 b3 b4 b5 h0 h1 h2 h3 h4 h5 : Nat) : Pos6 :=
  ⟨six b0 b1 b2 b3 b4 b5, six h0 h1 h2 h3 h4 h5⟩

private def withState {α : Sort u} (p : Pos6) (k : Pos6 → α) : α :=
  forceSix p.bm fun bm => forceSix p.ht fun ht => k ⟨bm, ht⟩

@[simp] private theorem withState_eq {α : Sort u} (p : Pos6) (k : Pos6 → α) :
    withState p k = k p := by simp [withState]

def Pos6.WF (H : Nat) (p : Pos6) : Prop :=
  ∀ c, p.ht c ≤ H ∧ p.bm c < 2 ^ p.ht c

instance (H : Nat) (p : Pos6) : Decidable (p.WF H) := inferInstanceAs (Decidable (∀ _ : Col, _))

def Pos6.total (p : Pos6) : Nat := p.ht 0 + p.ht 1 + p.ht 2 + p.ht 3 + p.ht 4 + p.ht 5

def Pos6.push (p : Pos6) (c : Col) (white : Bool) : Pos6 where
  ht j := if j = c then p.ht j + 1 else p.ht j
  bm j := if j = c && !white then p.bm j ||| 2 ^ p.ht j else p.bm j

theorem total_push (p : Pos6) (c : Col) (x : Bool) : (p.push c x).total = p.total + 1 := by
  rcases six_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Pos6.total, Pos6.push] <;> omega

theorem total_le_capacity {H : Nat} {p : Pos6} (wf : p.WF H) : p.total ≤ 6 * H := by
  have := (wf 0).1; have := (wf 1).1; have := (wf 2).1
  have := (wf 3).1; have := (wf 4).1; have := (wf 5).1
  unfold Pos6.total
  omega

private theorem wf_push {H : Nat} {p : Pos6} (wf : p.WF H) {c : Col} (free : p.ht c < H)
    (x : Bool) : (p.push c x).WF H := by
  intro j
  by_cases eq : j = c
  · subst j
    have powlt : 2 ^ p.ht c < 2 ^ (p.ht c + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have lt := Nat.lt_trans (wf c).2 powlt
    cases x <;> simp [Pos6.push, Nat.succ_le_of_lt free, Nat.or_lt_two_pow lt powlt, lt]
  · simpa [Pos6.push, eq] using wf j

private theorem high_bit {n h r : Nat} (lt : n < 2 ^ h) (le : h ≤ r) : n.testBit r = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))

def Pos6.board (p : Pos6) : Board6 := ⟨p.ht, fun c y => (p.bm c).testBit y⟩

def pos6ToPos (H : Nat) (p : Pos6) : Pos := Complete.board6ToPos H p.board

private def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packBits f n ||| (if f n then 2 ^ n else 0)

private theorem packBits_at (f : Nat → Bool) (n y : Nat) :
    (packBits f n).testBit y = (decide (y < n) && f y) := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    by_cases e : y = n
    · subst y; cases h : f n <;> simp [packBits, h, ih]
    · have lt : y < n + 1 ↔ y < n := by omega
      cases h : f n <;> simp [packBits, h, ih, Ne.symm e, lt]

def posToPos6 (p : Pos) : Pos6 :=
  let b := Complete.posToBoard6 p
  ⟨fun c => packBits (b.stoneB c) (b.ht c), b.ht⟩

private theorem board_canonical {H : Nat} {p : Pos6} (wf : p.WF H) :
    Complete.CanonicalBoard p.board := fun c _ hy => high_bit (wf c).2 hy

theorem posToPos6_pos6ToPos {H : Nat} {p : Pos6} (wf : p.WF H) :
    posToPos6 (pos6ToPos H p) = p := by
  simp only [posToPos6, pos6ToPos, Complete.posToBoard6_board6ToPos _ _ (board_canonical wf)]
  refine Pos6.ext (funext fun c => Nat.eq_of_testBit_eq fun y => ?_) rfl
  rw [packBits_at]
  change (decide (y < p.ht c) && (p.bm c).testBit y) = _
  by_cases hy : y < p.ht c
  · simp [hy]
  · simp [hy, high_bit (wf c).2 (Nat.le_of_not_lt hy)]

theorem pos6ToPos_posToPos6 (p : Pos) (hs : ∀ c, Stack (p.col c)) :
    pos6ToPos p.h (posToPos6 p) = p := by
  have be : (posToPos6 p).board = Complete.posToBoard6 p := by
    apply congrArg (Board6.mk (Complete.posToBoard6 p).ht)
    funext c y
    change (packBits _ _).testBit y = _
    rw [packBits_at]
    change (decide (y < (Complete.posToBoard6 p).ht c) && (Complete.posToBoard6 p).stoneB c y) =
      (Complete.posToBoard6 p).stoneB c y
    by_cases hy : y < (Complete.posToBoard6 p).ht c
    · simp only [decide_eq_true hy, Bool.true_and]
    · simp only [decide_eq_false hy, Bool.false_and, Complete.posToBoard6_canonical p hs c y (Nat.le_of_not_lt hy)]
  unfold pos6ToPos
  rw [be, Complete.board6ToPos_posToBoard6 p hs]

private theorem free_iff (H : Nat) (p : Pos6) (c : Col) :
    Free (pos6ToPos H p) c ↔ p.ht c < H := Iff.rfl

theorem pos6ToPos_push {H : Nat} {p : Pos6} (wf : p.WF H) (c : Col) (x : Bool) :
    pos6ToPos H (p.push c x) = play (pos6ToPos H p) c x := by
  refine Pos.ext rfl (funext fun j => ?_)
  by_cases eq : j = c
  · subst j
    simp only [play, ite_true]
    refine Axis.ext (by change (p.push c x).ht c + 1 = p.ht c + 1 + 1; simp [Pos6.push]) (funext fun y => ?_)
    cases y with
    | zero => rfl
    | succ y =>
      change (if y < (p.push c x).ht c then Cell.stone (!((p.push c x).bm c).testBit y) else .air) =
        (if y + 1 = p.ht c + 1 then .stone x else
         if y < p.ht c then .stone (!(p.bm c).testBit y) else .air)
      by_cases hy : y = p.ht c
      · subst y
        cases x <;> simp [Pos6.push, high_bit (wf c).2]
      · have lt : y < p.ht c + 1 ↔ y < p.ht c := by omega
        cases x <;> simp [Pos6.push, hy, Ne.symm hy, lt]
  · simp only [play, ite_eq_right eq]
    refine Axis.ext (by change (p.push c x).ht j + 1 = _; simp [Pos6.push, eq]; rfl) ?_
    funext y
    cases y with
    | zero => rfl
    | succ y =>
      change (if y < (p.push c x).ht j then Cell.stone (!((p.push c x).bm j).testBit y) else .air) =
        (if y < p.ht j then .stone (!(p.bm j).testBit y) else .air)
      simp [Pos6.push, eq]

/-- Four masks are shifted to a common base row before intersection. -/
private def lineBits (m : Col → Nat) (a : Encoding.Line) : Nat :=
  let v (i : Fin 4) := m (a.col i) >>> a.dy i
  v 0 &&& v 1 &&& v 2 &&& v 3

def maskFour (m : Col → Nat) : Bool :=
  forceSix m fun bits => Encoding.lines.xs.any fun a => lineBits bits a != 0

private theorem bits_nonempty (n : Nat) : n ≠ 0 ↔ ∃ y, n.testBit y = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : n.testBit i <;> simp_all
  · rintro ⟨y, h⟩ rfl
    simp at h

private theorem maskFour_iff (m : Col → Nat) :
    maskFour m = true ↔ hasFourProp (fun c y => (m c).testBit y = true) := by
  simp only [maskFour, forceSix_eq, List.any_eq_true, bne_iff_ne, Encoding.four_iff, Encoding.FourAt]
  constructor
  · rintro ⟨a, _, ne⟩
    obtain ⟨y, bit⟩ := (bits_nonempty _).mp ne
    simp only [lineBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_comm _ y] at bit
    refine ⟨y, a, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨bit.1.1.1, bit.1.1.2, bit.1.2, bit.2⟩
  · rintro ⟨y, a, h⟩
    refine ⟨a, Encoding.lines.mem a, (bits_nonempty _).mpr ⟨y, ?_⟩⟩
    simp only [lineBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_comm _ y]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

def Pos6.mask (p : Pos6) (white : Bool) (c : Col) : Nat :=
  if white then (2 ^ p.ht c - 1) ^^^ p.bm c else p.bm c

private abbrev Stone (p : Pos6) (x : Bool) (c : Col) (y : Nat) :=
  y < p.ht c ∧ (p.bm c).testBit y = !x

private theorem mask_stone {H : Nat} {p : Pos6} (wf : p.WF H) (x : Bool) (c : Col) (y : Nat) :
    (p.mask x c).testBit y = true ↔ Stone p x c y := by
  by_cases hy : y < p.ht c
  · cases x <;> simp [Pos6.mask, Stone, hy, Nat.testBit_two_pow_sub_one]
  · have bit := high_bit (wf c).2 (Nat.le_of_not_lt hy)
    cases x <;> simp [Pos6.mask, Stone, hy, bit, Nat.testBit_two_pow_sub_one]

def four6 (p : Pos6) (x : Bool) : Bool := maskFour (p.mask x)

private theorem four6_stones {H : Nat} {p : Pos6} (wf : p.WF H) (x : Bool) :
    four6 p x = true ↔ hasFourProp (Stone p x) := by
  rw [four6, maskFour_iff]
  exact ⟨hasFour_mono fun c y => (mask_stone wf x c y).mp,
    hasFour_mono fun c y => (mask_stone wf x c y).mpr⟩

theorem four6_iff {H : Nat} {p : Pos6} (wf : p.WF H) (x : Bool) :
    four6 p x = true ↔ Four (pos6ToPos H p) x := by
  have br := Complete.board6_pos_bridge (pos6ToPos H p)
    (fun c => ⟨Complete.board6ToPos_stacks _ _ c, by change p.ht c + 1 - 1 ≤ H; simpa using (wf c).1⟩)
  simp only [pos6ToPos, Complete.posToBoard6_board6ToPos _ _ (board_canonical wf)] at br
  rw [four6_stones wf]
  cases x
  · exact br.2.symm
  · exact br.1.symm

def Live6 (H : Nat) (p : Pos6) : Prop :=
  four6 p false = false ∧ four6 p true = false ∧ ∃ c, p.ht c < H

instance (H : Nat) (p : Pos6) : Decidable (Live6 H p) := inferInstanceAs (Decidable (_ ∧ _ ∧ ∃ _ : Col, _))

private theorem live_physical {H : Nat} {p : Pos6} (wf : p.WF H) (h : Live6 H p) :
    Live (pos6ToPos H p) := by
  obtain ⟨b, w, c, f⟩ := h
  exact ⟨fun h => Bool.noConfusion (b.symm.trans ((four6_iff wf false).mpr h)),
    fun h => Bool.noConfusion (w.symm.trans ((four6_iff wf true).mpr h)), c, (free_iff _ _ _).mpr f⟩

/-- Compact-board game semantics, with an explicit turn as in the physical game. -/
inductive WWin6 (H : Nat) : Bool → Pos6 → Prop where
  | terminal {p t} (wf : p.WF H) (w : four6 p true = true) (b : four6 p false = false) : WWin6 H t p
  | black {p} (wf : p.WF H) (live : Live6 H p)
      (all : ∀ c, p.ht c < H → WWin6 H true (p.push c false)) : WWin6 H false p
  | white {p} (wf : p.WF H) (live : Live6 H p) (c : Col) (free : p.ht c < H)
      (next : WWin6 H false (p.push c true)) : WWin6 H true p

theorem wwin6_implies_sw_wwin {H : Nat} {p : Pos6} {turn : Bool} (win : WWin6 H turn p) :
    WWin turn (pos6ToPos H p) := by
  induction win with
  | terminal wf w b =>
    exact .terminal ((four6_iff wf true).mp w) fun h =>
      Bool.noConfusion (b.symm.trans ((four6_iff wf false).mpr h))
  | black wf live _ ih =>
    exact .black (live_physical wf live) fun c f =>
      pos6ToPos_push wf c false ▸ ih c ((free_iff _ _ _).mp f)
  | white wf live c f _ ih =>
    exact .white (live_physical wf live) c ((free_iff _ _ _).mpr f) (pos6ToPos_push wf c true ▸ ih)

/-! ## Immediate wins and mate in one reply -/

def winAfterReply (p : Pos6) : Bool := four6 p true && !four6 p false

private theorem winAfterReply_sound {H : Nat} {p : Pos6} (wf : p.WF H) {t : Bool}
    (h : winAfterReply p = true) : WWin6 H t p := by
  simp only [winAfterReply, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact .terminal wf h.1 h.2

def mate1OK6 (H : Nat) (p : Pos6) : Bool :=
  decide (p.WF H ∧ Live6 H p ∧ ∀ c, p.ht c < H →
    let q := p.push c false
    Live6 H q ∧ ∃ w, q.ht w < H ∧ winAfterReply (q.push w true) = true)

theorem mate1OK6_sound {H : Nat} {p : Pos6} (h : mate1OK6 H p = true) : WWin6 H false p := by
  obtain ⟨wf, live, all⟩ := of_decide_eq_true h
  refine .black wf live fun c hc => ?_
  obtain ⟨l, w, hw, won⟩ := all c hc
  have wf₁ := wf_push wf hc false
  exact .white wf₁ l w hw (winAfterReply_sound (wf_push wf₁ hw true) won)

/-! ## Virtual-ceiling claim-even (ZCE)

Before the target column reaches its virtual ceiling, White replies in Black's
column. Every possible Black stone is in the completed Black mask. Once the
target fills, its top White stone and the original White stones contain a four.
This tests vertical lines together with horizontal and diagonal lines.
-/

private def limit (H : Nat) (star : Col) (hv : Nat) (c : Col) : Nat :=
  if c = star then hv + 2 else H

private def fillBit (p : Pos6) (c : Col) (y : Nat) : Bool :=
  if y < p.ht c then (p.bm c).testBit y else (y - p.ht c) % 2 == 0

private def targetMask (p : Pos6) (star : Col) (hv : Nat) (c : Col) : Nat :=
  p.mask true c ||| (if c = star then 2 ^ (hv + 1) else 0)

/-- `hv` is the zero-based landing row of the last Black move in the target column. -/
def zceAt6 (H : Nat) (p : Pos6) (star : Col) (hv : Nat) : Bool :=
  let cap := limit H star hv
  decide (hv + 1 < H ∧ p.ht star ≤ hv ∧
    ∀ c, p.ht c ≤ cap c ∧ (cap c - p.ht c) % 2 = 0) &&
    maskFour (targetMask p star hv) &&
    !maskFour (fun c => packBits (fillBit p c) (cap c))

def zceOK6 (H : Nat) (p : Pos6) : Bool :=
  decide (p.WF H ∧ ∃ c : Col, ∃ hv : Fin H, zceAt6 H p c hv = true)

private structure FillPrefix (root : Pos6) (cap : Col → Nat) (q : Pos6) : Prop where
  lower : ∀ c, root.ht c ≤ q.ht c
  upper : ∀ c, q.ht c ≤ cap c
  bits : ∀ c y, y < q.ht c → (q.bm c).testBit y = fillBit root c y

private theorem push_bit {H : Nat} {q : Pos6} (wf : q.WF H) (c j : Col) (x : Bool) (y : Nat) :
    ((q.push c x).bm j).testBit y =
      if j = c ∧ y = q.ht c then !x else (q.bm j).testBit y := by
  by_cases col : j = c
  · subst j
    by_cases row : y = q.ht c
    · subst y; cases x <;> simp [Pos6.push, high_bit (wf c).2]
    · cases x <;> simp [Pos6.push, row, Ne.symm row]
  · simp [Pos6.push, col]

private theorem FillPrefix.push {H : Nat} {p q : Pos6} {cap : Col → Nat} {c : Col} {x : Bool}
    (pf : FillPrefix p cap q) (wf : q.WF H) (room : q.ht c < cap c)
    (color : fillBit p c (q.ht c) = !x) : FillPrefix p cap (q.push c x) := by
  constructor
  · intro j
    have := pf.lower j
    simp only [Pos6.push]; split <;> omega
  · intro j
    by_cases e : j = c
    · subst j; simpa [Pos6.push] using Nat.succ_le_of_lt room
    · simpa [Pos6.push, e] using pf.upper j
  · intro j y hy
    rw [push_bit wf]
    split
    · obtain ⟨rfl, rfl⟩ := ‹j = c ∧ y = q.ht c›
      exact color.symm
    · apply pf.bits
      simp only [Pos6.push] at hy
      split at hy <;> simp_all <;> omega

private theorem FillPrefix.safe {H : Nat} {p q : Pos6} {cap : Col → Nat}
    (pf : FillPrefix p cap q) (wf : q.WF H)
    (safe : maskFour (fun c => packBits (fillBit p c) (cap c)) = false) :
    four6 q false = false := by
  apply Bool.eq_false_iff.mpr
  intro win
  apply Bool.noConfusion (safe.symm.trans ((maskFour_iff _).mpr
    (hasFour_mono (W1 := Stone q false) ?_ ((four6_stones wf false).mp win))))
  rintro c y ⟨hy, bit⟩
  rw [packBits_at, ← pf.bits c y hy]
  simp [Nat.lt_of_lt_of_le hy (pf.upper c), bit]

private theorem FillPrefix.target {H hv : Nat} {p q : Pos6} {star : Col}
    (pf : FillPrefix p (limit H star hv) q) (wf : p.WF H) (wfq : q.WF H)
    (base : p.ht star ≤ hv) (even : (hv + 2 - p.ht star) % 2 = 0)
    (target : maskFour (targetMask p star hv) = true) (full : q.ht star = hv + 2) :
    four6 q true = true := by
  apply (four6_stones wfq true).mpr
  apply hasFour_mono _ ((maskFour_iff _).mp target)
  intro c y bit
  simp only [targetMask, Nat.testBit_or, Bool.or_eq_true] at bit
  rcases bit with old | top
  · obtain ⟨hy, old⟩ := (mask_stone wf true c y).mp old
    have lt := Nat.lt_of_lt_of_le hy (pf.lower c)
    exact ⟨lt, by rw [pf.bits c y lt]; simpa [fillBit, hy] using old⟩
  · split at top
    · subst c
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at top
      subst y
      have lt : hv + 1 < q.ht star := by omega
      refine ⟨lt, ?_⟩
      rw [pf.bits star _ lt]
      simp [fillBit, show ¬hv + 1 < p.ht star by omega, show (hv + 1 - p.ht star) % 2 ≠ 0 by omega]
    · simp at top

theorem zceAt6_sound {H hv : Nat} {p : Pos6} {star : Col} (wf : p.WF H)
    (h : zceAt6 H p star hv = true) : WWin6 H false p := by
  simp only [zceAt6, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨ceiling, base, caps⟩, target⟩, safe⟩ := h
  let cap := limit H star hv
  have capH (c : Col) : cap c ≤ H := by unfold cap limit; split <;> omega
  have go (n : Nat) (q : Pos6) (rem : 6 * H - q.total = n) (wq : q.WF H)
      (pf : FillPrefix p cap q) (pairs : ∀ c, (q.ht c - p.ht c) % 2 = 0) : WWin6 H false q := by
    induction n using Nat.strongRecOn generalizing q with
    | ind n ih =>
      have black := pf.safe wq safe
      by_cases white : four6 q true = true
      · exact .terminal wq white black
      have openStar : q.ht star < cap star := by
        have up := pf.upper star
        apply Nat.lt_of_le_of_ne up
        intro full
        apply white
        exact pf.target wf wq base (by simpa [limit] using (caps star).2) target (by simpa [cap, limit] using full)
      refine .black wq ⟨black, Bool.eq_false_iff.mpr white, star, Nat.lt_of_lt_of_le openStar (capH _)⟩ ?_
      intro c hc
      have room : q.ht c < cap c := by
        by_cases eq : c = star
        · simpa only [eq] using openStar
        · simpa [cap, limit, eq] using hc
      have lo := pf.lower c
      have par := pairs c
      have even : (cap c - p.ht c) % 2 = 0 := (caps c).2
      have two : q.ht c + 1 < cap c := by omega
      let q₁ := q.push c false
      have ht₁ : q₁.ht c = q.ht c + 1 := by simp [q₁, Pos6.push]
      have w₁ := wf_push wq hc false
      have pf₁ : FillPrefix p cap q₁ := pf.push wq room (by simp [fillBit, Nat.not_lt.mpr lo, par])
      have b₁ := pf₁.safe w₁ safe
      have room₁ : q₁.ht c < cap c := ht₁ ▸ two
      have free₁ := Nat.lt_of_lt_of_le room₁ (capH c)
      by_cases win₁ : four6 q₁ true = true
      · exact .terminal w₁ win₁ b₁
      refine .white w₁ ⟨b₁, Bool.eq_false_iff.mpr win₁, c, free₁⟩ c free₁ ?_
      let q₂ := q₁.push c true
      have w₂ : q₂.WF H := wf_push w₁ free₁ true
      have pf₂ : FillPrefix p cap q₂ := pf₁.push w₁ room₁ (by
        simp [fillBit, ht₁, show ¬q.ht c + 1 < p.ht c by omega, show (q.ht c + 1 - p.ht c) % 2 ≠ 0 by omega])
      have add : q₂.total = q.total + 2 := by simp [q₂, q₁, total_push]
      have bound := total_le_capacity w₂
      apply ih (6 * H - q₂.total) (by omega) q₂ rfl w₂ pf₂
      intro j
      by_cases e : j = c
      · subst j
        simp only [q₂, q₁, Pos6.push, ite_true]
        omega
      · simpa [q₂, q₁, Pos6.push, e] using pairs j
  exact go _ p rfl wf ⟨fun _ => Nat.le_refl _, fun c => (caps c).1,
    fun c y hy => by simp [fillBit, hy]⟩ (fun _ => by simp)

theorem zceOK6_sound {H : Nat} {p : Pos6} (h : zceOK6 H p = true) : WWin6 H false p := by
  obtain ⟨wf, _, _, hz⟩ := of_decide_eq_true h
  exact zceAt6_sound wf hz

/-! ## An explicit PairLeaf matching

All four directions are enumerated by the existing line cover. The universal
window test includes base row `H`: even a cross cell at the height of its
column is covered by this bound. Winning witnesses range over physical rows.
-/

private instance (b : Board6) (m : Col → Col) : Decidable (Encoding.legalMap b m) := by
  unfold Encoding.legalMap; infer_instance

private instance (b : Board6) (m : CrossPairing b) (o : Col → Bool) :
    Decidable (ValidOrient b m o) := by unfold ValidOrient; infer_instance

private instance (H : Nat) (b : Board6) (o : Col → Bool) (c : Col) (y : Nat) :
    Decidable (Wfull H b o c y) := by
  unfold Wfull isWhiteStone isUpperVert isCrossCell; infer_instance

private instance (H : Nat) (b : Board6) (o : Col → Bool) (c : Col) (y : Nat) :
    Decidable (candB H b o c y) := by
  unfold candB isBlackStone isLowerVert isCrossCell; infer_instance

private instance (b : Board6) (w : Window4) (i : Fin 4) : Decidable (ValidGravityLast b w i) := by
  unfold ValidGravityLast; infer_instance

private instance (H : Nat) (b : Board6) (m : CrossPairing b) (o : Col → Bool)
    (w : Window4) (i : Fin 4) (c : Col) (y : Nat) : Decidable (forcedWhite H b m o w i c y) := by
  unfold forcedWhite isWhiteStone isUpperVert isCrossCell; infer_instance

private def fourBelow (H : Nat) (P : Col → Nat → Prop) [∀ c y, Decidable (P c y)] : Bool :=
  Encoding.lines.xs.any fun a => decide (∃ y : Fin H, ∀ i, P (a.col i) (y.val + a.dy i))

private theorem fourBelow_sound {H : Nat} {P : Col → Nat → Prop} [∀ c y, Decidable (P c y)]
    (h : fourBelow H P = true) : hasFourProp P := by
  simp only [fourBelow, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, _, y, cells⟩ := h
  exact (Encoding.four_iff _).mpr ⟨y, a, cells⟩

private def pairWindowOK (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool)
    (w : Window4) : Bool :=
  decide ((∀ i, candB H b o (w.col i) (w.row i)) →
    (∃ i, b.ht (w.col i) ≤ w.row i) ∧
    ∀ last, ValidGravityLast b w last → fourBelow H (forcedWhite H b M o w last) = true)

private def pairOrientOK (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) : Bool :=
  if ValidOrient b M o then
    fourBelow H (Wfull H b o) && Encoding.lines.xs.all fun a =>
      decide (∀ r : Fin (H + 1), pairWindowOK H b M o (a.win r) = true)
  else true

private def oddOrient (b : Board6) (o : Col → Bool) (c : Col) : Bool :=
  if b.ht c % 2 = 1 then o c else false

private theorem oddOrient_cells (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) :
    Wfull H b (oddOrient b o) = Wfull H b o ∧ candB H b (oddOrient b o) = candB H b o ∧
    ∀ w i, forcedWhite H b M (oddOrient b o) w i = forcedWhite H b M o w i := by
  refine ⟨?_, ?_, fun w i => ?_⟩ <;> funext c y <;> by_cases h : b.ht c % 2 = 1
  all_goals simp_all only [Wfull, candB, forcedWhite, isCrossCell, oddOrient, ite_true, ite_false,
    false_and, true_and, or_false]

def pairLeafOK6 (H : Nat) (p : Pos6) (m : Col → Col) : Bool :=
  decide (H % 2 = 0 ∧ p.WF H ∧ Live6 H p) &&
    if legal : Encoding.legalMap p.board m then
      let M : CrossPairing p.board := ⟨m, legal.1, legal.2.1, legal.2.2⟩
      (Encoding.tables Encoding.bits 6).xs.all fun o =>
        if ∀ c, p.ht c % 2 ≠ 1 → o c = false then pairOrientOK H p.board M o else true
    else false

theorem pairLeafOK6_sound {H : Nat} {p : Pos6} {m : Col → Col}
    (h : pairLeafOK6 H p m = true) : WWin false (pos6ToPos H p) := by
  simp only [pairLeafOK6, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨even, wf, live⟩, check⟩ := h
  split at check
  next legal =>
    let M : CrossPairing p.board := ⟨m, legal.1, legal.2.1, legal.2.2⟩
    apply Complete.pairleaf_implies_wwin (live_physical wf live) even (Complete.board6ToPos_stacks _ _)
    have roundtrip := Complete.posToBoard6_board6ToPos H p.board (board_canonical wf)
    apply (congrArg (fun b => ∃ m : CrossPairing b, PairLeafProp H b m) roundtrip).mpr
    refine ⟨M, even, fun c => (wf c).1, ?_⟩
    intro o valid
    let o' := oddOrient p.board o
    have norm : ∀ c, p.ht c % 2 ≠ 1 → o' c = false := fun c h =>
      ite_eq_right (show p.board.ht c % 2 ≠ 1 from h)
    have valid' : ValidOrient p.board M o' := by
      intro c hc
      simpa only [o', oddOrient, ite_eq_left hc, ite_eq_left (M.partner_odd c hc)] using valid c hc
    have ok : pairOrientOK H p.board M o' = true := by
      simpa only [ite_eq_left norm] using List.all_eq_true.mp check o' ((Encoding.tables Encoding.bits 6).mem o')
    simp only [pairOrientOK, ite_eq_left valid', Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨we, be, fe⟩ := oddOrient_cells H p.board M o
    refine ⟨we ▸ fourBelow_sound ok.1, ?_⟩
    intro w cand
    obtain ⟨a, r, rfl⟩ := Encoding.covers_window w
    have cell := cand 0
    have bound : r ≤ H := by
      have cap : p.board.ht (a.col 0) ≤ H := (wf _).1
      simp only [Encoding.win_col, Encoding.win_row, candB, isBlackStone, isLowerVert, isCrossCell] at cell
      rcases cell with ⟨lt, _⟩ | ⟨_, lt, _⟩ | ⟨⟨_, eq⟩, _⟩ <;> omega
    have window := ok.2 a (Encoding.lines.mem a) ⟨r, by omega⟩
    obtain ⟨gap, last⟩ := (of_decide_eq_true (show pairWindowOK H p.board M o' (a.win r) = true from window))
      (fun i => be.symm ▸ cand i)
    exact ⟨gap, fun i gravity => fe _ i ▸ fourBelow_sound (last i gravity)⟩
  next => contradiction

/-! ## Checked DAG edges -/

def Pos6.mirror (p : Pos6) : Pos6 :=
  ⟨fun c => p.bm (Complete.mirrorCol c), fun c => p.ht (Complete.mirrorCol c)⟩

private def oriented (p : Pos6) (reflected : Bool) : Pos6 := if reflected then p.mirror else p

private theorem oriented_total (p : Pos6) (f : Bool) : (oriented p f).total = p.total := by
  cases f
  · rfl
  · change p.ht 5 + p.ht 4 + p.ht 3 + p.ht 2 + p.ht 1 + p.ht 0 = _
    unfold Pos6.total
    omega

private theorem oriented_win {H : Nat} {p : Pos6} (f : Bool)
    (h : WWin false (pos6ToPos H (oriented p f))) : WWin false (pos6ToPos H p) := by
  cases f
  · exact h
  · exact (Complete.mirror_wwin false (pos6ToPos H p)).mp h

private def sameState (a b : Pos6) : Bool :=
  decide (∀ c, a.bm c = b.bm c ∧ a.ht c = b.ht c)

private theorem sameState_eq {a b : Pos6} (h : sameState a b = true) : a = b :=
  let all := of_decide_eq_true h
  Pos6.ext (funext fun c => (all c).1) (funext fun c => (all c).2)

/-- Most significant digit first: six Black masks, followed by six occupied heights. -/
def packState (maskBase heightBase : Nat) (p : Pos6) : Nat :=
  let b := ((((p.bm 0 * maskBase + p.bm 1) * maskBase + p.bm 2) * maskBase + p.bm 3) *
    maskBase + p.bm 4) * maskBase + p.bm 5
  (((((b * heightBase + p.ht 0) * heightBase + p.ht 1) * heightBase + p.ht 2) *
    heightBase + p.ht 3) * heightBase + p.ht 4) * heightBase + p.ht 5

private def withDigit {α : Sort u} (base n : Nat) (k : Nat → Nat → α) : α :=
  force (n / base) fun q => force (n % base) fun digit => k q digit

def unpackState (maskBase heightBase key : Nat) : Pos6 :=
  withDigit heightBase key fun k h5 => withDigit heightBase k fun k h4 =>
  withDigit heightBase k fun k h3 => withDigit heightBase k fun k h2 =>
  withDigit heightBase k fun k h1 => withDigit heightBase k fun k h0 =>
  withDigit maskBase k fun k b5 => withDigit maskBase k fun k b4 =>
  withDigit maskBase k fun k b3 => withDigit maskBase k fun k b2 =>
  withDigit maskBase k fun b0 b1 => Pos6.ofFields b0 b1 b2 b3 b4 b5 h0 h1 h2 h3 h4 h5

private theorem packState_roundtrip {mb hb : Nat} {p : Pos6} (hm : 0 < mb) (hh : 0 < hb)
    (bm : ∀ c, p.bm c < mb) (ht : ∀ c, p.ht c < hb) : unpackState mb hb (packState mb hb p) = p := by
  have div (n r d : Nat) (pos : 0 < r) (lt : d < r) : (n * r + d) / r = n := by
    rw [Nat.mul_comm n r, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
  have mod (n r d : Nat) (lt : d < r) : (n * r + d) % r = d := by
    rw [Nat.mul_comm n r, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  simp only [unpackState, packState, withDigit, force_apply,
    mod _ _ _ (ht _), div _ _ _ hh (ht _), mod _ _ _ (bm _), div _ _ _ hm (bm _)]
  apply Pos6.ext <;> funext c <;> rcases six_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem unpackState16_pack {H : Nat} {p : Pos6} (small : H ≤ 16) (wf : p.WF H) :
    unpackState 65537 17 (packState 65537 17 p) = p := by
  apply packState_roundtrip (by decide) (by decide)
  · intro c
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (wf c).1 small)
    exact Nat.lt_trans (Nat.lt_of_lt_of_le (wf c).2 le) (by decide)
  · intro c; have := (wf c).1; omega

inductive ReplyEnd where
  | winAfterReply
  | mate1
  | zce
  | zceAt (star : Col) (hv : Nat)
  | pairLeaf (M : Col → Col)
  | child (idx : Nat) (reflected : Bool := false)
  /-- Untagged Stage 3 words infer the continuation from the resulting state. -/
  | stage3

structure Reply where
  white : Col
  finish : ReplyEnd

structure CertNode where
  idx : Nat
  state : Pos6
  replyPerCol : Col → Option Reply

/-- A shard tree can hold explicit nodes or packed numerals. Lookup always
checks the full decoded destination against the board after the two plies. -/
structure FiniteDAG (α : Type u) where
  tree : CTree α
  compareEntry : Nat → α → Ordering
  decode : α → CertNode

def explicitDAG (t : CTree CertNode) : FiniteDAG CertNode :=
  ⟨t, fun k n => compare n.idx k, id⟩

def childOK (d : FiniteDAG α) (p : Pos6) (idx : Nat) (reflected : Bool := false) : Bool :=
  match treeLookup? (d.compareEntry idx) d.tree with
  | none => false
  | some entry => sameState (d.decode entry).state (oriented p reflected)

private theorem child_found {d : FiniteDAG α} {p : Pos6} {idx : Nat} {f : Bool}
    (h : childOK d p idx f = true) :
    ∃ a, treeLookup? (d.compareEntry idx) d.tree = some a ∧ (d.decode a).state = oriented p f := by
  unfold childOK at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, sameState_eq h⟩

def finishOK (H : Nat) (d : FiniteDAG α) (p : Pos6) : ReplyEnd → Bool
  | .winAfterReply => winAfterReply p
  | .mate1 => mate1OK6 H p
  | .zce => zceOK6 H p
  | .zceAt star hv => zceAt6 H p star hv
  | .pairLeaf m => pairLeafOK6 H p m
  | .child idx f => childOK d p idx f
  | .stage3 => winAfterReply p || childOK d p (packState 513 11 p) ||
      childOK d p (packState 513 11 p.mirror) true || zceOK6 H p || mate1OK6 H p

private theorem finish_sound {H : Nat} {d : FiniteDAG α} {p : Pos6} (wf : p.WF H)
    (next : ∀ idx f, childOK d p idx f = true → WWin false (pos6ToPos H p))
    (tag : ReplyEnd) (h : finishOK H d p tag = true) : WWin false (pos6ToPos H p) := by
  cases tag with
  | winAfterReply => exact wwin6_implies_sw_wwin (winAfterReply_sound wf h)
  | mate1 => exact wwin6_implies_sw_wwin (mate1OK6_sound h)
  | zce => exact wwin6_implies_sw_wwin (zceOK6_sound h)
  | zceAt _ _ => exact wwin6_implies_sw_wwin (zceAt6_sound wf h)
  | pairLeaf _ => exact pairLeafOK6_sound h
  | child idx f => exact next idx f h
  | stage3 =>
    simp only [finishOK, Bool.or_eq_true] at h
    rcases h with (((win | child) | mirror) | zce) | mate
    · exact wwin6_implies_sw_wwin (winAfterReply_sound wf win)
    · exact next _ _ child
    · exact next _ _ mirror
    · exact wwin6_implies_sw_wwin (zceOK6_sound zce)
    · exact wwin6_implies_sw_wwin (mate1OK6_sound mate)

def edgeOK (H : Nat) (d : FiniteDAG α) (p : Pos6) (c : Col) (reply : Option Reply) : Bool :=
  if p.ht c < H then
    match reply with
    | none => false
    | some r =>
      withState (p.push c false) fun mid =>
        decide (Live6 H mid ∧ mid.ht r.white < H) &&
          withState (mid.push r.white true) fun q => finishOK H d q r.finish
  else true

def nodeOK (H : Nat) (d : FiniteDAG α) (a : α) : Bool :=
  let n := d.decode a
  withState n.state fun p =>
    decide (p.WF H ∧ p.total % 2 = 0 ∧ Live6 H p) &&
      decide (∀ c, edgeOK H d p c (n.replyPerCol c) = true)

/-- Numeric IDs may be in any order. Every legal reply consumes two cells. -/
theorem reply_progress {H : Nat} {p : Pos6} {c w : Col} (wf : p.WF H)
    (black : p.ht c < H) (white : (p.push c false).ht w < H) :
    let q := (p.push c false).push w true
    q.total = p.total + 2 ∧ 6 * H - q.total < 6 * H - p.total := by
  have bound := total_le_capacity (wf_push (wf_push wf black false) white true)
  dsimp only
  simp only [total_push] at bound ⊢
  exact ⟨trivial, by omega⟩

theorem finiteDAG_sound {H : Nat} {d : FiniteDAG α} {root : Pos6} {idx : Nat} {f : Bool}
    (all : treeAllOK (nodeOK H d) d.tree = true) (found : childOK d root idx f = true) :
    WWin false (pos6ToPos H root) := by
  have go (n : Nat) (a : α) (size : 6 * H - (d.decode a).state.total = n)
      (ok : nodeOK H d a = true) : WWin false (pos6ToPos H (d.decode a).state) := by
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      simp only [nodeOK, withState_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨wf, _, live⟩, edges⟩ := ok
      apply WWin.black (live_physical wf live)
      intro c hc
      have fc : (d.decode a).state.ht c < H := (free_iff _ _ _).mp hc
      have edge := edges c
      simp only [edgeOK, ite_eq_left fc] at edge
      cases reply : (d.decode a).replyPerCol c with
      | none => simp [reply] at edge
      | some r =>
        simp only [reply, withState_eq, Bool.and_eq_true, decide_eq_true_eq] at edge
        obtain ⟨⟨midLive, free⟩, finish⟩ := edge
        have wf₁ := wf_push wf fc false
        have wf₂ := wf_push wf₁ free true
        rw [← pos6ToPos_push wf]
        apply WWin.white (live_physical wf₁ midLive) r.white ((free_iff _ _ _).mpr free)
        rw [← pos6ToPos_push wf₁]
        apply finish_sound wf₂ _ r.finish finish
        intro idx refl child
        obtain ⟨b, lookup, eq⟩ := child_found child
        have smaller := (reply_progress wf fc free).2
        have rank : 6 * H - (d.decode b).state.total < n := by
          rw [eq, oriented_total, ← size]
          exact smaller
        have win := ih _ rank b rfl (treeLookup?_checked all lookup)
        rw [eq] at win
        exact oriented_win refl win
  obtain ⟨a, lookup, eq⟩ := child_found found
  have win := go _ a rfl (treeLookup?_checked all lookup)
  rw [eq] at win
  exact oriented_win f win

/-- Public checker for even heights through 16. The caller supplies the physical
root independently of the index, so a valid proof for another root is rejected. -/
def finiteCertOK (H : Nat) (d : FiniteDAG α) (root : Pos6) (idx : Nat) (reflected : Bool := false) : Bool :=
  decide (H % 2 = 0 ∧ H ≤ 16) && childOK d root idx reflected && treeAllOK (nodeOK H d) d.tree

theorem finiteCert_sound {H : Nat} {d : FiniteDAG α} {p : Pos6} {idx : Nat} {f : Bool}
    (h : finiteCertOK H d p idx f = true) : WWin false (pos6ToPos H p) := by
  simp only [finiteCertOK, Bool.and_eq_true] at h
  exact finiteDAG_sound h.2 h.1.2

theorem finiteCert_pos_sound {p : Pos} {d : FiniteDAG α} {idx : Nat} {f : Bool}
    (stacks : ∀ c, Stack (p.col c)) (ok : finiteCertOK p.h d (posToPos6 p) idx f = true) :
    WWin false p :=
  pos6ToPos_posToPos6 p stacks ▸ finiteCert_sound ok

/-! ## Packed shard formats

An entry is `stateKey * payloadBase + payload`. Binary search compares the
entry with the interval for the desired key, without dividing at each branch.
The tree and its subtrees remain ordinary definitions, so shard proofs compose
with `treeAllOK_node` while every shard uses the same global lookup tree.
-/

private def compareWord (base key : Nat) : Nat → Ordering :=
  force (key * base) fun lo => force (lo + base) fun hi => fun word =>
    if word < lo then .lt else if word < hi then .eq else .gt

private def digitAt (base word : Nat) (c : Col) : Nat := word / base ^ c.val % base

/-- Column zero is the least significant digit (as in the Stage 3 reply word). -/
def packColumns (base : Nat) (f : Col → Nat) : Nat :=
  ((((f 5 * base + f 4) * base + f 3) * base + f 2) * base + f 1) * base + f 0

/-- Adapter for the literal `.leaf` and `.node left word right` data in
`Gen3/W6x4Z` and `Gen3/W6x6Z`. Their exported theorem is `WinFor`; their
unmodified numeric words can be checked here directly against the SW game. -/
def stage3DAG (t : CTree Nat) : FiniteDAG Nat where
  tree := t
  compareEntry := compareWord 117649
  decode word := withDigit 117649 word fun key replies =>
    ⟨key, unpackState 513 11 key, fun c =>
      let w := digitAt 7 replies c
      if h : w < 6 then some ⟨⟨w, h⟩, .stage3⟩ else none⟩

def stage3RootOK (t : CTree Nat) (p : Pos6) : Bool :=
  childOK (stage3DAG t) p (packState 513 11 p) ||
    childOK (stage3DAG t) p (packState 513 11 p.mirror) true

theorem stage3_tree_sw_wwin {H : Nat} {t : CTree Nat} {p : Pos6}
    (all : treeAllOK (nodeOK H (stage3DAG t)) t = true) (root : stage3RootOK t p = true) :
    WWin false (pos6ToPos H p) := by
  simp only [stage3RootOK, Bool.or_eq_true] at root
  rcases root with direct | mirror
  · exact finiteDAG_sound (d := stage3DAG t) all direct
  · exact finiteDAG_sound (d := stage3DAG t) all mirror

def Pos6.empty : Pos6 := ⟨fun _ => 0, fun _ => 0⟩

theorem pos6ToPos_empty (H : Nat) : pos6ToPos H Pos6.empty = emptyPos H := by
  refine Pos.ext rfl (funext fun _ => Axis.ext rfl (funext fun y => ?_))
  cases y <;> rfl

/-- Stage 3's three opening responses and their reflections, in physical column order. -/
def openingReplies (w0 w1 w2 : Col) : Col → Col :=
  six w0 w1 w2 (Complete.mirrorCol w2) (Complete.mirrorCol w1) (Complete.mirrorCol w0)

def stage3OpeningOK (H : Nat) (t : CTree Nat) (answers : Col → Col) : Bool :=
  decide (Live6 H Pos6.empty ∧ ∀ c : Col,
    let mid := Pos6.empty.push c false
    Live6 H mid ∧ mid.ht (answers c) < H ∧ stage3RootOK t (mid.push (answers c) true) = true)

/-- Instantiate with `openingReplies 2 3 3` at height 4 or `openingReplies 3 1 3`
at height 6. The same shard proof discharges all six openings, including mirrors. -/
theorem stage3_empty_sw_wwin {H : Nat} {t : CTree Nat} {answers : Col → Col}
    (all : treeAllOK (nodeOK H (stage3DAG t)) t = true) (opening : stage3OpeningOK H t answers = true) :
    WWin false (emptyPos H) := by
  have wf : Pos6.empty.WF H := fun _ => ⟨Nat.zero_le _, Nat.zero_lt_one⟩
  obtain ⟨live, moves⟩ := of_decide_eq_true opening
  rw [← pos6ToPos_empty]
  apply WWin.black (live_physical wf live)
  intro c hc
  obtain ⟨live₁, free, found⟩ := moves c
  have wf₁ := wf_push wf ((free_iff _ _ _).mp hc) false
  rw [← pos6ToPos_push wf]
  apply WWin.white (live_physical wf₁ live₁) (answers c) ((free_iff _ _ _).mpr free)
  rw [← pos6ToPos_push wf₁]
  exact stage3_tree_sw_wwin all found

/-- Each of the six action digits is `white + 7 * tag`. White digit 6 means
absent. Tags 0, 1, 2, 3, 4 mean immediate, mate1, ZCE, child, reflected child.
A PairLeaf tag is `5 + packColumns 7 (fun c => (M c).val)`. Its six partner
digits must all be columns. All radix constants, including this one, are odd. -/
abbrev actionBase : Nat := 823579

abbrev compactPayloadBase : Nat := actionBase ^ 6

def compactKey (p : Pos6) : Nat := packState 65537 17 p

/-- Pack six action digits, each less than `actionBase`, below the position key. -/
def compactWord (p : Pos6) (action : Col → Nat) : Nat :=
  compactKey p * compactPayloadBase + packColumns actionBase action

private def compactReply (p : Pos6) (c : Col) (action : Nat) : Option Reply :=
  let w := action % 7
  if hw : w < 6 then
    let white : Col := ⟨w, hw⟩
    let q := (p.push c false).push white true
    match action / 7 with
    | 0 => some ⟨white, .winAfterReply⟩
    | 1 => some ⟨white, .mate1⟩
    | 2 => some ⟨white, .zce⟩
    | 3 => some ⟨white, .child (compactKey q)⟩
    | 4 => some ⟨white, .child (compactKey q.mirror) true⟩
    | m + 5 =>
      if hm : m < 7 ^ 6 ∧ ∀ j, digitAt 7 m j < 6 then
        some ⟨white, .pairLeaf (fun j => ⟨digitAt 7 m j, hm.2 j⟩)⟩
      else none
  else none

def compactDAG (t : CTree Nat) : FiniteDAG Nat where
  tree := t
  compareEntry := compareWord compactPayloadBase
  decode word := withDigit compactPayloadBase word fun key choices =>
    let p := unpackState 65537 17 key
    ⟨key, p, fun c => compactReply p c (digitAt actionBase choices c)⟩

/-! ## Kernel regressions

The height-four root has twenty stones and column 3 is its only open column.
The first reply passes to a second record. The second reply completes White's
top-row four. Replacing the child by the root tests the state check on edges.
-/

namespace Tiny

def root : Pos6 := Pos6.ofFields 7 4 3 0 9 12 4 4 4 0 4 4
private def child : Pos6 := (root.push 3 false).push 3 true

private def onlyOpen (tag : ReplyEnd) (c : Col) : Option Reply :=
  if c = 3 then some ⟨3, tag⟩ else none

private def dag (childIdx : Nat) : FiniteDAG CertNode :=
  explicitDAG (.node (.node .leaf ⟨4, child, onlyOpen .winAfterReply⟩ .leaf)
    ⟨9, root, onlyOpen (.child childIdx)⟩ .leaf)

theorem two_node_ok : finiteCertOK 4 (dag 4) root 9 = true := by decide +kernel

theorem two_node_wwin : WWin false (pos6ToPos 4 root) := finiteCert_sound two_node_ok

theorem self_edge_rejected : finiteCertOK 4 (dag 9) root 9 = false := by decide +kernel

private def choices (tag : Nat) (c : Col) : Nat := if c = 3 then 3 + 7 * tag else 6

private def packed : CTree Nat :=
  .node .leaf (compactWord root (choices 3)) (.node .leaf (compactWord child (choices 0)) .leaf)

theorem packed_two_node_ok : finiteCertOK 4 (compactDAG packed) root (compactKey root) = true := by
  decide +kernel

/-- The first White reply can also close as a PairLeaf with six even column heights. -/
theorem packed_pairleaf_edge_ok :
    let tag := 5 + packColumns 7 Fin.val
    let t := CTree.node .leaf (compactWord root (choices tag)) .leaf
    finiteCertOK 4 (compactDAG t) root (compactKey root) = true := by decide +kernel

/-- Single original D-shard entries whose legal replies close locally. Each
exercises both the legacy Mate1 and ZCE cases; the second also has immediate wins. -/
private def singleton (word : Nat) : CTree Nat := .node .leaf word .leaf

theorem stage3_h4_sample : WWin false (pos6ToPos 4 (Pos6.ofFields 0 9 1 10 5 1 0 4 3 4 4 1)) :=
  stage3_tree_sw_wwin (t := singleton 129942796788256452742357) (by decide +kernel) (by decide +kernel)

theorem stage3_h6_sample : WWin false (pos6ToPos 6 (Pos6.ofFields 0 1 1 12 0 23 0 2 3 5 0 6)) :=
  stage3_tree_sw_wwin (t := singleton 14463697477387433866801) (by decide +kernel) (by decide +kernel)

private def oddPair : Pos6 := Pos6.ofFields 2 0 2 9 3 1 2 2 2 4 3 1

theorem explicit_matching_ok : pairLeafOK6 4 oddPair (six 0 1 2 3 5 4) = true := by decide +kernel

theorem unmatched_odd_rejected : pairLeafOK6 4 oddPair id = false := by decide +kernel

end Tiny

/-! ## Axiom audit -/

#print axioms treeAllOK_node
#print axioms treeLookup?_checked
#print axioms total_push
#print axioms total_le_capacity
#print axioms posToPos6_pos6ToPos
#print axioms pos6ToPos_posToPos6
#print axioms pos6ToPos_push
#print axioms four6_iff
#print axioms wwin6_implies_sw_wwin
#print axioms mate1OK6_sound
#print axioms zceAt6_sound
#print axioms zceOK6_sound
#print axioms pairLeafOK6_sound
#print axioms unpackState16_pack
#print axioms reply_progress
#print axioms finiteDAG_sound
#print axioms finiteCert_sound
#print axioms finiteCert_pos_sound
#print axioms stage3_tree_sw_wwin
#print axioms pos6ToPos_empty
#print axioms stage3_empty_sw_wwin
#print axioms Tiny.two_node_ok
#print axioms Tiny.two_node_wwin
#print axioms Tiny.self_edge_rejected
#print axioms Tiny.packed_two_node_ok
#print axioms Tiny.packed_pairleaf_edge_ok
#print axioms Tiny.stage3_h4_sample
#print axioms Tiny.stage3_h6_sample
#print axioms Tiny.explicit_matching_ok
#print axioms Tiny.unmatched_odd_rejected

end PairLeaf180.AllEven

/- Print generated theorems under their parent declarations as well. The public
API and examples at the two namespace roots are printed above. Check the
allowlist for every theorem in the module, including auxiliary proof terms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name && (`PairLeaf180.AllEven).isPrefixOf name then
      if let .thmInfo _ := info then
        if name.getPrefix != `PairLeaf180.AllEven && name.getPrefix != `PairLeaf180.AllEven.Tiny then
          elabCommand (← `(#print axioms $(mkIdent name)))
        let extra := (← collectAxioms name).filter fun a =>
          ![``propext, ``Classical.choice, ``Quot.sound].contains a
        unless extra.isEmpty do throwError "Unexpected axioms on {name}: {extra}"
        count := count + 1
  logInfo m!"Audited {count} exported theorem declarations."

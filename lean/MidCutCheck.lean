import MidCutMaster
import MidCutCone
import MidCutTableExt
import PairLeafEncoding

/-!
# Middle-cut transfer, part 11: Boolean certificate checking (foundations)

Decision procedures with specification theorems for the finite hypotheses of `transfer_sound_gen`,
`transfer_all` and `leaf_cone_win`.  Everything here works on Layer 0's `Pos` directly (no packing); it is meant
for runtime evaluation first (Gate 3a type).  Nothing in Layer 0 is modified.

* `fourB`  : `fourB p x = true ↔ Four p x` for every position (the fifteen line shapes of `Encoding.lines`).
-/

namespace PairLeaf180.MidCut.Check

open SW

/-! ## Fours -/

/-- cell `(c, y)` of `p` is a stone of colour `x` inside the board -/
def cellIs (p : Pos) (x : Bool) (c : Col) (y : Nat) : Bool :=
  decide (y ≤ p.h) && ((p.col c).read y == .stone x)

/-- the four cells of line shape `a` starting at row `y` -/
def lineAt (p : Pos) (x : Bool) (a : Encoding.Line) (y : Nat) : Bool :=
  cellIs p x (a.col 0) (y + a.dy 0) && cellIs p x (a.col 1) (y + a.dy 1) &&
  cellIs p x (a.col 2) (y + a.dy 2) && cellIs p x (a.col 3) (y + a.dy 3)

/-- some line of colour `x` (base row `y + 1` for `y < h`) -/
def fourB (p : Pos) (x : Bool) : Bool :=
  (List.range p.h).any fun y => Encoding.lines.xs.any fun a => lineAt p x a (y + 1)

theorem cellIs_iff {p : Pos} {x : Bool} {c : Col} {y : Nat} :
    cellIs p x c y = true ↔ y ≤ p.h ∧ (p.col c).read y = .stone x := by
  simp only [cellIs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  match i with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr (.inl rfl))
  | ⟨3, _⟩ => exact .inr (.inr (.inr rfl))

theorem line_pattern (a : Encoding.Line) : Pattern a.col a.dy := by
  cases a with
  | v c => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
  | hz c => exact .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩
  | up c => exact .inr ⟨fun _ => rfl, .inr (.inl fun _ => rfl)⟩
  | dn c => exact .inr ⟨fun _ => rfl, .inr (.inr fun _ => rfl)⟩

theorem pattern_line {cs : Slot → Col} {off : Slot → Nat} (pat : Pattern cs off) :
    ∃ a : Encoding.Line, cs = a.col ∧ off = a.dy := by
  rcases pat with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact ⟨.v (cs 0), funext hc, funext hd⟩
  · have near := hc 3
    change (cs 3).val = (cs 0).val + 3 at near
    let c : Fin 3 := ⟨(cs 0).val, by have := (cs 3).isLt; omega⟩
    rcases hd with hd | hd | hd
    · exact ⟨.hz c, funext fun i => Fin.ext (hc i), funext hd⟩
    · exact ⟨.up c, funext fun i => Fin.ext (hc i), funext hd⟩
    · exact ⟨.dn c, funext fun i => Fin.ext (hc i), funext hd⟩

theorem lineAt_iff {p : Pos} {x : Bool} {a : Encoding.Line} {y : Nat} :
    lineAt p x a y = true ↔ ∀ i : Fin 4, y + a.dy i ≤ p.h ∧ (p.col (a.col i)).read (y + a.dy i) = .stone x := by
  simp only [lineAt, Bool.and_eq_true, cellIs_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

theorem fourB_spec (p : Pos) (x : Bool) : fourB p x = true ↔ Four p x := by
  simp only [fourB, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨y, _, a, _, hl⟩
    have cells := lineAt_iff.mp hl
    exact ⟨a.col, a.dy, y + 1, line_pattern a, by omega, cells⟩
  · rintro ⟨cs, off, base, pat, pos, cells⟩
    obtain ⟨a, rfl, rfl⟩ := pattern_line pat
    refine ⟨base - 1, ?_, a, Encoding.lines.mem a, ?_⟩
    · have := (cells 0).1; omega
    · have e : base - 1 + 1 = base := by omega
      rw [e]
      exact lineAt_iff.mpr cells

/-! ## Positions given by column words -/

open Paired (prefixAxis prefixPos bump prefix_play prefix_congr)

/-- a column word bottom-up (`true` = White) as a colour function -/
def wordColor (l : List Bool) (y : Nat) : Bool := l.getD y false

/-- the position with column words `w` at height `H` -/
def wordsPos (H : Nat) (w : Col → List Bool) : Pos :=
  prefixPos H (fun c => (w c).length) (fun c => wordColor (w c))

/-- push a stone of colour `x` on column `c` -/
def push (w : Col → List Bool) (c : Col) (x : Bool) : Col → List Bool :=
  fun d => if d = c then w d ++ [x] else w d

theorem prefixAxis_stack (n : Nat) (f : Nat → Bool) : Stack (prefixAxis n f) := by
  refine ⟨Nat.zero_lt_succ _, rfl, ?_, ?_⟩
  · intro y pos occupied
    cases y with
    | zero => omega
    | succ y =>
      change y + 1 < n + 1 at occupied
      exact ⟨_, ite_eq_left (Nat.lt_of_succ_lt_succ occupied)⟩
  · intro y empty
    change n + 1 ≤ y at empty
    cases y with
    | zero => omega
    | succ y => exact ite_eq_right (by omega)

theorem wordsPos_stack (H : Nat) (w : Col → List Bool) (c : Col) : Stack ((wordsPos H w).col c) :=
  prefixAxis_stack _ _

@[simp] theorem wordsPos_h (H : Nat) (w : Col → List Bool) : (wordsPos H w).h = H := rfl

@[simp] theorem wordsPos_top (H : Nat) (w : Col → List Bool) (c : Col) :
    ((wordsPos H w).col c).top = (w c).length + 1 := rfl

theorem wordsPos_free {H : Nat} {w : Col → List Bool} {c : Col} :
    Free (wordsPos H w) c ↔ (w c).length < H := by
  simp only [Free, wordsPos_top, wordsPos_h]; omega

theorem push_length (w : Col → List Bool) (c d : Col) (x : Bool) :
    (push w c x d).length = bump (fun c => (w c).length) c d := by
  simp only [push, bump]
  split <;> simp

theorem wordColor_push_below {l : List Bool} {x : Bool} {y : Nat} (hy : y < l.length) :
    wordColor (l ++ [x]) y = wordColor l y := by
  simp only [wordColor, List.getD_eq_getElem?_getD, List.getElem?_append_left hy]

theorem wordColor_push_top (l : List Bool) (x : Bool) : wordColor (l ++ [x]) l.length = x := by
  simp [wordColor, List.getD_eq_getElem?_getD]

/-- A move is pushing a stone on the column word. -/
theorem wordsPos_play (H : Nat) (w : Col → List Bool) (c : Col) (x : Bool) :
    play (wordsPos H w) c x = wordsPos H (push w c x) := by
  have e1 : wordsPos H w = prefixPos H (fun c => (w c).length) (fun d => wordColor (push w c x d)) := by
    apply prefix_congr
    intro d y hy
    by_cases hd : d = c
    · subst hd; simp only [push, ↓reduceIte]; exact (wordColor_push_below hy).symm
    · simp [push, hd]
  rw [e1, prefix_play (c := c) (x := x)]
  · unfold wordsPos
    congr 1
    funext d
    rw [push_length]
  · simp only [push, ↓reduceIte]; exact wordColor_push_top _ _

/-! ## Pointwise comparison of column-indexed data -/

def allCols (f : Col → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

theorem col_cases (c : Col) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
  match c with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr (.inl rfl))
  | ⟨3, _⟩ => exact .inr (.inr (.inr (.inl rfl)))
  | ⟨4, _⟩ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | ⟨5, _⟩ => exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem allCols_iff {f : Col → Bool} : allCols f = true ↔ ∀ c, f c = true := by
  simp only [allCols, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ c
    rcases col_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h; exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

def colsEq {α : Type} [DecidableEq α] (f g : Col → α) : Bool := allCols fun c => decide (f c = g c)

theorem colsEq_iff {α : Type} [DecidableEq α] {f g : Col → α} : colsEq f g = true ↔ f = g := by
  rw [colsEq, allCols_iff]
  constructor
  · intro h; funext c; exact of_decide_eq_true (h c)
  · intro h c; subst h; exact decide_eq_true rfl

/-! ## Certificates of the game G′ -/

inductive Reply where
  | move (e : Col)
  | freeze
  deriving DecidableEq

/-- one state `(Q, cs)` of a certificate; `next c` indexes the successor after Black plays `c` -/
structure Entry where
  words : Col → List Bool
  cuts : CutState
  leaf : Bool
  reply : Col → Option Reply
  next : Col → Nat

structure Cert where
  H : Nat
  entries : Array Entry

def Cert.BN (k : Cert) (Q : Pos) (cs : CutState) : Prop :=
  ∃ n ∈ k.entries.toList, n.leaf = false ∧ wordsPos k.H n.words = Q ∧ n.cuts = cs

def Cert.LF (k : Cert) (Q : Pos) (cs : CutState) : Prop :=
  ∃ n ∈ k.entries.toList, n.leaf = true ∧ wordsPos k.H n.words = Q ∧ n.cuts = cs

def replyCol : Option Reply → Option Col
  | some (.move e) => some e
  | _ => none

open Classical in
/-- White's answer function of the certificate (any entry representing the state; all entries are checked) -/
noncomputable def Cert.rep (k : Cert) (Q : Pos) (cs : CutState) (c : Col) : Option Col :=
  if h : k.BN Q cs then replyCol ((Classical.choose h).reply c) else none

theorem Cert.rep_spec {k : Cert} {Q : Pos} {cs : CutState} (h : k.BN Q cs) :
    ∃ n ∈ k.entries.toList, n.leaf = false ∧ wordsPos k.H n.words = Q ∧ n.cuts = cs ∧
      ∀ c, k.rep Q cs c = replyCol (n.reply c) := by
  obtain ⟨mem, lf, eq, ecs⟩ := Classical.choose_spec h
  refine ⟨Classical.choose h, mem, lf, eq, ecs, fun c => ?_⟩
  simp only [Cert.rep, dif_pos h]

/-! ### level-0 bookkeeping on column words -/

/-- `afterMove` on column words -/
def afterMoveW (H : Nat) (cs : CutState) (w : Col → List Bool) (c : Col) : CutState :=
  if (w c).length = H ∧ cs c = none then upd cs c (some (H, false, true)) else cs

theorem afterMove_words (H : Nat) (cs : CutState) (w : Col → List Bool) (c : Col) :
    afterMove cs (wordsPos H w) c = afterMoveW H cs w c := by
  unfold afterMove afterMoveW
  simp only [wordsPos_top, wordsPos_h, Nat.add_right_cancel_iff]

def parkedW (w : Col → List Bool) (cs : CutState) (c : Col) : Bool :=
  match cs c with
  | none => false
  | some (r, _, _) => decide ((w c).length = r)

theorem parkedW_iff {H : Nat} {w : Col → List Bool} {cs : CutState} {c : Col} :
    parkedW w cs c = true ↔ Parked (wordsPos H w) cs c := by
  unfold parkedW Parked
  cases h : cs c with
  | none => simp
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    simp only [decide_eq_true_eq, wordsPos_top, Nat.add_right_cancel_iff]
    constructor
    · intro e; exact ⟨r, p0, p1, rfl, e⟩
    · rintro ⟨r', p0', p1', he, e⟩
      cases he; exact e

/-- the certificate has an entry with exactly these words and cuts at index `i` -/
def lookupOK (k : Cert) (i : Nat) (w : Col → List Bool) (cs : CutState) : Bool :=
  match k.entries[i]? with
  | some m => colsEq m.words w && colsEq m.cuts cs
  | none => false

theorem lookupOK_spec {k : Cert} {i : Nat} {w : Col → List Bool} {cs : CutState}
    (h : lookupOK k i w cs = true) : k.BN (wordsPos k.H w) cs ∨ k.LF (wordsPos k.H w) cs := by
  unfold lookupOK at h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true, colsEq_iff] at h
    obtain ⟨hw, hc⟩ := h
    have mem : m ∈ k.entries.toList := by
      rw [Array.getElem?_eq_some_iff] at hm
      obtain ⟨hi, rfl⟩ := hm
      exact Array.getElem_mem_toList hi
    cases hl : m.leaf
    · exact .inl ⟨m, mem, hl, by rw [hw], hc⟩
    · exact .inr ⟨m, mem, hl, by rw [hw], hc⟩
  · contradiction

/-- the level-0 invariant `Good` and the existence of a free column -/
def goodB (H : Nat) (n : Entry) : Bool :=
  allCols fun c => decide ((n.words c).length ≤ H) &&
    (match n.cuts c with
     | none => decide ((n.words c).length ≠ H)
     | some (r, p0, p1) => decide (r ≤ (n.words c).length) &&
         (!decide ((n.words c).length = r) || (p0 == false && p1 == true)))

def roomB (H : Nat) (n : Entry) : Bool :=
  !(allCols fun c => decide (H ≤ (n.words c).length))

theorem goodB_spec {H : Nat} {n : Entry} (h : goodB H n = true) : Good (wordsPos H n.words) n.cuts := by
  have hc := allCols_iff.mp h
  refine ⟨wordsPos_stack H n.words, ?_, ?_, ?_, ?_⟩
  · intro c
    have := hc c; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [wordsPos_top, wordsPos_h]; omega
  · intro c r p0 p1 e
    have := hc c; rw [e] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [wordsPos_top]; omega
  · intro c r p0 p1 e t
    have := hc c; rw [e] at this
    simp only [wordsPos_top, Nat.add_right_cancel_iff] at t
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq] at this
    obtain ⟨_, _, h3⟩ := this
    rcases h3 with h3 | h3
    · exact absurd t h3
    · exact h3
  · intro c full
    have := hc c
    simp only [wordsPos_top, wordsPos_h, Nat.add_right_cancel_iff] at full
    intro e; rw [e] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2 full

theorem roomB_spec {H : Nat} {n : Entry} (h : roomB H n = true) : ∃ c, Free (wordsPos H n.words) c := by
  simp only [roomB, Bool.not_eq_true'] at h
  apply Classical.byContradiction
  intro hn
  have : allCols (fun c => decide (H ≤ (n.words c).length)) = true := by
    apply allCols_iff.mpr
    intro c
    apply decide_eq_true
    have hf : ¬ Free (wordsPos H n.words) c := fun hf => hn ⟨c, hf⟩
    rw [wordsPos_free] at hf
    omega
  rw [this] at h; contradiction

/-! ### structural closure -/

/-- Black plays `c` at entry `n`: White's answer is legal and leads to a four or to the indexed entry -/
def edgeOK (k : Cert) (n : Entry) (c : Col) : Bool :=
  if (n.words c).length < k.H then
    match n.reply c with
    | none => false
    | some (.move e) =>
        decide ((push n.words c false e).length < k.H) &&
        !(parkedW (push n.words c false) (afterMoveW k.H n.cuts (push n.words c false) c) e) &&
        (fourB (wordsPos k.H (push (push n.words c false) e true)) true ||
          lookupOK k (n.next c) (push (push n.words c false) e true)
            (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e))
    | some .freeze =>
        decide (n.cuts c = none) && decide ((n.words c).length + 1 ≠ k.H) &&
          lookupOK k (n.next c) n.words (upd n.cuts c (some ((n.words c).length, false, true)))
  else true

def entryOK (k : Cert) (n : Entry) : Bool :=
  goodB k.H n && roomB k.H n && (n.leaf || allCols fun c => edgeOK k n c)

def closedB (k : Cert) : Bool := k.entries.toList.all (entryOK k)

theorem entryOK_parts {k : Cert} {n : Entry} (h : entryOK k n = true) :
    goodB k.H n = true ∧ roomB k.H n = true ∧ (n.leaf = false → ∀ c, edgeOK k n c = true) := by
  simp only [entryOK, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨g, r⟩, e⟩ := h
  refine ⟨g, r, fun lf => ?_⟩
  rcases e with e | e
  · rw [lf] at e; contradiction
  · exact allCols_iff.mp e

theorem closed_of_check {k : Cert} (ok : closedB k = true) : Closed k.BN k.LF k.rep := by
  have all : ∀ n ∈ k.entries.toList, entryOK k n = true := fun n mem => List.all_eq_true.mp ok n mem
  refine ⟨?_, ?_, ?_⟩
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩)
    · exact goodB_spec (entryOK_parts (all n mem)).1
    · exact goodB_spec (entryOK_parts (all n mem)).1
  · rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | ⟨n, mem, _, rfl, rfl⟩)
    · exact roomB_spec (entryOK_parts (all n mem)).2.1
    · exact roomB_spec (entryOK_parts (all n mem)).2.1
  · intro Q cs c bn hc
    obtain ⟨n, mem, lf, rfl, rfl, hrep⟩ := Cert.rep_spec bn
    have he := (entryOK_parts (all n mem)).2.2 lf c
    have hlen : (n.words c).length < k.H := wordsPos_free.mp hc
    unfold edgeOK at he
    rw [if_pos hlen] at he
    rw [hrep c]
    cases hr : n.reply c with
    | none => rw [hr] at he; contradiction
    | some r =>
      cases r with
      | move e =>
        rw [hr] at he
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
        obtain ⟨⟨hfe, hnp⟩, out⟩ := he
        refine .inl ⟨e, rfl, ?_, ?_, ?_⟩
        · rw [wordsPos_play]; exact wordsPos_free.mpr hfe
        · rw [wordsPos_play, afterMove_words]
          intro hp
          rw [← parkedW_iff] at hp
          rw [hp] at hnp; contradiction
        · rw [wordsPos_play, afterMove_words, wordsPos_play, afterMove_words]
          rcases out with w | l
          · exact .inl ((fourB_spec _ _).mp w)
          · exact .inr (lookupOK_spec l)
      | freeze =>
        rw [hr] at he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨hnone, htop⟩, look⟩ := he
        refine .inr ⟨rfl, hnone, ?_, ?_⟩
        · rw [wordsPos_play]
          simp only [wordsPos_top, wordsPos_h, push, ↓reduceIte, List.length_append, List.length_singleton]
          omega
        · have := lookupOK_spec look
          simp only [wordsPos_top, Nat.add_sub_cancel]
          exact this

/-! ## Level conditions -/

open AllEven (allowedCheck allowedCheck_spec allowedRanks mem_allowedRanks)

/-- `f j` for every level `lo ≤ j ≤ J` -/
def levelsB (lo J : Nat) (f : Nat → Bool) : Bool :=
  (List.range (J + 1)).all fun j => decide (j < lo) || f j

theorem levelsB_spec {lo J : Nat} {f : Nat → Bool} (h : levelsB lo J f = true) :
    ∀ j, lo ≤ j → j ≤ J → f j = true := by
  intro j hl hu
  have := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1

/-- no Black four in the completion images at levels `lo … J` -/
def noBlackB (lo J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  levelsB lo J fun j => !fourB (img j Q cs (fullFill j)) false

theorem noBlackB_spec {lo J : Nat} {Q : Pos} {cs : CutState} (h : noBlackB lo J Q cs = true) :
    ∀ j, lo ≤ j → j ≤ J → ¬ Four (img j Q cs (fullFill j)) false := by
  intro j hl hu bad
  have := levelsB_spec h j hl hu
  rw [(fourB_spec _ _).mpr bad] at this
  contradiction

/-- the highest row `y ≤ a` where the column is not 2-periodic (`read y ≠ read (y - 2)`), `0` if none -/
def lowMark (s : Axis) : Nat → Nat
  | 0 => 0
  | y + 1 => if s.read (y + 1) == s.read (y + 1 - 2) then lowMark s y else y + 1

theorem lowMark_le (s : Axis) : ∀ a, lowMark s a ≤ a
  | 0 => Nat.le_refl _
  | y + 1 => by
    unfold lowMark
    split
    · exact Nat.le_succ_of_le (lowMark_le s y)
    · exact Nat.le_refl _

theorem lowMark_periodic (s : Axis) : ∀ a y, lowMark s a < y → y ≤ a → s.read y = s.read (y - 2)
  | 0, y, h1, h2 => by simp [lowMark] at h1; omega
  | a + 1, y, h1, h2 => by
    unfold lowMark at h1
    split at h1
    · rename_i he
      by_cases e : y = a + 1
      · subst e; exact beq_iff_eq.mp he
      · exact lowMark_periodic s a y h1 (by omega)
    · omega

/-- the canonical completion shape: inside the inserted band, cut at the lower mark of the band containing row
    `r + 2` of the completion image (as `stabnew_lz.canon`); air in undeclared columns -/
def canonX (J : Nat) (Q : Pos) (cs : CutState) : Rank := fun c =>
  match cs c with
  | none => (Q.col c).top + 1
  | some (r, p0, p1) => lowMark (imgAxis (Q.col c) r p0 p1 J) (r + 2)

def chainB (J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  allowedCheck (img J Q cs (fullFill J)) (canonX J Q cs)

theorem chainB_spec {J : Nat} {Q : Pos} {cs : CutState} (h : chainB J Q cs = true) : ChainOK J Q cs := by
  refine ⟨canonX J Q cs, allowedCheck_spec.mp h, ?_, ?_⟩
  · intro c hc; simp only [canonX, hc]
  · intro c r p0 p1 hc
    simp only [canonX, hc]
    exact ⟨lowMark_le _ _, fun y h1 h2 => lowMark_periodic _ _ y h1 h2⟩

/-! ## Terminal windows -/

def keep0B (N : Pos) (cs : CutState) (c : Col) (y : Nat) : Bool :=
  match cs c with
  | none => true
  | some (r, p0, p1) => decide (y ≤ r) || (pairColor p0 p1 (y - r) &&
      (List.range (y + 1)).all fun t => decide (t < 1) || !decide (r + 2 * t < y) ||
        ((N.col c).read (y - 2 * t) == .stone true))

theorem keep0B_spec {N : Pos} {cs : CutState} {c : Col} {y : Nat} (h : keep0B N cs c y = true) :
    Keep0 N cs c y := by
  unfold keep0B at h; unfold Keep0
  cases hc : cs c with
  | none => trivial
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [hc] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨hp, ht⟩
    · exact .inl h
    · refine .inr ⟨hp, fun t h1 h2 => ?_⟩
      have := List.all_eq_true.mp ht t (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
      rcases this with (h3 | h3) | h3
      · omega
      · exact absurd h2 h3
      · exact h3

def keep2B (N : Pos) (cs : CutState) (c : Col) (y : Nat) : Bool :=
  match cs c with
  | none => false
  | some (r, p0, p1) => decide (r + 1 < (N.col c).top) && (decide (r < y) || (pairColor p0 p1 (y + r) &&
      (List.range (r + 1)).all fun t => decide (t < 1) || !decide (y + 2 * t ≤ r) ||
        ((N.col c).read (y + 2 * t) == .stone true)))

theorem keep2B_spec {N : Pos} {cs : CutState} {c : Col} {y : Nat} (h : keep2B N cs c y = true) :
    Keep2 N cs c y := by
  unfold keep2B at h; unfold Keep2
  cases hc : cs c with
  | none => rw [hc] at h; contradiction
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [hc] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨htop, h⟩ := h
    refine ⟨htop, ?_⟩
    rcases h with h | ⟨hp, ht⟩
    · exact .inl h
    · refine .inr ⟨hp, fun t h1 h2 => ?_⟩
      have := List.all_eq_true.mp ht t (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
      rcases this with (h3 | h3) | h3
      · omega
      · exact absurd h2 h3
      · exact h3

/-- all four cells of line `a` at row `y` satisfy the cell rule `f` -/
def cellsAll (a : Encoding.Line) (y : Nat) (f : Col → Nat → Bool) : Bool :=
  f (a.col 0) (y + a.dy 0) && f (a.col 1) (y + a.dy 1) && f (a.col 2) (y + a.dy 2) && f (a.col 3) (y + a.dy 3)

theorem cellsAll_spec {a : Encoding.Line} {y : Nat} {f : Col → Nat → Bool} (h : cellsAll a y f = true) :
    ∀ i : Fin 4, f (a.col i) (y + a.dy i) = true := by
  simp only [cellsAll, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  intro i
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- a White four of `N` all of whose cells keep their row, or all of whose cells shift by `2j` -/
def windowB (N : Pos) (cs : CutState) : Bool :=
  (List.range N.h).any fun y => Encoding.lines.xs.any fun a =>
    lineAt N true a (y + 1) && (cellsAll a (y + 1) (keep0B N cs) || cellsAll a (y + 1) (keep2B N cs))

theorem windowB_spec {N : Pos} {cs : CutState} (h : windowB N cs = true) :
    ∃ (wc : Slot → Col) (off : Slot → Nat) (base : Nat), Pattern wc off ∧ 0 < base ∧
      (∀ i, base + off i ≤ N.h ∧ (N.col (wc i)).read (base + off i) = .stone true) ∧
      ((∀ i, Keep0 N cs (wc i) (base + off i)) ∨ (∀ i, Keep2 N cs (wc i) (base + off i))) := by
  simp only [windowB, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨y, _, a, _, hl, hk⟩ := h
  refine ⟨a.col, a.dy, y + 1, line_pattern a, by omega, lineAt_iff.mp hl, ?_⟩
  rcases hk with k0 | k2
  · exact .inl fun i => keep0B_spec (cellsAll_spec k0 i)
  · exact .inr fun i => keep2B_spec (cellsAll_spec k2 i)

/-! ## The certificate check and its soundness (leafless, FREEZE-free certificates) -/

/-- level conditions of one entry (levels `lo … J`) -/
def entryKB (k : Cert) (lo J : Nat) (n : Entry) : Bool :=
  noBlackB lo J (wordsPos k.H n.words) n.cuts && chainB J (wordsPos k.H n.words) n.cuts &&
  allCols fun c =>
    if (n.words c).length < k.H then
      noBlackB lo J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      chainB J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) &&
      (match n.reply c with
       | some (.move e) =>
           !fourB (wordsPos k.H (push (push n.words c false) e true)) true ||
           windowB (wordsPos k.H (push (push n.words c false) e true))
             (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
       | _ => true)
    else true

/-- this first version accepts certificates without PairLeaf leaves and without FREEZE answers -/
def simpleB (n : Entry) : Bool :=
  !n.leaf && allCols fun c => !decide (n.reply c = some .freeze)

def certB (k : Cert) (J : Nat) : Bool :=
  closedB k && k.entries.toList.all fun n => entryKB k 0 J n && simpleB n

theorem certB_parts {k : Cert} {J : Nat} (h : certB k J = true) :
    closedB k = true ∧ ∀ n ∈ k.entries.toList, entryKB k 0 J n = true ∧ n.leaf = false ∧
      ∀ c, n.reply c ≠ some .freeze := by
  simp only [certB, Bool.and_eq_true] at h
  refine ⟨h.1, fun n mem => ?_⟩
  have := List.all_eq_true.mp h.2 n mem
  simp only [Bool.and_eq_true, simpleB, Bool.not_eq_true'] at this
  obtain ⟨kb, lf, fz⟩ := this
  refine ⟨kb, lf, fun c => ?_⟩
  have := allCols_iff.mp fz c
  simpa using this

theorem entryKB_parts {k : Cert} {lo J : Nat} {n : Entry} (h : entryKB k lo J n = true) :
    noBlackB lo J (wordsPos k.H n.words) n.cuts = true ∧ chainB J (wordsPos k.H n.words) n.cuts = true ∧
    ∀ c, (n.words c).length < k.H →
      noBlackB lo J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) = true ∧
      chainB J (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) = true ∧
      ∀ e, n.reply c = some (.move e) →
        Four (wordsPos k.H (push (push n.words c false) e true)) true →
        windowB (wordsPos k.H (push (push n.words c false) e true))
          (afterMoveW k.H (afterMoveW k.H n.cuts (push n.words c false) c) (push (push n.words c false) e true) e)
          = true := by
  simp only [entryKB, Bool.and_eq_true] at h
  obtain ⟨⟨nb, ch⟩, ed⟩ := h
  refine ⟨nb, ch, fun c hc => ?_⟩
  have := allCols_iff.mp ed c
  rw [if_pos hc] at this
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨nb1, ch1⟩, rest⟩ := this
  refine ⟨nb1, ch1, fun e he four => ?_⟩
  rw [he] at rest
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at rest
  rcases rest with r | r
  · rw [(fourB_spec _ _).mpr four] at r; contradiction
  · exact r

theorem replyCol_some {r : Option Reply} {e : Col} (h : replyCol r = some e) : r = some (.move e) := by
  unfold replyCol at h
  split at h
  · cases h; rfl
  · contradiction

theorem img_zero_of_fill {N : Pos} {cs : CutState} {m : Col → Nat} (f : FillOK 0 N cs m) :
    img 0 N cs m = N := by
  rw [img_congr_fill (m' := zeroFill) (fun c pk => by have := f.le c pk; simp [zeroFill]; omega)]
  exact img_level_zero N cs zeroFill (fun _ _ => rfl)

/-- **Every level, including the base height**, of every node of a checked certificate is won by White. -/
theorem cert_levels {k : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB k J = true) :
    ∀ j Q cs m, k.BN Q cs → FillOK j Q cs m → WWin false (img j Q cs m) := by
  obtain ⟨cb, ents⟩ := certB_parts ok
  have cl := closed_of_check cb
  have noLF : ∀ Q cs, ¬ k.LF Q cs := by
    rintro Q cs ⟨n, mem, lf, _, _⟩
    have := (ents n mem).2.1; rw [lf] at this; contradiction
  -- the level conditions, available for every entry representing a state
  have K1 : ∀ Q cs, k.BN Q cs ∨ k.LF Q cs →
      (∀ j, j ≤ J → ¬ Four (img j Q cs (fullFill j)) false) ∧ ChainOK J Q cs := by
    rintro Q cs (⟨n, mem, _, rfl, rfl⟩ | h)
    · obtain ⟨nb, ch, _⟩ := entryKB_parts (ents n mem).1
      exact ⟨fun j hj => noBlackB_spec nb j (Nat.zero_le _) hj, chainB_spec ch⟩
    · exact absurd h (noLF Q cs)
  have KW : ∀ Q cs c, k.BN Q cs → Free Q c →
      (∀ j, j ≤ J → ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false) ∧
      ChainOK J (play Q c false) (afterMove cs (play Q c false) c) := by
    rintro Q cs c ⟨n, mem, _, rfl, rfl⟩ hc
    obtain ⟨_, _, ed⟩ := entryKB_parts (ents n mem).1
    obtain ⟨nb1, ch1, _⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact ⟨fun j hj => noBlackB_spec nb1 j (Nat.zero_le _) hj, chainB_spec ch1⟩
  have KB : ∀ Q cs c e, k.BN Q cs → Free Q c → k.rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      ∃ (wc : Slot → Col) (off : Slot → Nat) (base : Nat), Pattern wc off ∧ 0 < base ∧
        (∀ i, base + off i ≤ (play (play Q c false) e true).h ∧
          ((play (play Q c false) e true).col (wc i)).read (base + off i) = .stone true) ∧
        ((∀ i, Keep0 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i)) ∨
         (∀ i, Keep2 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i))) := by
    intro Q cs c e bn hc hrep four
    obtain ⟨n, mem, _, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hrep
    have hre := replyCol_some hrep
    obtain ⟨_, _, ed⟩ := entryKB_parts (ents n mem).1
    obtain ⟨_, _, win⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, wordsPos_play] at four ⊢
    rw [afterMove_words, afterMove_words]
    exact windowB_spec (win e hre four)
  intro j
  cases j with
  | zero =>
    -- the base height: the certificate never answers FREEZE, so level 0 is the real game
    intro Q cs m bn f
    apply transfer_sound_gen cl
    · right
      intro Q cs c bn hc hnone
      obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
      rw [hr c] at hnone
      have he := (entryOK_parts (List.all_eq_true.mp cb n mem)).2.2 lf c
      unfold edgeOK at he
      rw [if_pos (wordsPos_free.mp hc)] at he
      have nf := (ents n mem).2.2 c
      cases hrc : n.reply c with
      | none => rw [hrc] at he; contradiction
      | some r =>
        cases r with
        | move e => rw [hrc] at hnone; simp [replyCol] at hnone
        | freeze => exact nf hrc
    · intro Q cs h; exact (K1 Q cs h).1 0 (Nat.zero_le _)
    · intro Q cs c bn hc; exact (KW Q cs c bn hc).1 0 (Nat.zero_le _)
    · intro Q cs c e m bn hc hrep four f
      rw [img_zero_of_fill f]; exact four
    · intro Q cs m lf; exact absurd lf (noLF Q cs)
    · exact .inl bn
    · exact f
  | succ i =>
    intro Q cs m bn f
    apply transfer_all hJ cl
    · intro Q cs lf; exact absurd lf (noLF Q cs)
    · intro Q cs h; exact ⟨fun j _ hj => (K1 Q cs h).1 j hj, (K1 Q cs h).2⟩
    · intro Q cs c bn hc; exact ⟨fun j _ hj => (KW Q cs c bn hc).1 j hj, (KW Q cs c bn hc).2⟩
    · exact KB
    · intro Q cs lf; exact absurd lf (noLF Q cs)
    · intro Q cs lf; exact absurd lf (noLF Q cs)
    · intro Q cs lf; exact absurd lf (noLF Q cs)
    · intro Q cs lf; exact absurd lf (noLF Q cs)
    · exact Nat.succ_pos i
    · exact .inl bn
    · exact f

/-! ### the root: a unique official shape matching the declared cuts -/

def rootOKB (Q : Pos) (cs : CutState) (a : Rank) : Bool :=
  allCols fun c => match cs c with
  | none => decide (a c = (Q.col c).top + 1)
  | some (r, p0, p1) => decide (r + 1 < (Q.col c).top) && decide (2 ≤ r) &&
      ((Q.col c).read (r - 1) == .stone p0) && ((Q.col c).read r == .stone p1) && decide (a c ≤ r) &&
      (List.range (r + 1)).all fun y => !decide (a c < y) || ((Q.col c).read y == (Q.col c).read (y - 2))

theorem rootOKB_spec {Q : Pos} {cs : CutState} {a : Rank} (h : rootOKB Q cs a = true) : RootOK Q cs a := by
  have hc := allCols_iff.mp h
  refine ⟨fun c e => ?_, fun c r p0 p1 e => ?_⟩
  · have := hc c; rw [e] at this; exact of_decide_eq_true this
  · have := hc c; rw [e] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
    refine ⟨h1, h2, h3, h4, h5, fun y l u => ?_⟩
    have := List.all_eq_true.mp h6 y (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
    rcases this with h7 | h7
    · exact absurd l h7
    · exact h7

def rootB (H : Nat) (n : Entry) : Bool :=
  match allowedRanks (wordsPos H n.words) with
  | [a] => rootOKB (wordsPos H n.words) n.cuts a
  | _ => false

theorem rootB_spec {H : Nat} {n : Entry} (h : rootB H n = true) :
    ∃ a, (∀ k, Allowed (wordsPos H n.words) k ↔ k = a) ∧ RootOK (wordsPos H n.words) n.cuts a := by
  unfold rootB at h
  split at h
  · rename_i a ha
    refine ⟨a, fun k => ?_, rootOKB_spec h⟩
    rw [← mem_allowedRanks, ha, List.mem_singleton]
  · contradiction

/-- **Main theorem.** A checked certificate wins the whole official cone of its (rank-one, aligned) root. -/
theorem cert_cone_win {k : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB k J = true)
    {root : Entry} (mem : root ∈ k.entries.toList) (rl : root.leaf = false) (ro : rootB k.H root = true) :
    ∀ r, Cone (wordsPos k.H root.words) r → WWin false r := by
  obtain ⟨a, huniq, rok⟩ := rootB_spec ro
  have bn : k.BN (wordsPos k.H root.words) root.cuts := ⟨root, mem, rl, rfl, rfl⟩
  have fill : ∀ j, FillOK j (wordsPos k.H root.words) root.cuts zeroFill :=
    fun j => ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  apply leaf_cone_win (wordsPos_stack k.H root.words) huniq rok
  · have := cert_levels hJ ok 0 _ _ zeroFill bn (fill 0)
    rwa [img_level_zero _ _ zeroFill (fun _ _ => rfl)] at this
  · intro i _; exact cert_levels hJ ok i _ _ zeroFill bn (fill i)

/-! ## Leaves (second checker version): PairLeaf leaf images through Layer 0's `leafCheck` -/

open AllEven (Rep PackedCol Partners LeafCert MatchBook leafCheck leafCheck_sound)
open Complete (posToBoard6)

/-- equality of two stacked positions, decided on the occupied rows -/
def samePosB (a b : Pos) : Bool :=
  decide (a.h = b.h) && allCols fun c => decide ((a.col c).top = (b.col c).top) &&
    (List.range ((a.col c).top + 1)).all fun y => (a.col c).read y == (b.col c).read y

theorem samePosB_spec {a b : Pos} (sa : ∀ c, Stack (a.col c)) (sb : ∀ c, Stack (b.col c))
    (h : samePosB a b = true) : a = b := by
  simp only [samePosB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hh, hc⟩ := h
  apply Pos.ext hh
  funext c
  have := allCols_iff.mp hc c
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  obtain ⟨ht, hr⟩ := this
  apply Axis.ext ht
  funext y
  by_cases hy : y < (a.col c).top
  · exact hr y (by omega)
  · rw [(sa c).air y (by omega), (sb c).air y (by omega)]

theorem img_stack {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} (g : Good Q cs) (c : Col) :
    Stack ((img j Q cs m).col c) := by
  show Stack (imgCol j Q cs m c)
  unfold imgCol
  cases h : cs c with
  | none => exact g.stack c
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    exact imgAxis_stack (g.stack c) (g.below c r p0 p1 h) p0 p1 _

/-- packed copy of a position (correctness is not needed: `leafB` compares it with the position) -/
def colMask (s : Axis) : Nat → Nat
  | 0 => 0
  | n + 1 => colMask s n + (if s.read (n + 1) == .stone false then 2 ^ n else 0)

def repOfPos (p : Pos) : Rep := ⟨p.h, fun c => ⟨(p.col c).top - 1, colMask (p.col c) ((p.col c).top - 1)⟩⟩

/-- copies of Layer 0's private automatic leaf-certificate construction (`pairingPool`, `automaticCharts`,
    `leafWitness`); `leafCheck_sound` holds for every certificate, so these need no proofs -/
def pairingPool' : Nat → List Col → List Partners
  | _, [] => [id]
  | 0, _::_ => []
  | fuel+1, a::as => as.flatMap fun b =>
    (pairingPool' fuel (as.erase b)).map fun m c => if c=a then b else if c=b then a else m c

def rankBeq (a b : Rank) : Bool := allCols fun c => a c == b c
def belowB (a b : Rank) : Bool := allCols fun c => decide (a c ≤ b c)

def automaticCharts' (book : MatchBook) : Nat → List Rank → LeafCert
  | 0, _ => .point book
  | fuel+1, ks =>
    if ks.isEmpty then .point book else
      let incomparable := ks.findSome? fun a =>
        (ks.find? fun b => !(belowB a b || belowB b a)).map (a,·)
      match incomparable with
      | none => .chart (ks.mergeSort (fun a b => belowB a b)) book
      | some (a,b) => .fork a b (automaticCharts' book fuel (ks.filter (fun k => !rankBeq k a)))
                                (automaticCharts' book fuel (ks.filter (fun k => !rankBeq k b)))

def leafWitness' (p : Rep) : LeafCert :=
  let odd := (List.finRange 6).filter (fun c => (p.cols c).len % 2 == 1)
  let ks := (allowedRanks p.pos).filter (fun k => !rankBeq k (fun c => (p.pos.col c).top + 1))
  automaticCharts' (.pool (pairingPool' 3 odd)) (ks.length + 1) ks

/-- `p` is a PairLeaf over its whole official cone -/
def leafB (p : Pos) : Bool :=
  samePosB (repOfPos p).pos p && leafCheck (repOfPos p) (leafWitness' (repOfPos p))

theorem leafB_spec {p : Pos} (sp : ∀ c, Stack (p.col c)) (h : leafB p = true) :
    ∀ q, Cone p q → ∃ M : CrossPairing (posToBoard6 q), PairLeafProp q.h (posToBoard6 q) M := by
  simp only [leafB, Bool.and_eq_true] at h
  obtain ⟨same, lc⟩ := h
  have e := samePosB_spec (Complete.board6ToPos_stacks _ _) sp same
  intro q path
  rw [← e] at path
  exact leafCheck_sound lc path

/-- the zero-fill leaf shape: inside the inserted band of a passed column (lower band mark of row `r + 2`),
    `canonZero` elsewhere -/
def zeroX (J : Nat) (Q : Pos) (cs : CutState) : Rank := fun c =>
  match cs c with
  | none => (Q.col c).top + 1
  | some (r, p0, p1) => if (Q.col c).top = r + 1 then (Q.col c).top + 1
      else lowMark (imgAxis (Q.col c) r p0 p1 J) (r + 2)

def zeroChainB (J : Nat) (Q : Pos) (cs : CutState) : Bool :=
  allowedCheck (img J Q cs zeroFill) (zeroX J Q cs)

theorem zeroChainB_spec {J : Nat} {Q : Pos} {cs : CutState} (h : zeroChainB J Q cs = true) :
    ZeroChainOK J Q cs := by
  refine ⟨zeroX J Q cs, allowedCheck_spec.mp h, fun c => ?_⟩
  cases hc : cs c with
  | none => left; simp only [zeroX, canonZero, hc]
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    by_cases top : (Q.col c).top = r + 1
    · left; simp only [zeroX, canonZero, hc, top, ↓reduceIte]
    · right
      refine ⟨r, p0, p1, rfl, top, ?_, ?_⟩
      · simp only [zeroX, hc, top, ↓reduceIte]; exact lowMark_le _ _
      · intro y h1 h2
        simp only [zeroX, hc, top, ↓reduceIte] at h1
        exact lowMark_periodic _ _ y h1 h2

/-- no parked column with an odd cut (then `oddOK` is vacuous) -/
def evenParkB (Q : Pos) (cs : CutState) : Bool :=
  allCols fun c => match cs c with
  | none => true
  | some (r, _, _) => !decide ((Q.col c).top = r + 1) || decide (r % 2 = 0)

theorem evenParkB_oddPart {Q : Pos} {cs : CutState} (h : evenParkB Q cs = true) (m : Col → Nat) (c : Col) :
    oddPart Q cs m c = 0 := by
  have := allCols_iff.mp h c
  unfold oddPart
  cases hc : cs c with
  | none => rfl
  | some t =>
    obtain ⟨r, p0, p1⟩ := t
    rw [hc] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
    simp only
    rw [if_neg (by omega)]

/-! ### Single-board PairLeaf (levels below `J`)

Levels `j < J` of a leaf need PairLeaf of the one board `img j Q cs zeroFill` only (`cert_levels2` uses the base
point of the cone and nothing else).  The check below is a copy of Layer 0's public single-board checker
`AllEven.pairLeafOK6` (FiniteCertChecker) and of its private helpers, stated for a `Board6` and without the liveness
part; the soundness proof is Layer 0's proof of `pairLeafOK6_sound`, stopped at `PairLeafProp`. -/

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

def fourBelow' (H : Nat) (P : Col → Nat → Prop) [∀ c y, Decidable (P c y)] : Bool :=
  Encoding.lines.xs.any fun a => decide (∃ y : Fin H, ∀ i, P (a.col i) (y.val + a.dy i))

theorem fourBelow'_sound {H : Nat} {P : Col → Nat → Prop} [∀ c y, Decidable (P c y)]
    (h : fourBelow' H P = true) : hasFourProp P := by
  simp only [fourBelow', List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, _, y, cells⟩ := h
  exact (Encoding.four_iff _).mpr ⟨y, a, cells⟩

def pairWindowOK' (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) (w : Window4) : Bool :=
  decide ((∀ i, candB H b o (w.col i) (w.row i)) →
    (∃ i, b.ht (w.col i) ≤ w.row i) ∧
    ∀ last, ValidGravityLast b w last → fourBelow' H (forcedWhite H b M o w last) = true)

def pairOrientOK' (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) : Bool :=
  if ValidOrient b M o then
    fourBelow' H (Wfull H b o) && Encoding.lines.xs.all fun a =>
      decide (∀ r : Fin (H + 1), pairWindowOK' H b M o (a.win r) = true)
  else true

def oddOrient' (b : Board6) (o : Col → Bool) (c : Col) : Bool :=
  if b.ht c % 2 = 1 then o c else false

theorem oddOrient'_cells (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) :
    Wfull H b (oddOrient' b o) = Wfull H b o ∧ candB H b (oddOrient' b o) = candB H b o ∧
    ∀ w i, forcedWhite H b M (oddOrient' b o) w i = forcedWhite H b M o w i := by
  refine ⟨?_, ?_, fun w i => ?_⟩ <;> funext c y <;> by_cases h : b.ht c % 2 = 1
  all_goals simp_all only [Wfull, candB, forcedWhite, isCrossCell, oddOrient', ite_true, ite_false,
    false_and, true_and, or_false]

/-- PairLeaf of the single board `b` at height `H` with the matching `m` (copy of `pairLeafOK6` without `Live6`) -/
def pointLeafB (H : Nat) (b : Board6) (m : Col → Col) : Bool :=
  decide (H % 2 = 0 ∧ ∀ c, b.ht c ≤ H) &&
    if legal : Encoding.legalMap b m then
      let M : CrossPairing b := ⟨m, legal.1, legal.2.1, legal.2.2⟩
      (Encoding.tables Encoding.bits 6).xs.all fun o =>
        if ∀ c, b.ht c % 2 ≠ 1 → o c = false then pairOrientOK' H b M o else true
    else false

theorem pointLeafB_sound {H : Nat} {b : Board6} {m : Col → Col}
    (h : pointLeafB H b m = true) : ∃ M : CrossPairing b, PairLeafProp H b M := by
  simp only [pointLeafB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨even, cap⟩, check⟩ := h
  split at check
  next legal =>
    let M : CrossPairing b := ⟨m, legal.1, legal.2.1, legal.2.2⟩
    refine ⟨M, even, cap, ?_⟩
    intro o valid
    let o' := oddOrient' b o
    have norm : ∀ c, b.ht c % 2 ≠ 1 → o' c = false := fun c h =>
      ite_eq_right (show b.ht c % 2 ≠ 1 from h)
    have valid' : ValidOrient b M o' := by
      intro c hc
      simpa only [o', oddOrient', ite_eq_left hc, ite_eq_left (M.partner_odd c hc)] using valid c hc
    have ok : pairOrientOK' H b M o' = true := by
      simpa only [ite_eq_left norm] using List.all_eq_true.mp check o' ((Encoding.tables Encoding.bits 6).mem o')
    simp only [pairOrientOK', ite_eq_left valid', Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨we, be, fe⟩ := oddOrient'_cells H b M o
    refine ⟨we ▸ fourBelow'_sound ok.1, ?_⟩
    intro w cand
    obtain ⟨a, r, rfl⟩ := Encoding.covers_window w
    have cell := cand 0
    have bound : r ≤ H := by
      have cap0 : b.ht (a.col 0) ≤ H := cap _
      simp only [Encoding.win_col, Encoding.win_row, candB, isBlackStone, isLowerVert, isCrossCell] at cell
      rcases cell with ⟨lt, _⟩ | ⟨_, lt, _⟩ | ⟨⟨_, eq⟩, _⟩ <;> omega
    have window := ok.2 a (Encoding.lines.mem a) ⟨r, by omega⟩
    obtain ⟨gap, last⟩ := (of_decide_eq_true (show pairWindowOK' H b M o' (a.win r) = true from window))
      (fun i => be.symm ▸ cand i)
    exact ⟨gap, fun i gravity => fe _ i ▸ fourBelow'_sound (last i gravity)⟩
  next => contradiction

/-- PairLeaf of the single board of `p`, trying every matching of its odd columns (the pool of `leafWitness'`) -/
def pointB (p : Pos) : Bool :=
  let b := posToBoard6 p
  (pairingPool' 3 ((List.finRange 6).filter (fun c => b.ht c % 2 == 1))).any (pointLeafB p.h b)

theorem pointB_spec {p : Pos} (h : pointB p = true) :
    ∃ M : CrossPairing (posToBoard6 p), PairLeafProp p.h (posToBoard6 p) M := by
  obtain ⟨m, _, ok⟩ := List.any_eq_true.mp h
  exact pointLeafB_sound ok

/-! ### Fast whole-cone PairLeaf: Layer 0's forced-window criterion

`ForcedWindowCone.check p m` ("one matching on all multiplicities of the original allowed ranks", Layer 0) with
its public theorem `ForcedWindowCone.sound` gives PairLeaf on the whole cone without enumerating chart boxes.
Measured 2026-11-30 on the level-`J` leaf images of L478/L488/L509 (J = 5) and L183 (J = 3): it accepts every
sampled leaf at every level, at about 1 ms per image, against up to 2.7 s for the chart witness of `leafB`. -/

/-- whole-cone PairLeaf of `p` through `ForcedWindowCone.findMatching?` / `check` -/
def fwcB (p : Pos) : Bool :=
  let r := repOfPos p
  samePosB r.pos p && match ForcedWindowCone.findMatching? r with
    | some m => ForcedWindowCone.check r m
    | none => false

theorem fwcB_spec {p : Pos} (sp : ∀ c, Stack (p.col c)) (h : fwcB p = true) :
    ∀ q, Cone p q → ∃ M : CrossPairing (posToBoard6 q), PairLeafProp q.h (posToBoard6 q) M := by
  simp only [fwcB, Bool.and_eq_true] at h
  obtain ⟨same, ok⟩ := h
  have e := samePosB_spec (Complete.board6ToPos_stacks _ _) sp same
  intro q path
  rw [← e] at path
  split at ok
  · obtain ⟨M, _, pl⟩ := ForcedWindowCone.sound ok path
    exact ⟨M, pl⟩
  · contradiction

/-- whole-cone PairLeaf: forced-window criterion first, chart witness (`leafB`) as the fallback -/
def coneB (p : Pos) : Bool := fwcB p || leafB p

theorem coneB_spec {p : Pos} (sp : ∀ c, Stack (p.col c)) (h : coneB p = true) :
    ∀ q, Cone p q → ∃ M : CrossPairing (posToBoard6 q), PairLeafProp q.h (posToBoard6 q) M := by
  simp only [coneB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact fwcB_spec sp h
  · exact leafB_spec sp h

/-- PairLeaf of the board of `p` (levels below `J`): forced-window cone, then the single board, then the chart
    witness -/
def lowB (p : Pos) : Bool := fwcB p || pointB p || leafB p

theorem lowB_spec {p : Pos} (sp : ∀ c, Stack (p.col c)) (h : lowB p = true) :
    ∃ M : CrossPairing (posToBoard6 p), PairLeafProp p.h (posToBoard6 p) M := by
  simp only [lowB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact fwcB_spec sp h _ (.base _)
  · exact pointB_spec h
  · exact leafB_spec sp h _ (.base _)

/-- level conditions of a leaf entry: no Black four and the completion chain (K1a, also required for leaves),
    PairLeaf of the board at levels `0 … J-1`, full-cone PairLeaf at level `J`, zero-fill chain, no odd parked cut -/
def leafKB (k : Cert) (J : Nat) (n : Entry) : Bool :=
  let Q := wordsPos k.H n.words
  noBlackB 0 J Q n.cuts && chainB J Q n.cuts &&
  (List.range J).all (fun j => lowB (img j Q n.cuts zeroFill)) && coneB (img J Q n.cuts zeroFill) &&
  zeroChainB J Q n.cuts && evenParkB Q n.cuts

/-- second version: leaves allowed (PairLeaf leaves), still no FREEZE answers -/
def certB2 (k : Cert) (J : Nat) : Bool :=
  closedB k && decide (k.H % 2 = 0) && k.entries.toList.all fun n =>
    (if n.leaf then leafKB k J n else entryKB k 0 J n) && allCols fun c => !decide (n.reply c = some .freeze)

theorem certB2_parts {k : Cert} {J : Nat} (h : certB2 k J = true) :
    closedB k = true ∧ k.H % 2 = 0 ∧ ∀ n ∈ k.entries.toList,
      (n.leaf = true → leafKB k J n = true) ∧ (n.leaf = false → entryKB k 0 J n = true) ∧
      ∀ c, n.reply c ≠ some .freeze := by
  simp only [certB2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨cb, he⟩, ents⟩ := h
  refine ⟨cb, he, fun n mem => ?_⟩
  have := List.all_eq_true.mp ents n mem
  simp only [Bool.and_eq_true] at this
  obtain ⟨kb, fz⟩ := this
  refine ⟨fun lf => by rw [if_pos lf] at kb; exact kb, fun lf => by rw [if_neg (by simp [lf])] at kb; exact kb,
    fun c => ?_⟩
  have := allCols_iff.mp fz c
  simpa using this

theorem leafKB_parts {k : Cert} {J : Nat} {n : Entry} (h : leafKB k J n = true) :
    noBlackB 0 J (wordsPos k.H n.words) n.cuts = true ∧ chainB J (wordsPos k.H n.words) n.cuts = true ∧
    (∀ j, j < J → lowB (img j (wordsPos k.H n.words) n.cuts zeroFill) = true) ∧
    coneB (img J (wordsPos k.H n.words) n.cuts zeroFill) = true ∧
    zeroChainB J (wordsPos k.H n.words) n.cuts = true ∧ evenParkB (wordsPos k.H n.words) n.cuts = true := by
  simp only [leafKB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨nb, ch⟩, low⟩, cone⟩, zc⟩, ev⟩ := h
  exact ⟨nb, ch, fun j hj => List.all_eq_true.mp low j (List.mem_range.mpr hj), cone, zc, ev⟩

/-- **Every level of every node of a checked certificate with PairLeaf leaves is won by White.** -/
theorem cert_levels2 {k : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB2 k J = true) :
    ∀ j Q cs m, k.BN Q cs → FillOK j Q cs m → WWin false (img j Q cs m) := by
  obtain ⟨cb, heven, ents⟩ := certB2_parts ok
  have cl := closed_of_check cb
  have K1 : ∀ Q cs, k.BN Q cs ∨ k.LF Q cs →
      (∀ j, j ≤ J → ¬ Four (img j Q cs (fullFill j)) false) ∧ ChainOK J Q cs := by
    rintro Q cs (⟨n, mem, lf, rfl, rfl⟩ | ⟨n, mem, lf, rfl, rfl⟩)
    · obtain ⟨nb, ch, _⟩ := entryKB_parts ((ents n mem).2.1 lf)
      exact ⟨fun j hj => noBlackB_spec nb j (Nat.zero_le _) hj, chainB_spec ch⟩
    · obtain ⟨nb, ch, _⟩ := leafKB_parts ((ents n mem).1 lf)
      exact ⟨fun j hj => noBlackB_spec nb j (Nat.zero_le _) hj, chainB_spec ch⟩
  have KW : ∀ Q cs c, k.BN Q cs → Free Q c →
      (∀ j, j ≤ J → ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false) ∧
      ChainOK J (play Q c false) (afterMove cs (play Q c false) c) := by
    rintro Q cs c ⟨n, mem, lf, rfl, rfl⟩ hc
    obtain ⟨_, _, ed⟩ := entryKB_parts ((ents n mem).2.1 lf)
    obtain ⟨nb1, ch1, _⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact ⟨fun j hj => noBlackB_spec nb1 j (Nat.zero_le _) hj, chainB_spec ch1⟩
  have KB : ∀ Q cs c e, k.BN Q cs → Free Q c → k.rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      ∃ (wc : Slot → Col) (off : Slot → Nat) (base : Nat), Pattern wc off ∧ 0 < base ∧
        (∀ i, base + off i ≤ (play (play Q c false) e true).h ∧
          ((play (play Q c false) e true).col (wc i)).read (base + off i) = .stone true) ∧
        ((∀ i, Keep0 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i)) ∨
         (∀ i, Keep2 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i))) := by
    intro Q cs c e bn hc hrep four
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hrep
    have hre := replyCol_some hrep
    obtain ⟨_, _, ed⟩ := entryKB_parts ((ents n mem).2.1 lf)
    obtain ⟨_, _, win⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, wordsPos_play] at four ⊢
    rw [afterMove_words, afterMove_words]
    exact windowB_spec (win e hre four)
  -- leaf facts
  have LEAF : ∀ Q cs, k.LF Q cs → Good Q cs ∧ Q.h % 2 = 0 ∧
      (∀ j, j < J → ∃ M : CrossPairing (posToBoard6 (img j Q cs zeroFill)),
        PairLeafProp (img j Q cs zeroFill).h (posToBoard6 (img j Q cs zeroFill)) M) ∧
      (∀ r, Cone (img J Q cs zeroFill) r → ∃ M : CrossPairing (posToBoard6 r), PairLeafProp r.h (posToBoard6 r) M) ∧
      ZeroChainOK J Q cs ∧ (∀ m c, oddPart Q cs m c = 0) := by
    intro Q cs lfp
    have g := cl.good Q cs (.inr lfp)
    obtain ⟨n, mem, lf, rfl, rfl⟩ := lfp
    obtain ⟨_, _, low, cone, zc, ev⟩ := leafKB_parts ((ents n mem).1 lf)
    exact ⟨g, heven, fun j hj => lowB_spec (img_stack g) (low j hj),
      coneB_spec (img_stack g) cone, zeroChainB_spec zc, evenParkB_oddPart ev⟩
  intro j
  cases j with
  | zero =>
    intro Q cs m bn f
    apply transfer_sound_gen cl
    · right
      intro Q cs c bn hc hnone
      obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
      rw [hr c] at hnone
      have he := (entryOK_parts (List.all_eq_true.mp cb n mem)).2.2 lf c
      unfold edgeOK at he
      rw [if_pos (wordsPos_free.mp hc)] at he
      have nf := (ents n mem).2.2 c
      cases hrc : n.reply c with
      | none => rw [hrc] at he; contradiction
      | some r =>
        cases r with
        | move e => rw [hrc] at hnone; simp [replyCol] at hnone
        | freeze => exact nf hrc
    · intro Q cs h; exact (K1 Q cs h).1 0 (Nat.zero_le _)
    · intro Q cs c bn hc; exact (KW Q cs c bn hc).1 0 (Nat.zero_le _)
    · intro Q cs c e m bn hc hrep four f
      rw [img_zero_of_fill f]; exact four
    · intro Q cs m lf f live
      obtain ⟨g, ev, low, _, _, _⟩ := LEAF Q cs lf
      rw [img_zero_of_fill f] at live ⊢
      have pl := low 0 (by omega)
      rw [img_level_zero Q cs zeroFill (fun _ _ => rfl)] at pl
      exact Complete.pairleaf_implies_wwin live ev g.stack pl
    · exact .inl bn
    · exact f
  | succ i =>
    intro Q cs m bn f
    apply transfer_all hJ cl
    · intro Q cs lf; exact (LEAF Q cs lf).2.1
    · intro Q cs h; exact ⟨fun j _ hj => (K1 Q cs h).1 j hj, (K1 Q cs h).2⟩
    · intro Q cs c bn hc; exact ⟨fun j _ hj => (KW Q cs c bn hc).1 j hj, (KW Q cs c bn hc).2⟩
    · exact KB
    · intro Q cs lf j _ hj; exact (LEAF Q cs lf).2.2.1 j hj
    · intro Q cs lf; exact (LEAF Q cs lf).2.2.2.2.1
    · intro Q cs lf; exact (LEAF Q cs lf).2.2.2.1
    · intro Q cs lf j _ m0 _ idem pos
      obtain ⟨c, _, hp⟩ := pos
      have z := (LEAF Q cs lf).2.2.2.2.2 m0 c
      rw [idem] at z
      omega
    · exact Nat.succ_pos i
    · exact .inl bn
    · exact f

/-- **Main theorem, second version** (PairLeaf leaves allowed). -/
theorem cert_cone_win2 {k : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB2 k J = true)
    {root : Entry} (mem : root ∈ k.entries.toList) (rl : root.leaf = false) (ro : rootB k.H root = true) :
    ∀ r, Cone (wordsPos k.H root.words) r → WWin false r := by
  obtain ⟨a, huniq, rok⟩ := rootB_spec ro
  have bn : k.BN (wordsPos k.H root.words) root.cuts := ⟨root, mem, rl, rfl, rfl⟩
  have fill : ∀ j, FillOK j (wordsPos k.H root.words) root.cuts zeroFill :=
    fun j => ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  apply leaf_cone_win (wordsPos_stack k.H root.words) huniq rok
  · have := cert_levels2 hJ ok 0 _ _ zeroFill bn (fill 0)
    rwa [img_level_zero _ _ zeroFill (fun _ _ => rfl)] at this
  · intro i _; exact cert_levels2 hJ ok i _ _ zeroFill bn (fill i)

/-! ## Third version: FREEZE answers

`transfer_all` (every level `j ≥ 1`) accepts FREEZE answers; only level `0` needs a certificate without FREEZE
(`transfer_sound_gen`).  The third version therefore checks the levels `j ≥ 1` of a certificate that may answer FREEZE
(`certB3`, `cert_levels3`) and takes level `0`, the base height of the root, from a separate fixed-height certificate
(`certB0`, `cert_base`; in practice the `direct_cut_fh` base proof, exported without cuts by `theory/base2lean.py`). -/

/-- third version: PairLeaf leaves and FREEZE answers allowed (levels `j ≥ 1` only) -/
def certB3 (k : Cert) (J : Nat) : Bool :=
  closedB k && decide (k.H % 2 = 0) && k.entries.toList.all fun n =>
    if n.leaf then leafKB k J n else entryKB k 0 J n

theorem certB3_parts {k : Cert} {J : Nat} (h : certB3 k J = true) :
    closedB k = true ∧ k.H % 2 = 0 ∧ ∀ n ∈ k.entries.toList,
      (n.leaf = true → leafKB k J n = true) ∧ (n.leaf = false → entryKB k 0 J n = true) := by
  simp only [certB3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨cb, he⟩, ents⟩ := h
  refine ⟨cb, he, fun n mem => ?_⟩
  have kb := List.all_eq_true.mp ents n mem
  exact ⟨fun lf => by rw [if_pos lf] at kb; exact kb, fun lf => by rw [if_neg (by simp [lf])] at kb; exact kb⟩

/-- **Every level `j ≥ 1` of every node of a checked certificate (PairLeaf leaves, FREEZE answers) is won by White.** -/
theorem cert_levels3 {k : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB3 k J = true) :
    ∀ j, 0 < j → ∀ Q cs m, k.BN Q cs → FillOK j Q cs m → WWin false (img j Q cs m) := by
  obtain ⟨cb, heven, ents⟩ := certB3_parts ok
  have cl := closed_of_check cb
  have K1 : ∀ Q cs, k.BN Q cs ∨ k.LF Q cs →
      (∀ j, j ≤ J → ¬ Four (img j Q cs (fullFill j)) false) ∧ ChainOK J Q cs := by
    rintro Q cs (⟨n, mem, lf, rfl, rfl⟩ | ⟨n, mem, lf, rfl, rfl⟩)
    · obtain ⟨nb, ch, _⟩ := entryKB_parts ((ents n mem).2 lf)
      exact ⟨fun j hj => noBlackB_spec nb j (Nat.zero_le _) hj, chainB_spec ch⟩
    · obtain ⟨nb, ch, _⟩ := leafKB_parts ((ents n mem).1 lf)
      exact ⟨fun j hj => noBlackB_spec nb j (Nat.zero_le _) hj, chainB_spec ch⟩
  have KW : ∀ Q cs c, k.BN Q cs → Free Q c →
      (∀ j, j ≤ J → ¬ Four (img j (play Q c false) (afterMove cs (play Q c false) c) (fullFill j)) false) ∧
      ChainOK J (play Q c false) (afterMove cs (play Q c false) c) := by
    rintro Q cs c ⟨n, mem, lf, rfl, rfl⟩ hc
    obtain ⟨_, _, ed⟩ := entryKB_parts ((ents n mem).2 lf)
    obtain ⟨nb1, ch1, _⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact ⟨fun j hj => noBlackB_spec nb1 j (Nat.zero_le _) hj, chainB_spec ch1⟩
  have KB : ∀ Q cs c e, k.BN Q cs → Free Q c → k.rep Q cs c = some e →
      Four (play (play Q c false) e true) true →
      ∃ (wc : Slot → Col) (off : Slot → Nat) (base : Nat), Pattern wc off ∧ 0 < base ∧
        (∀ i, base + off i ≤ (play (play Q c false) e true).h ∧
          ((play (play Q c false) e true).col (wc i)).read (base + off i) = .stone true) ∧
        ((∀ i, Keep0 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i)) ∨
         (∀ i, Keep2 (play (play Q c false) e true)
            (afterMove (afterMove cs (play Q c false) c) (play (play Q c false) e true) e) (wc i) (base + off i))) := by
    intro Q cs c e bn hc hrep four
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hrep
    have hre := replyCol_some hrep
    obtain ⟨_, _, ed⟩ := entryKB_parts ((ents n mem).2 lf)
    obtain ⟨_, _, win⟩ := ed c (wordsPos_free.mp hc)
    rw [wordsPos_play, wordsPos_play] at four ⊢
    rw [afterMove_words, afterMove_words]
    exact windowB_spec (win e hre four)
  have LEAF : ∀ Q cs, k.LF Q cs → Good Q cs ∧ Q.h % 2 = 0 ∧
      (∀ j, j < J → ∃ M : CrossPairing (posToBoard6 (img j Q cs zeroFill)),
        PairLeafProp (img j Q cs zeroFill).h (posToBoard6 (img j Q cs zeroFill)) M) ∧
      (∀ r, Cone (img J Q cs zeroFill) r → ∃ M : CrossPairing (posToBoard6 r), PairLeafProp r.h (posToBoard6 r) M) ∧
      ZeroChainOK J Q cs ∧ (∀ m c, oddPart Q cs m c = 0) := by
    intro Q cs lfp
    have g := cl.good Q cs (.inr lfp)
    obtain ⟨n, mem, lf, rfl, rfl⟩ := lfp
    obtain ⟨_, _, low, cone, zc, ev⟩ := leafKB_parts ((ents n mem).1 lf)
    exact ⟨g, heven, fun j hj => lowB_spec (img_stack g) (low j hj),
      coneB_spec (img_stack g) cone, zeroChainB_spec zc, evenParkB_oddPart ev⟩
  intro j hj Q cs m bn f
  apply transfer_all hJ cl
  · intro Q cs lf; exact (LEAF Q cs lf).2.1
  · intro Q cs h; exact ⟨fun j _ hj => (K1 Q cs h).1 j hj, (K1 Q cs h).2⟩
  · intro Q cs c bn hc; exact ⟨fun j _ hj => (KW Q cs c bn hc).1 j hj, (KW Q cs c bn hc).2⟩
  · exact KB
  · intro Q cs lf j _ hj; exact (LEAF Q cs lf).2.2.1 j hj
  · intro Q cs lf; exact (LEAF Q cs lf).2.2.2.2.1
  · intro Q cs lf; exact (LEAF Q cs lf).2.2.2.1
  · intro Q cs lf j _ m0 _ idem pos
    obtain ⟨c, _, hp⟩ := pos
    have z := (LEAF Q cs lf).2.2.2.2.2 m0 c
    rw [idem] at z
    omega
  · exact hj
  · exact .inl bn
  · exact f

/-- level-0 conditions of an entry of a fixed-height certificate (base proof): no Black four before and after Black's
    moves, PairLeaf of the board at a leaf, no FREEZE answer -/
def entry0B (k : Cert) (n : Entry) : Bool :=
  noBlackB 0 0 (wordsPos k.H n.words) n.cuts &&
  (if n.leaf then lowB (img 0 (wordsPos k.H n.words) n.cuts zeroFill) else
    allCols fun c => if (n.words c).length < k.H then
      noBlackB 0 0 (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c)
    else true) &&
  allCols fun c => !decide (n.reply c = some .freeze)

theorem entry0B_parts {k : Cert} {n : Entry} (h : entry0B k n = true) :
    noBlackB 0 0 (wordsPos k.H n.words) n.cuts = true ∧
    (n.leaf = true → lowB (img 0 (wordsPos k.H n.words) n.cuts zeroFill) = true) ∧
    (n.leaf = false → ∀ c, (n.words c).length < k.H →
      noBlackB 0 0 (wordsPos k.H (push n.words c false)) (afterMoveW k.H n.cuts (push n.words c false) c) = true) ∧
    ∀ c, n.reply c ≠ some .freeze := by
  simp only [entry0B, Bool.and_eq_true] at h
  obtain ⟨⟨nb, mid⟩, fz⟩ := h
  refine ⟨nb, fun lf => ?_, fun lf c hc => ?_, fun c => ?_⟩
  · rw [if_pos lf] at mid; exact mid
  · rw [if_neg (by simp [lf])] at mid
    have := allCols_iff.mp mid c
    rw [if_pos hc] at this
    exact this
  · have := allCols_iff.mp fz c
    simpa using this

/-- fixed-height certificate (the base proof of a root) -/
def certB0 (k : Cert) : Bool :=
  closedB k && decide (k.H % 2 = 0) && k.entries.toList.all (entry0B k)

/-- **A checked fixed-height certificate proves every one of its nodes at its own height.** -/
theorem cert_base {k : Cert} (ok : certB0 k = true) : ∀ Q cs, k.BN Q cs → WWin false Q := by
  simp only [certB0, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨cb, heven⟩, ents⟩ := ok
  have cl := closed_of_check cb
  have E : ∀ n ∈ k.entries.toList, _ := fun n mem => entry0B_parts (List.all_eq_true.mp ents n mem)
  intro Q cs bn
  have f0 : FillOK 0 Q cs zeroFill := ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  suffices h : WWin false (img 0 Q cs zeroFill) by rwa [img_zero_of_fill f0] at h
  apply transfer_sound_gen cl
  · right
    intro Q cs c bn hc hnone
    obtain ⟨n, mem, lf, rfl, rfl, hr⟩ := Cert.rep_spec bn
    rw [hr c] at hnone
    have he := (entryOK_parts (List.all_eq_true.mp cb n mem)).2.2 lf c
    unfold edgeOK at he
    rw [if_pos (wordsPos_free.mp hc)] at he
    have nf := (E n mem).2.2.2 c
    cases hrc : n.reply c with
    | none => rw [hrc] at he; contradiction
    | some r =>
      cases r with
      | move e => rw [hrc] at hnone; simp [replyCol] at hnone
      | freeze => exact nf hrc
  · rintro Q cs (⟨n, mem, lf, rfl, rfl⟩ | ⟨n, mem, lf, rfl, rfl⟩)
    · exact noBlackB_spec (E n mem).1 0 (Nat.le_refl 0) (Nat.le_refl 0)
    · exact noBlackB_spec (E n mem).1 0 (Nat.le_refl 0) (Nat.le_refl 0)
  · rintro Q cs c ⟨n, mem, lf, rfl, rfl⟩ hc
    have nb1 := (E n mem).2.2.1 lf c (wordsPos_free.mp hc)
    rw [wordsPos_play, afterMove_words]
    exact noBlackB_spec nb1 0 (Nat.le_refl 0) (Nat.le_refl 0)
  · intro Q cs c e m bn hc hrep four f
    rw [img_zero_of_fill f]; exact four
  · intro Q cs m lfp f live
    have g := cl.good Q cs (.inr lfp)
    obtain ⟨n, mem, lf, rfl, rfl⟩ := lfp
    have pl := lowB_spec (img_stack g) ((E n mem).2.1 lf)
    rw [img_level_zero (wordsPos k.H n.words) n.cuts zeroFill (fun _ _ => rfl)] at pl
    rw [img_zero_of_fill f] at live ⊢
    exact Complete.pairleaf_implies_wwin live heven g.stack pl
  · exact .inl bn
  · exact f0

/-- **Main theorem, third version** (PairLeaf leaves and FREEZE answers allowed): the levels `j ≥ 1` come from the
    lazy certificate `k`, the base height of the root from the fixed-height certificate `k0` with the same root. -/
theorem cert_cone_win3 {k k0 : Cert} {J : Nat} (hJ : 1 ≤ J) (ok : certB3 k J = true)
    {root : Entry} (mem : root ∈ k.entries.toList) (rl : root.leaf = false) (ro : rootB k.H root = true)
    (ok0 : certB0 k0 = true) {root0 : Entry} (mem0 : root0 ∈ k0.entries.toList) (rl0 : root0.leaf = false)
    (same : samePosB (wordsPos k0.H root0.words) (wordsPos k.H root.words) = true) :
    ∀ r, Cone (wordsPos k.H root.words) r → WWin false r := by
  obtain ⟨a, huniq, rok⟩ := rootB_spec ro
  have bn : k.BN (wordsPos k.H root.words) root.cuts := ⟨root, mem, rl, rfl, rfl⟩
  have fill : ∀ j, FillOK j (wordsPos k.H root.words) root.cuts zeroFill :=
    fun j => ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  apply leaf_cone_win (wordsPos_stack k.H root.words) huniq rok
  · have e := samePosB_spec (wordsPos_stack k0.H root0.words) (wordsPos_stack k.H root.words) same
    rw [← e]
    exact cert_base ok0 _ _ ⟨root0, mem0, rl0, rfl, rfl⟩
  · intro i hi; exact cert_levels3 hJ ok i hi _ _ zeroFill bn (fill i)


end PairLeaf180.MidCut.Check

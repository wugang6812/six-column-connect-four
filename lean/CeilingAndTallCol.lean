import SpecSanity
import Lean.Elab.Tactic.Basic

/-! Finite, indexed strategy certificates for six-column Connect Four.
Column words are bottom first, with `false` for Black. All coordinate calculations
below use zero-based rows; an SW axis reads physical row `y + 1`. -/
namespace PairLeaf180.AllEven

open SW
open Encoding (Line)

abbrev Columns := Col → List Bool

private def axis (n : Nat) (f : Nat → Bool) : Axis :=
  ⟨n + 1, fun r => match r with
    | 0 => .floor
    | y + 1 => if y < n then .stone (f y) else .air⟩

private def color (w : List Bool) (y : Nat) := w[y]?.getD false

/-- Board6 stores a Black bit and uses the same zero-based list index. -/
def toBoard6 (_H : Nat) (s : Columns) : Board6 :=
  ⟨fun c => (s c).length, fun c y => decide (y < (s c).length) && !color (s c) y⟩

private def putWord (s : Columns) (c : Col) (x : Bool) : Columns :=
  fun e => if e = c then s e ++ [x] else s e

private theorem axis_agree {n : Nat} {f g : Nat → Bool}
    (h : ∀ y, y < n → f y = g y) : axis n f = axis n g := by
  refine Axis.ext rfl (funext fun r => ?_)
  cases r with
  | zero => rfl
  | succ y => by_cases lt : y < n <;> simp [axis, lt, h]

private theorem axis_put {n : Nat} {f g : Nat → Bool} {x : Bool}
    (old : ∀ y, y < n → f y = g y) (new : g n = x) :
    putAxis (axis n f) x = axis (n + 1) g := by
  refine Axis.ext rfl (funext fun r => ?_)
  cases r with
  | zero => simp [axis, putAxis]
  | succ y =>
    by_cases eq : y = n
    · subst y; simp [putAxis, axis, new]
    · by_cases lt : y < n
      · simp [axis, putAxis, eq, lt, Nat.lt_succ_of_lt lt, old y lt]
      · simp [axis, putAxis, eq, lt, show ¬ y < n + 1 by omega]

private theorem axis_cell {n y : Nat} {f : Nat → Bool} {x : Bool} :
    (axis n f).read (y + 1) = .stone x ↔ y < n ∧ f y = x := by
  by_cases lt : y < n <;> simp [axis, lt]

private theorem color_append {w : List Bool} {y : Nat} (lt : y < w.length) (x : Bool) :
    color (w ++ [x]) y = color w y := by
  simp [color, List.getElem?_append, lt]

private theorem color_last (w : List Bool) (x : Bool) : color (w ++ [x]) w.length = x := by
  simp [color]

private theorem line_pattern (a : Line) : Pattern a.col a.dy := by
  cases a with
  | v c => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
  | hz c => exact .inr ⟨fun _ => rfl, .inl fun _ => rfl⟩
  | up c => exact .inr ⟨fun _ => rfl, .inr (.inl fun _ => rfl)⟩
  | dn c => exact .inr ⟨fun _ => rfl, .inr (.inr fun _ => rfl)⟩

private def AtCell (p : Pos) (x : Bool) (c : Col) (y : Nat) :=
  y < p.h ∧ (p.col c).read (y + 1) = .stone x

private theorem four_lines (p : Pos) (x : Bool) :
    Four p x ↔ ∃ (a : Line) (r : Nat), ∀ i, AtCell p x (a.col i) (r + a.dy i) := by
  constructor
  · rintro ⟨cs, off, z, pat, hz, cells⟩
    have obtainLine : ∃ a : Line, cs = a.col ∧ off = a.dy := by
      rcases pat with ⟨cols, dy⟩ | ⟨cols, dy⟩
      · exact ⟨.v (cs 0), funext cols, funext dy⟩
      · have last := cols 3
        change (cs 3).val = (cs 0).val + 3 at last
        let c : Fin 3 := ⟨(cs 0).val, by have := (cs 3).isLt; omega⟩
        rcases dy with dy | dy | dy
        · exact ⟨.hz c, funext fun i => Fin.ext (cols i), funext dy⟩
        · exact ⟨.up c, funext fun i => Fin.ext (cols i), funext dy⟩
        · exact ⟨.dn c, funext fun i => Fin.ext (cols i), funext dy⟩
    obtain ⟨a, rfl, rfl⟩ := obtainLine
    refine ⟨a, z-1, fun i => ?_⟩
    obtain ⟨hi, read⟩ := cells i
    exact ⟨by omega, by rwa [show z-1 + a.dy i + 1 = z + a.dy i by omega]⟩
  · rintro ⟨a, r, cells⟩
    refine ⟨a.col, a.dy, r+1, line_pattern a, by omega, fun i => ?_⟩
    obtain ⟨hi, read⟩ := cells i
    exact ⟨by omega, by rwa [show r+1+a.dy i = r+a.dy i+1 by omega]⟩

private theorem other_before {p : Pos} {c : Col} {x : Bool}
    (win : Four (play p c (!x)) x) : Four p x := by
  obtain ⟨a,r,all⟩ := (four_lines ..).mp win
  apply (four_lines ..).mpr
  refine ⟨a,r,fun i => ?_⟩
  obtain ⟨cap, read⟩ := all i
  refine ⟨cap, ?_⟩
  by_cases col : a.col i = c
  · rw [col] at read ⊢
    simp only [play, ↓reduceIte, putAxis] at read
    split at read
    · cases x <;> contradiction
    · exact read
  · simpa [play, col] using read

/-! Each column has a high sentinel and one colour bit per stone. Six fixed
(K+1)-bit fields comprise one natural number. Decoding a valid board is a left
inverse, including for empty columns and leading Black stones. -/
private def wordBits : List Bool → Nat
  | [] => 1
  | x :: xs => 2 * wordBits xs + x.toNat

private def unword : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, v => if v ≤ 1 then [] else decide (v % 2 = 1) :: unword n (v / 2)

private theorem word_pos (xs : List Bool) : 0 < wordBits xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [wordBits]; omega

private theorem word_bound (xs : List Bool) : wordBits xs < 2 ^ (xs.length+1) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have b : x.toNat ≤ 1 := by cases x <;> decide
    simp only [wordBits, List.length_cons, Nat.pow_succ _ (xs.length+1)]
    omega

private theorem unword_bits {k : Nat} (xs : List Bool) (cap : xs.length ≤ k) :
    unword k (wordBits xs) = xs := by
  induction k generalizing xs with
  | zero => cases xs <;> simp_all [unword]
  | succ k ih =>
    cases xs with
    | nil => simp [wordBits, unword]
    | cons x xs =>
      have pos := word_pos xs
      have small : xs.length ≤ k := by simpa using cap
      cases x <;> simp [wordBits, unword, show ¬ 2 * wordBits xs ≤ 1 by omega,
        show ¬ 2 * wordBits xs + 1 ≤ 1 by omega, show (2 * wordBits xs + 1) / 2 = wordBits xs by omega, ih xs small]

private def packDigits (radix : Nat) : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + radix * packDigits radix n (fun i => f i.succ)

private def digit (radix v : Nat) : Nat → Nat
  | 0 => v % radix
  | i+1 => digit radix (v / radix) i

private theorem digit_pack {radix n : Nat} (pos : 0 < radix) (f : Fin n → Nat)
    (small : ∀ c, f c < radix) (c : Fin n) :
    digit radix (packDigits radix n f) c.val = f c := by
  induction n with
  | zero => exact c.elim0
  | succ n ih =>
    cases c using Fin.cases with
    | zero => simp [digit, packDigits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small 0)]
    | succ i =>
      simp only [Fin.val_succ, digit, packDigits, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (small 0), Nat.zero_add]
      exact ih _ (fun j => small j.succ) i

def ceilingKey (K : Nat) (s : Columns) : Nat :=
  packDigits (2 ^ (K+1)) 6 (fun c => wordBits (s c))

def decodeCeilingKey (K key : Nat) : Columns :=
  let cols := Vector.ofFn fun c : Col => unword K (digit (2 ^ (K+1)) key c.val)
  fun c => cols[c.val]

theorem decode_ceilingKey (K : Nat) (s : Columns) (cap : ∀ c, (s c).length ≤ K) :
    decodeCeilingKey K (ceilingKey K s) = s := by
  funext c
  simp only [decodeCeilingKey, Vector.getElem_ofFn, ceilingKey]
  rw [digit_pack (Nat.two_pow_pos _) _ (fun j => Nat.lt_of_lt_of_le (word_bound (s j))
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (cap j))))]
  exact unword_bits _ (cap c)

theorem ceilingKey_injective {K : Nat} {s t : Columns}
    (hs : ∀ c, (s c).length ≤ K) (ht : ∀ c, (t c).length ≤ K)
    (eq : ceilingKey K s = ceilingKey K t) : s = t :=
  (decode_ceilingKey K s hs).symm.trans ((congrArg (decodeCeilingKey K) eq).trans
    (decode_ceilingKey K t ht))

/-! Bounded quantification over all fifteen lines and all 64 orientations. -/
private def allCover (s : Encoding.Cover α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a, P a) :=
  decidable_of_iff (∀ a ∈ s.xs, P a) ⟨fun h a => h a (s.mem a), fun h a _ => h a⟩

private def anyCover (s : Encoding.Cover α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, P a) :=
  decidable_of_iff (∃ a ∈ s.xs, P a)
    ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨a,s.mem a,h⟩⟩

private local instance (P : Line → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  allCover Encoding.lines P
private local instance (P : Line → Prop) [DecidablePred P] : Decidable (∃ a, P a) :=
  anyCover Encoding.lines P
private local instance (P : (Col → Bool) → Prop) [DecidablePred P] :
    Decidable (∀ o, P o) := allCover (Encoding.tables Encoding.bits 6) P

private abbrev WinBelow (H : Nat) (P : Col → Nat → Prop) :=
  ∃ r : Fin H, ∃ a : Line, ∀ i, r.val + a.dy i < H ∧ P (a.col i) (r.val + a.dy i)

private theorem below_four {H P} (h : WinBelow H P) : hasFourProp P := by
  obtain ⟨r,a,cells⟩ := h
  exact (Encoding.four_iff P).mpr ⟨r.val,a,fun i => (cells i).2⟩

private abbrev MapOK (b : Board6) (p : Col → Col) := Encoding.legalMap b p
private local instance (b : Board6) (p : Col → Col) : Decidable (MapOK b p) := by
  unfold MapOK Encoding.legalMap; infer_instance

private def matching {b : Board6} {p : Col → Col} (h : MapOK b p) : CrossPairing b :=
  ⟨p,h.1,h.2.1,h.2.2⟩

private abbrev LeafOrientation (H : Nat) (b : Board6) (M : CrossPairing b) (o : Col → Bool) :=
  WinBelow H (Wfull H b o) ∧
    ∀ (r : Fin H) (a : Line),
      (∀ i, candB H b o (a.col i) (r.val + a.dy i)) →
      (∃ i, b.ht (a.col i) ≤ r.val + a.dy i) ∧
      ∀ last, ValidGravityLast b (a.win r.val) last →
        WinBelow H (forcedWhite H b M o (a.win r.val) last)

private abbrev FinitePL (H : Nat) (b : Board6) (M : CrossPairing b) : Prop :=
  H % 2 = 0 ∧ (∀ c, b.ht c ≤ H) ∧ ∀ o, ValidOrient b M o → LeafOrientation H b M o

/-- Orientation bits only affect cross cells, which lie on odd-height columns. -/
private def oddOrientation (b : Board6) (o : Col → Bool) (c : Col) :=
  if b.ht c % 2 = 1 then o c else false

private theorem leafOrientation_odd (H b M o) :
    LeafOrientation H b M (oddOrientation b o) ↔ LeafOrientation H b M o := by
  have white : Wfull H b (oddOrientation b o) = Wfull H b o := by
    funext c y
    by_cases h : b.ht c % 2 = 1 <;> simp [Wfull, oddOrientation, isCrossCell, h]
  have black : candB H b (oddOrientation b o) = candB H b o := by
    funext c y
    by_cases h : b.ht c % 2 = 1 <;> simp [candB, oddOrientation, isCrossCell, h]
  have forced (w i) : forcedWhite H b M (oddOrientation b o) w i = forcedWhite H b M o w i := by
    funext c y
    by_cases h : b.ht c % 2 = 1 <;> simp [forcedWhite, oddOrientation, isCrossCell, h]
  simp only [LeafOrientation, white, black, forced]

private theorem finitePL_odd (H : Nat) (b : Board6) (M : CrossPairing b) :
    (H % 2 = 0 ∧ (∀ c, b.ht c ≤ H) ∧ ∀ o, (∀ c, b.ht c % 2 ≠ 1 → o c = false) →
      ValidOrient b M o → LeafOrientation H b M o) ↔ FinitePL H b M := by
  constructor
  · rintro ⟨even,cap,check⟩
    refine ⟨even,cap,fun o valid => (leafOrientation_odd H b M o).mp (check _ ?_ ?_)⟩
    · intro c h; simp [oddOrientation, h]
    · intro c h
      simpa only [oddOrientation, ite_eq_left h, ite_eq_left (M.partner_odd c h)] using valid c h
  · rintro ⟨even,cap,check⟩; exact ⟨even,cap,fun o _ => check o⟩

/-- Pack each column once for a bounded window search. Shifting and intersecting
four columns tests all base rows of a line together. -/
private def cellBits (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => let low := cellBits p n; if p n then low ||| 2^n else low

private theorem cellBits_test (p : Nat → Bool) (n y : Nat) :
    (cellBits p n).testBit y = (decide (y < n) && p y) := by
  induction n with
  | zero => simp [cellBits]
  | succ n ih =>
    by_cases eq : n = y
    · subst n; cases h : p y <;> simp [cellBits, h, Nat.testBit_or, ih]
    · have lt : y < n + 1 ↔ y < n := by omega
      cases h : p n <;> simp [cellBits, h, eq, Nat.testBit_or, ih, lt]

private def lineBits (bits : Col → Nat) (a : Line) : Nat :=
  let slot := fun i => bits (a.col i) >>> a.dy i
  slot 0 &&& slot 1 &&& slot 2 &&& slot 3

private theorem lineBits_test (bits : Col → Nat) (a : Line) (r : Nat) :
    (lineBits bits a).testBit r = true ↔ ∀ i, (bits (a.col i)).testBit (r + a.dy i) = true := by
  simp only [lineBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_comm _ r]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h0,h1,h2,h3⟩
  · intro h; exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

private def masksHaveWindow (bases : Nat) (allow : Line → Prop) [DecidablePred allow]
    (masks : Col → Nat) : Bool :=
  let bits := Vector.ofFn masks
  Encoding.lines.xs.any fun a =>
    decide (allow a) && ((lineBits (fun c => bits[c.val]) a &&& (2^bases-1)) != 0)

private theorem masksHaveWindow_spec (bases : Nat) (allow : Line → Prop) [DecidablePred allow]
    (masks : Col → Nat) : masksHaveWindow bases allow masks = true ↔
    ∃ (r : Fin bases) (a : Line), allow a ∧ ∀ i, (masks (a.col i)).testBit (r.val + a.dy i) = true := by
  have nonzero (v : Nat) : v ≠ 0 ↔ ∃ y, v.testBit y = true :=
    ⟨Nat.exists_testBit_of_ne_zero, fun ⟨y,bit⟩ e => by simp [e] at bit⟩
  simp only [masksHaveWindow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    nonzero, Nat.testBit_and, Nat.testBit_two_pow_sub_one, lineBits_test, Vector.getElem_ofFn]
  constructor
  · rintro ⟨a,_,ha,r,cells,hr⟩
    exact ⟨⟨r,hr⟩,a,ha,cells⟩
  · rintro ⟨r,a,ha,cells⟩
    exact ⟨a,Encoding.lines.mem a,ha,r.val,cells,r.isLt⟩

private local instance (p : Col → Nat → Prop) [∀ c, DecidablePred (p c)] (h : Nat) :
    Decidable (WinBelow h p) :=
  decidable_of_iff (masksHaveWindow h (fun _ => True)
    (fun c => cellBits (fun y => decide (p c y)) h) = true)
    (by simp only [masksHaveWindow_spec, true_and, cellBits_test, Bool.and_eq_true, decide_eq_true_eq, WinBelow])

private local instance (H : Nat) (b : Board6) (M : CrossPairing b) :
    Decidable (FinitePL H b M) := by
  letI (o : Col → Bool) : Decidable (ValidOrient b M o) := by unfold ValidOrient; infer_instance
  letI (o : Col → Bool) (c : Col) (y : Nat) : Decidable (Wfull H b o c y) := by
    unfold Wfull isWhiteStone isUpperVert isCrossCell; infer_instance
  letI (o : Col → Bool) (c : Col) (y : Nat) : Decidable (candB H b o c y) := by
    unfold candB isBlackStone isLowerVert isCrossCell; infer_instance
  letI (w : Window4) (last : Fin 4) : Decidable (ValidGravityLast b w last) := by
    unfold ValidGravityLast; infer_instance
  letI (o : Col → Bool) (w : Window4) (last : Fin 4) (c : Col) (y : Nat) :
      Decidable (forcedWhite H b M o w last c y) := by
    unfold forcedWhite isWhiteStone isUpperVert isCrossCell; infer_instance
  exact decidable_of_iff _ (finitePL_odd H b M)

private theorem finitePL_sound {H b M} (h : FinitePL H b M) : PairLeafProp H b M := by
  obtain ⟨ev,cap,all⟩ := h
  refine ⟨ev,cap,fun o ho => ⟨below_four (all o ho).1, ?_⟩⟩
  intro w cand
  obtain ⟨a,r,rfl⟩ := Encoding.covers_window w
  simp only [Encoding.win_col, Encoding.win_row] at cand ⊢
  have small : r < H := by
    have k := cand 0
    have hcap := cap (a.col 0)
    rcases k with ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨⟨_,_⟩,_⟩ <;> omega
  obtain ⟨new,force⟩ := (all o ho).2 ⟨r,small⟩ a cand
  exact ⟨new,fun last hl => below_four (force last hl)⟩

private def leafCheck (K : Nat) (atK : Bool) (s : Columns) (p : Col → Col) : Bool :=
  let b := toBoard6 K s
  if h : MapOK b p then decide (FinitePL (K+2) b (matching h)) &&
    (!atK || decide (FinitePL K b (matching h))) else false

private theorem leaf_height {K H : Nat} {atK : Bool} {s : Columns} {p : Col → Col}
    (ok : leafCheck K atK s p = true) (cap : ∀ c, (s c).length ≤ K)
    (evK : K % 2 = 0) (ev : H % 2 = 0) (minH : (if atK then K else K+2) ≤ H) :
    ∃ M : CrossPairing (toBoard6 K s), PairLeafProp H (toBoard6 K s) M := by
  simp only [leafCheck] at ok
  split at ok
  next hm =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at ok
    refine ⟨matching hm, ?_⟩
    by_cases eq : H = K
    · subst H
      cases atK with
      | false => simp at minH; omega
      | true => exact finitePL_sound (ok.2.resolve_left (by decide))
    · have lower : K+2 ≤ H := by cases atK <;> simp_all <;> omega
      have lift (n : Nat) : PairLeafProp (K+2+2*n) (toBoard6 K s) (matching hm) := by
        induction n with
        | zero => simpa using finitePL_sound ok.1
        | succ n ih =>
          have next := air_monotonicity (H := K+2+2*n)
            (b := toBoard6 K s) (fun c => by change (s c).length+2 ≤ _; have := cap c; omega) ih
          simpa [Nat.mul_succ, Nat.add_assoc] using next
      have height : K+2+2*((H-(K+2))/2) = H := by omega
      exact height ▸ lift ((H-(K+2))/2)
  next => contradiction


/-- An even-height column can acquire any number of complete vertical groups.
The colour equation uses Board6's convention that a set bit is Black. -/
structure VerticalTails (b t : Board6) : Prop where
  grows : ∀ c, b.ht c ≤ t.ht c
  even : ∀ c, b.ht c < t.ht c → b.ht c % 2 = 0 ∧ t.ht c % 2 = 0
  old : ∀ c y, y < b.ht c → t.stoneB c y = b.stoneB c y
  tail : ∀ c y, b.ht c ≤ y → y < t.ht c → t.stoneB c y = decide (y % 2 = 0)

private theorem VerticalTails.parity {b t : Board6} (v : VerticalTails b t) (c : Col) :
    t.ht c % 2 = b.ht c % 2 := by
  by_cases eq : b.ht c = t.ht c
  · rw [eq]
  · have ⟨a,z⟩ := v.even c (by have := v.grows c; omega)
    omega

private theorem VerticalTails.oddSame {b t : Board6} (v : VerticalTails b t) {c : Col}
    (odd : b.ht c % 2 = 1) : t.ht c = b.ht c := by
  have := v.grows c
  by_cases lt : b.ht c < t.ht c
  · have := (v.even c lt).1; omega
  · omega

def VerticalTails.matching {b t : Board6} (v : VerticalTails b t)
    (M : CrossPairing b) : CrossPairing t :=
  ⟨M.partner, fun c h => M.partner_invol c ((v.parity c) ▸ h),
    fun c h => M.partner_ne c ((v.parity c) ▸ h),
    fun c h => (v.parity _).trans (M.partner_odd c ((v.parity c) ▸ h))⟩

private theorem VerticalTails.crossCell {b t : Board6} (v : VerticalTails b t) {c y} :
    isCrossCell b c y ↔ isCrossCell t c y := by
  unfold isCrossCell
  rw [v.parity]
  by_cases odd : b.ht c % 2 = 1 <;> simp [odd, fun h => v.oddSame (c := c) h]

private theorem VerticalTails.white {b t : Board6} (v : VerticalTails b t) {c y}
    (w : isWhiteStone b c y) : isWhiteStone t c y :=
  ⟨Nat.lt_of_lt_of_le w.1 (v.grows _), (v.old _ _ w.1).trans w.2⟩

private theorem VerticalTails.upper {b t : Board6} (v : VerticalTails b t) {H c y}
    (u : isUpperVert H b c y) : isWhiteStone t c y ∨ isUpperVert H t c y := by
  obtain ⟨lo,hi,odd⟩ := u
  by_cases lt : y < t.ht c
  · left
    exact ⟨lt, by rw [v.tail c y (by omega) lt]; simp [odd]⟩
  · right
    have h := v.parity c
    refine ⟨?_,hi,odd⟩
    by_cases eq : b.ht c = t.ht c
    · rwa [← eq]
    · have := (v.even c (by have := v.grows c; omega)).2
      omega

private theorem VerticalTails.candidate {b t : Board6} (v : VerticalTails b t) {H o c y}
    (cap : t.ht c ≤ H) (k : candB H t o c y) : candB H b o c y := by
  rcases k with ⟨lt,black⟩ | ⟨lo,hi,ev⟩ | ⟨cross,col⟩
  · by_cases old : y < b.ht c
    · exact .inl ⟨old,(v.old c y old).symm.trans black⟩
    · have par := (v.even c (by omega)).1
      rw [v.tail c y (by omega) lt] at black
      exact .inr (.inl ⟨by omega,by omega,of_decide_eq_true black⟩)
  · have g := v.grows c
    have e := v.parity c
    exact .inr (.inl ⟨by omega,hi,ev⟩)
  · exact .inr (.inr ⟨v.crossCell.mpr cross,col⟩)

private theorem VerticalTails.forced {b t : Board6} (v : VerticalTails b t) {H M o w last c y}
    (f : forcedWhite H b M o w last c y) : forcedWhite H t (v.matching M) o w last c y := by
  rcases f with old | ⟨upper,k,col,lo,how⟩ | ⟨cross,white,k,side,how⟩
  · exact .inl (v.white old)
  · rcases v.upper upper with old | high
    · exact .inl old
    · refine .inr (.inl ⟨high,k,col,?_,?_⟩)
      · have hi := high.1
        have odd := high.2.2
        rcases how with below | ⟨_,_,near⟩ <;> omega
      · rcases how with below | ⟨ne,round,near⟩
        · exact .inl below
        · right
          refine ⟨ne,?_,near⟩
          by_cases eq : b.ht c = t.ht c
          · rwa [← eq]
          · have ev := (v.even c (by have := v.grows c; omega)).2
            have hi := high.1
            have odd := high.2.2
            omega
  · have odd : b.ht (w.col k) % 2 = 1 := by
      rcases side with side | side
      · rw [side]; exact cross.1
      · rw [side]; exact M.partner_odd c cross.1
    exact .inr (.inr ⟨v.crossCell.mp cross,white,k,side,by rwa [v.oddSame odd]⟩)

/-- Finishing vertical groups preserves the matching, including every last-move
forced-White witness. The history supplies safety for candidate windows already
entirely occupied at the new starting position. -/
theorem pairLeaf_vertical_tails {b t : Board6} {H : Nat} (v : VerticalTails b t)
    {M : CrossPairing b} (cert : PairLeafProp H b M) (cap : ∀ c, t.ht c ≤ H)
    (safe : ¬ hasFourProp (isBlackStone t)) : PairLeafProp H t (v.matching M) := by
  refine ⟨cert.1,cap,fun o ho => ?_⟩
  have orient : ValidOrient b M o := fun c odd => ho c ((v.parity c).trans odd)
  obtain ⟨full,blocks⟩ := cert.2.2 o orient
  constructor
  · apply hasFour_mono (W1 := Wfull H b o) _ full
    intro c y h
    rcases h with old | high | ⟨cross,col⟩
    · exact .inl (v.white old)
    · rcases v.upper high with old | high
      · exact .inl old
      · exact .inr (.inl high)
    · exact .inr (.inr ⟨v.crossCell.mp cross,col⟩)
  · intro w cand
    have base := blocks w (fun i => v.candidate (cap _) (cand i))
    constructor
    · apply Classical.byContradiction
      intro none
      apply safe
      obtain ⟨a,r,rfl⟩ := Encoding.covers_window w
      apply (Encoding.four_iff _).mpr
      refine ⟨r,a,fun i => ?_⟩
      have old : (a.win r).row i < t.ht ((a.win r).col i) :=
        Nat.lt_of_not_ge (fun ge => none ⟨i,ge⟩)
      have cell := cand i
      rcases cell with black | ⟨lo,_,_⟩ | ⟨⟨_,row⟩,_⟩
      · simpa only [Encoding.win_col, Encoding.win_row] using black
      · omega
      · omega
    · intro last gravity
      have orig : ValidGravityLast b w last := by
        refine ⟨Nat.le_trans (v.grows _) gravity.1, fun i _ col => ?_⟩
        by_cases hi : t.ht (w.col i) ≤ w.row i
        · exact gravity.2 i hi col
        · have l := gravity.1
          rw [col] at hi
          omega
      exact hasFour_mono (fun _ _ => v.forced) (base.2 last orig)


inductive Reserve where
  | unused | black | white
  deriving DecidableEq, Repr

inductive Destination where
  | win
  | node (index : Nat)
  deriving DecidableEq, Repr

inductive Instructions where
  | replies (atColumn : Col → Option (Col × Destination))
  | pairLeaf (partner : Col → Col)

/-- Index zero is the root. In a ceiling table every reserve tag is `.unused`.
The tall-column key comprises the ordinary packed board and its reserve tag. -/
structure LiftCertNode where
  key : Nat
  instructions : Instructions
  reserve : Reserve := .unused

/-- In kernel reduction, `Array.getElem?` traverses the underlying list and can
cost O(n) per edge. A balanced literal tree with numeric child sizes takes
O(log n) per lookup, including edges into other blocks. -/
inductive LiftTree : Nat → Type where
  | empty : LiftTree 0
  | single (value : LiftCertNode) : LiftTree 1
  | fork {nl nr : Nat} (left : LiftTree nl) (right : LiftTree nr) : LiftTree (nl + nr)

def LiftTree.items {n} : LiftTree n → List LiftCertNode
  | .empty => []
  | .single x => [x]
  | .fork l r => l.items ++ r.items

def LiftTree.toArray {n} (t : LiftTree n) : Array LiftCertNode := t.items.toArray

def LiftTree.lookup {n} : LiftTree n → Nat → Option LiftCertNode
  | .empty, _ => none
  | .single x, i => if i = 0 then some x else none
  | .fork (nl := nl) l r, i => if i < nl then l.lookup i else r.lookup (i - nl)

@[simp] private theorem LiftTree.length_items {n} (t : LiftTree n) : t.items.length = n := by
  induction t with
  | empty => rfl
  | single => rfl
  | fork l r il ir => simp [items, il, ir]

private theorem LiftTree.lookup_list {n} (t : LiftTree n) (i : Nat) :
    t.lookup i = t.items[i]? := by
  induction t generalizing i with
  | empty => simp [lookup, items]
  | single x => cases i <;> simp [lookup, items]
  | fork l r il ir => simp [lookup, items, List.getElem?_append, il, ir]

theorem LiftTree.lookup_rows {n} (t : LiftTree n) : t.lookup = fun i => t.toArray[i]? := by
  funext i
  simpa [toArray] using t.lookup_list i

@[simp] theorem LiftTree.size_rows {n} (t : LiftTree n) : t.toArray.size = n := by simp [toArray]

open Lean Elab Term in
/-- Embed rows in order as a balanced tree. Each fork carries literal child
sizes. Generated files can also name subtrees and join them with `LiftTree.fork`. -/
elab "lift_tree% " "[" rows:term,* "]" : term => do
  let xs := rows.getElems
  let rec build (start width : Nat) : TermElabM Expr := do
    match width with
    | 0 => return mkConst ``LiftTree.empty
    | 1 =>
      let value ← elabTermEnsuringType xs[start]! (mkConst ``LiftCertNode)
      return mkApp (mkConst ``LiftTree.single) value
    | k + 2 =>
      let nl := (k + 2) / 2
      let nr := k + 2 - nl
      let left ← build start nl
      let right ← build (start + nl) nr
      return mkApp4 (mkConst ``LiftTree.fork) (mkNatLit nl) (mkNatLit nr) left right
  termination_by width
  decreasing_by all_goals omega
  build 0 xs.size

private structure Model where
  d : Nat
  stem : Option Col
  pre : List Bool

private def ordinaryRoot (m : Model) (s : Columns) : Columns :=
  fun c => if m.stem = some c then [] else s c

private def balance (s : Columns) : Int :=
  (List.ofFn fun c => (Int.ofNat ((s c).count false)) - Int.ofNat ((s c).count true)).sum

private def displacement : Reserve → Int
  | .unused => 0
  | .black => -1
  | .white => 1

private abbrev InWord (w : List Bool) (y : Nat) (x : Bool) := y < w.length ∧ color w y = x

private def known (m : Model) (s : Columns) (x : Bool) (c : Col) (y : Nat) : Prop :=
  InWord (if m.stem = some c then m.pre else s c) y x

private instance (m s x c y) : Decidable (known m s x c y) := by
  unfold known InWord; infer_instance

private def wordMask (x : Bool) : List Bool → Nat
  | [] => 0
  | h :: rest => (wordMask x rest <<< 1) ||| (h == x).toNat

private theorem wordMask_test (x : Bool) (w : List Bool) (y : Nat) :
    (wordMask x w).testBit y = true ↔ InWord w y x := by
  induction w generalizing y with
  | nil => simp [wordMask, InWord]
  | cons h t ih =>
    cases y <;> simp only [wordMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
      <;> simp [InWord, color] at *
    apply ih

/-- Known stones already arrive as column words. Pack each word directly for
root and terminal tests, clipping it to the height in `WinBelow`. -/
private local instance (m s x H) : Decidable (WinBelow H (known m s x)) :=
  decidable_of_iff (masksHaveWindow H (fun _ => True) (fun c =>
    (2^H-1) &&& wordMask x (if m.stem = some c then m.pre else s c)) = true) (by
    simp only [masksHaveWindow_spec, true_and, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq, wordMask_test, WinBelow, known])

/-- Above the ordinary ceiling only odd physical rows can be Black. The mask
is passed separately so that a Black move filling a column adds no ghost. -/
private def possible (m : Model) (s : Columns) (full : Col → Prop) (o : Reserve)
    (c : Col) (y : Nat) : Prop :=
  if m.stem = some c then
    if y < m.pre.length then color m.pre y = false else y % 2 = 1 ∨ o = .white
  else if y < m.d then InWord (s c) y false else full c ∧ y % 2 = 0

private instance (m s full o c y) [DecidablePred full] :
    Decidable (possible m s full o c y) := by unfold possible InWord; infer_instance

private def verticalAt : Line → Option Col
  | .v c => some c
  | _ => none

private abbrev OrdinaryLine (m : Model) (a : Line) :=
  m.stem = none ∨ verticalAt a ≠ m.stem

private abbrev FullMask (m : Model) (s : Columns) (c : Col) :=
  m.stem ≠ some c ∧ (s c).length = m.d

/-- Base rows 0 through d cover the boundary. For slopes with a higher base,
two slots lie on high, even physical rows. High horizontal lines are treated
by the physical White line immediately below. -/
private abbrev SafeWindows (m : Model) (s : Columns) (full : Col → Prop) (o : Reserve) :=
  ∀ (r : Fin (m.d+1)) (a : Line), OrdinaryLine m a →
    ¬ ∀ i, possible m s full o (a.col i) (r.val + a.dy i)

private def possibleMask (m : Model) (s : Columns) (full : Col → Prop) [DecidablePred full]
    (o : Reserve) (c : Col) : Nat :=
  if m.stem = some c then
    wordMask false m.pre ||| cellBits (fun y => decide (m.pre.length ≤ y ∧ (y % 2 = 1 ∨ o = .white))) (m.d+4)
  else
    let low := wordMask false (s c) &&& (2^m.d-1)
    if full c then low ||| cellBits (fun y => decide (m.d ≤ y ∧ y % 2 = 0)) (m.d+4) else low

private theorem possibleMask_test (m s full) [DecidablePred full] (o c y) (bound : y < m.d+4) :
    (possibleMask m s full o c).testBit y = true ↔ possible m s full o c y := by
  by_cases stem : m.stem = some c
  · by_cases lo : y < m.pre.length <;>
      simp [possibleMask, possible, stem, Nat.testBit_or, cellBits_test, bound, wordMask_test,
        InWord, lo, Nat.le_of_not_lt, Nat.not_le_of_lt]
  · by_cases f : full c <;> by_cases lo : y < m.d <;>
      simp [possibleMask, possible, stem, f, Nat.testBit_or, cellBits_test, bound, wordMask_test,
        lo, Nat.le_of_not_lt, Nat.not_le_of_lt]

private local instance (m s full o) [DecidablePred full] : Decidable (SafeWindows m s full o) :=
  decidable_of_iff (masksHaveWindow (m.d+1) (OrdinaryLine m) (possibleMask m s full o) = false) (by
    simp only [Bool.eq_false_iff, ne_eq, masksHaveWindow_spec]
    have atSlot (r : Fin (m.d+1)) (a : Line) (i : Fin 4) :=
      possibleMask_test m s full o (a.col i) (r.val + a.dy i) (by have := Encoding.dy_le a i; omega)
    constructor
    · intro no r a ordinary cells
      exact no ⟨r,a,ordinary,fun i => (atSlot r a i).mpr (cells i)⟩
    · rintro safe ⟨r,a,ordinary,cells⟩
      exact safe r a ordinary fun i => (atSlot r a i).mp (cells i))

private def explicit (m : Model) (s : Columns) (o : Reserve) (c : Col) : Prop :=
  if m.stem = some c then o = .unused else (s c).length < m.d

private instance (m s o c) : Decidable (explicit m s o c) := by unfold explicit; infer_instance

private def moved (m : Model) (s : Columns) (c : Col) (x : Bool) : Columns :=
  if m.stem = some c then s else putWord s c x

private def spent (m : Model) (o : Reserve) (c : Col) (x : Bool) : Reserve :=
  if m.stem = some c then (if x then .white else .black) else o

private def pointsWith (fetch : Nat → Option LiftCertNode) (m : Model) (j : Nat)
    (s : Columns) (o : Reserve) : Bool :=
  (fetch j).any fun nd => decide (nd.key = ceilingKey m.d s ∧ nd.reserve = o)

private def points (m : Model) (ns : Array LiftCertNode) (j : Nat) (s : Columns) (o : Reserve) : Bool :=
  pointsWith (fun i => ns[i]?) m j s o

private theorem points_eq (m ns j s o) :
    points m ns j s o = pointsWith (fun i => ns[i]?) m j s o := rfl

private theorem points_spec {m ns j s o} (ok : points m ns j s o = true)
    (cap : ∀ c, (s c).length ≤ m.d) :
    ∃ i : Fin ns.size, i.val = j ∧ decodeCeilingKey m.d ns[i].key = s ∧ ns[i].reserve = o := by
  rw [points_eq] at ok
  by_cases h : j < ns.size
  · obtain ⟨key,tag⟩ : ns[j].key = ceilingKey m.d s ∧ ns[j].reserve = o := by
      simpa [pointsWith, h] using ok
    exact ⟨⟨j,h⟩,rfl,key ▸ decode_ceilingKey _ _ cap,tag⟩
  · simp [pointsWith, h] at ok

private def endOKWith (fetch : Nat → Option LiftCertNode) (m : Model) (s : Columns) (o : Reserve) :
    Destination → Bool
  | .win => decide (WinBelow (m.d+3) (known m s true))
  | .node j => pointsWith fetch m j s o

private def endOK (m : Model) (ns : Array LiftCertNode) (s : Columns) (o : Reserve) :
    Destination → Bool := endOKWith (fun i => ns[i]?) m s o

private def branchOKWith (fetch : Nat → Option LiftCertNode) (m : Model) (s : Columns) (o : Reserve)
    (c : Col) (entry : Option (Col × Destination)) : Bool :=
  if explicit m s o c then
    match entry with
    | none => false
    | some (e,z) =>
      let b := moved m s c false
      let ob := spent m o c false
      decide (SafeWindows m b (FullMask m s) ob) &&
        decide (explicit m b ob e) && endOKWith fetch m (moved m b e true) (spent m ob e true) z
  else entry.isNone

private def branchOK (m : Model) (ns : Array LiftCertNode) (s : Columns) (o : Reserve)
    (c : Col) (entry : Option (Col × Destination)) : Bool :=
  branchOKWith (fun i => ns[i]?) m s o c entry

private def rowOKWith (m : Model) (atK : Bool) (rootBalance : Int)
    (fetch : Nat → Option LiftCertNode) (row : LiftCertNode) : Bool :=
  let s := decodeCeilingKey m.d row.key
  let o := row.reserve
  decide (ceilingKey m.d s = row.key ∧ (∀ c, (s c).length ≤ m.d) ∧
    (∀ c, m.stem = some c → s c = []) ∧ (m.stem = none → o = .unused) ∧
    balance s = rootBalance + displacement o) &&
  match row.instructions with
  | .pairLeaf p => m.stem.isNone && leafCheck m.d atK s p
  | .replies f => decide ((∃ c, explicit m s o c) ∧ SafeWindows m s (FullMask m s) o ∧
      ∀ c, branchOKWith fetch m s o c (f c) = true)

private def rowOK (m : Model) (atK : Bool) (rootBalance : Int)
    (ns : Array LiftCertNode) (row : LiftCertNode) : Bool :=
  rowOKWith m atK rootBalance (fun i => ns[i]?) row

private def rootHeaderCheck (m : Model) (s : Columns) (fetch : Nat → Option LiftCertNode) : Bool :=
  decide ((∀ c, (s c).length ≤ m.d) ∧
    ¬ WinBelow (m.d+3) (known m s false) ∧ ¬ WinBelow (m.d+3) (known m s true)) &&
    pointsWith fetch m 0 s .unused

private def rootChecks (m : Model) (atK : Bool) (s : Columns) (ns : Array LiftCertNode) : Bool :=
  rootHeaderCheck m s (fun i => ns[i]?) && ns.all (rowOK m atK (balance s) ns)

private def ceilingParamsOK (K : Nat) (s : Columns) : Bool :=
  decide (4 ≤ K ∧ K ≤ 14 ∧ K % 2 = 0 ∧ balance s = 0)

/-- Pure, finite checker. A PairLeaf destination is a reference to a
`.pairLeaf` row. `requireAtK = false` admits lifted-only leaves. -/
def checkCeilingCert (K : Nat) (requireAtK : Bool) (rootCols : Columns)
    (nodes : Array LiftCertNode) : Bool :=
  ceilingParamsOK K rootCols && rootChecks ⟨K,none,[]⟩ requireAtK rootCols nodes

private abbrev PrefixOK (pre : List Bool) :=
  3 ≤ pre.length ∧ pre.length % 2 = 1 ∧ color pre (pre.length-1) = true ∧
    ∀ (r : Fin pre.length) (x : Bool), r.val+3 < pre.length →
      ¬ ∀ i : Fin 4, color pre (r.val+i.val) = x

private def tallcolParamsOK (d q : Nat) (pre : List Bool) : Bool :=
  decide (4 ≤ d ∧ d ≤ 14 ∧ d % 2 = 0 ∧ pre.length = q ∧ q ≤ d+3 ∧ PrefixOK pre)

/-- The tall slot in `rootCols` is the header's T placeholder. Its real
contents come from `prefixColors` and the quantified number of BW pairs. -/
def checkTallColCert (d q : Nat) (tallCol : Col) (rootCols : Columns)
    (prefixColors : List Bool) (nodes : Array LiftCertNode) : Bool :=
  let m : Model := ⟨d,some tallCol,prefixColors⟩
  tallcolParamsOK d q prefixColors && rootChecks m false (ordinaryRoot m rootCols) nodes

/-- Check one row with the root's balance and the whole certificate's edge index. -/
def checkCeilingRow (K : Nat) (requireAtK : Bool) (rootBalance : Int)
    (fetch : Nat → Option LiftCertNode) (nd : LiftCertNode) : Bool :=
  rowOKWith ⟨K,none,[]⟩ requireAtK rootBalance fetch nd

def checkTallColRow (d : Nat) (tallCol : Col) (pre : List Bool) (rootBalance : Int)
    (fetch : Nat → Option LiftCertNode) (nd : LiftCertNode) : Bool :=
  rowOKWith ⟨d,some tallCol,pre⟩ false rootBalance fetch nd

def ceilingHeaderOK {n} (K : Nat) (rootCols : Columns) (t : LiftTree n) : Bool :=
  ceilingParamsOK K rootCols && rootHeaderCheck ⟨K,none,[]⟩ rootCols t.lookup

def tallcolHeaderOK {n} (d q : Nat) (tallCol : Col) (rootCols : Columns) (pre : List Bool)
    (t : LiftTree n) : Bool :=
  let m : Model := ⟨d,some tallCol,pre⟩
  tallcolParamsOK d q pre && rootHeaderCheck m (ordinaryRoot m rootCols) t.lookup

private def checkLiftBlock {n} (t : LiftTree n) (check : LiftCertNode → Bool)
    (start count : Nat) : Bool :=
  (List.range' start count).all fun i => (t.lookup i).any check

/-- Give each contiguous block its own theorem proved by `decide +kernel`.
The row checker closes over the root balance and the global tree once per block. -/
def IndexedLiftCert.checkCeilingBlock {n} (K : Nat) (requireAtK : Bool) (rootCols : Columns)
    (t : LiftTree n) (start count : Nat) : Bool :=
  checkLiftBlock t (checkCeilingRow K requireAtK (balance rootCols) t.lookup) start count

def IndexedLiftCert.checkTallColBlock {n} (d : Nat) (tallCol : Col) (pre : List Bool)
    (rootCols : Columns) (t : LiftTree n) (start count : Nat) : Bool :=
  let s := ordinaryRoot ⟨d,some tallCol,pre⟩ rootCols
  checkLiftBlock t (checkTallColRow d tallCol pre (balance s) t.lookup) start count

private theorem checkLiftBlock_join {n} {t : LiftTree n} {check start left right}
    (l : checkLiftBlock t check start left = true)
    (r : checkLiftBlock t check (start + left) right = true) :
    checkLiftBlock t check start (left + right) = true := by
  simpa only [checkLiftBlock, ← List.range'_append_1, List.all_append, Bool.and_eq_true] using And.intro l r

private theorem ceilingBlock_join {n K atK rootCols} {t : LiftTree n} {start left right}
    (l : IndexedLiftCert.checkCeilingBlock K atK rootCols t start left = true)
    (r : IndexedLiftCert.checkCeilingBlock K atK rootCols t (start + left) right = true) :
    IndexedLiftCert.checkCeilingBlock K atK rootCols t start (left + right) = true :=
  checkLiftBlock_join l r

private theorem tallcolBlock_join {n d tallCol pre rootCols} {t : LiftTree n} {start left right}
    (l : IndexedLiftCert.checkTallColBlock d tallCol pre rootCols t start left = true)
    (r : IndexedLiftCert.checkTallColBlock d tallCol pre rootCols t (start + left) right = true) :
    IndexedLiftCert.checkTallColBlock d tallCol pre rootCols t start (left + right) = true :=
  checkLiftBlock_join l r

open Lean Elab Tactic in
/-- `by decide_lift_block 8` proves a concrete block using at most eight rows
per kernel decision. Separate shard theorems can run concurrently. This bounds
the reduction cache of a single decision even for a 1,000–2,500 row shard. -/
elab "decide_lift_block " limit:num : tactic => withMainContext do
  if limit.getNat = 0 then throwErrorAt limit "the number of rows per decision must be positive"
  let_expr Eq _ call _ := ← getMainTarget | throwError "expected a lift block equality"
  let join ←
    if call.isAppOf ``IndexedLiftCert.checkCeilingBlock then pure (mkIdent ``ceilingBlock_join)
    else if call.isAppOf ``IndexedLiftCert.checkTallColBlock then pure (mkIdent ``tallcolBlock_join)
    else throwError "expected checkCeilingBlock or checkTallColBlock"
  let some count ← Meta.getNatValue? call.appArg! | throwError "expected a concrete block length"
  let rec proof (n : Nat) : TacticM (TSyntax `term) := do
    match n with
    | 0 | 1 => `(by decide +kernel)
    | k + 2 =>
      if k + 2 ≤ limit.getNat then return ← `(by decide +kernel)
      let left := (k + 2) / 2
      let right := k + 2 - left
      let l ← proof left
      let r ← proof right
      `($join (left := $(quote left)) (right := $(quote right)) $l $r)
  termination_by n
  decreasing_by all_goals omega
  let result ← proof count
  evalTactic (← `(tactic| exact $result))

private def BlocksOK (block : Nat → Nat → Bool) (start : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => block start count = true ∧ BlocksOK block (start + count) rest

def CeilingBlocksOK {n} (K : Nat) (requireAtK : Bool) (rootCols : Columns) (t : LiftTree n)
    (start : Nat) (lengths : List Nat) : Prop :=
  BlocksOK (IndexedLiftCert.checkCeilingBlock K requireAtK rootCols t) start lengths

def TallColBlocksOK {n} (d : Nat) (tallCol : Col) (pre : List Bool) (rootCols : Columns)
    (t : LiftTree n) (start : Nat) (lengths : List Nat) : Prop :=
  BlocksOK (IndexedLiftCert.checkTallColBlock d tallCol pre rootCols t) start lengths

private theorem row_of_blocks {row : Nat → Bool} {start i : Nat} {lengths : List Nat}
    (blocks : BlocksOK (fun s c => (List.range' s c).all row) start lengths)
    (lo : start ≤ i) (hi : i < start + lengths.sum) : row i = true := by
  induction lengths generalizing start with
  | nil => simp at hi; omega
  | cons count rest ih =>
    by_cases here : i < start + count
    · exact List.all_eq_true.mp blocks.1 i (List.mem_range'_1.mpr ⟨lo,here⟩)
    · simp only [List.sum_cons] at hi
      exact ih blocks.2 (by omega) (by omega)

/-- Transfer the checked header and rows symbolically. Kernel decisions on
concrete certificates never need to reduce `toArray` or the array checker. -/
private theorem rootChecks_of_blocks {n m atK s} {t : LiftTree n}
    (hdr : rootHeaderCheck m s t.lookup = true) (lengths : List Nat) (cover : n ≤ lengths.sum)
    (blocks : BlocksOK (checkLiftBlock t (rowOKWith m atK (balance s) t.lookup)) 0 lengths) :
    rootChecks m atK s t.toArray = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rwa [t.lookup_rows] at hdr
  · apply Array.all_eq_true.mpr
    intro i hi
    have bound : i < n := t.size_rows ▸ hi
    have pass := row_of_blocks (i := i) (lengths := lengths)
      (row := fun j => (t.lookup j).any (rowOKWith m atK (balance s) t.lookup))
      blocks (Nat.zero_le _) (by omega)
    simpa only [t.lookup_rows, getElem?_pos t.toArray i hi, Option.any_some, rowOK] using pass

theorem ceilingBlocks_all_ok {K n : Nat} {requireAtK : Bool} {rootCols : Columns} {t : LiftTree n}
    (hdr : ceilingHeaderOK K rootCols t = true) (lengths : List Nat) (cover : n ≤ lengths.sum)
    (blocks : CeilingBlocksOK K requireAtK rootCols t 0 lengths) :
    checkCeilingCert K requireAtK rootCols t.toArray = true := by
  obtain ⟨params,root⟩ := Bool.and_eq_true_iff.mp hdr
  exact Bool.and_eq_true_iff.mpr ⟨params,rootChecks_of_blocks root lengths cover blocks⟩

theorem tallcolBlocks_all_ok {d q n : Nat} {tallCol : Col} {rootCols : Columns}
    {prefixColors : List Bool} {t : LiftTree n}
    (hdr : tallcolHeaderOK d q tallCol rootCols prefixColors t = true)
    (lengths : List Nat) (cover : n ≤ lengths.sum)
    (blocks : TallColBlocksOK d tallCol prefixColors rootCols t 0 lengths) :
    checkTallColCert d q tallCol rootCols prefixColors t.toArray = true := by
  obtain ⟨params,root⟩ := Bool.and_eq_true_iff.mp hdr
  exact Bool.and_eq_true_iff.mpr ⟨params,rootChecks_of_blocks root lengths cover blocks⟩

private def ordPaint (w : List Bool) (y : Nat) : Bool :=
  if y < w.length then color w y else decide (y % 2 = 1)

private def stemPaint (pre : List Bool) (switchAt : Option Nat) (y : Nat) : Bool :=
  if y < pre.length then color pre y else
    match switchAt with
    | none => decide (y % 2 = 0)
    | some k => if k ≤ y then decide (y % 2 = 1) else decide (y % 2 = 0)

def pureAirPos (H : Nat) (s : Columns) : Pos :=
  ⟨H,fun c => axis (s c).length (ordPaint (s c))⟩

def tallColExtendedPos (H : Nat) (s : Columns) (tallCol : Col)
    (prefixColors : List Bool) (j : Nat) : Pos :=
  ⟨H,fun c => if c = tallCol then
    axis (prefixColors.length + 2*j) (stemPaint prefixColors none)
    else (pureAirPos H s).col c⟩

private structure OrdView (d : Nat) (w : List Bool) (full : Prop) (a : Axis) : Prop where
  base : w.length ≤ a.top-1
  extra : w.length < a.top-1 → full ∧ w.length = d
  image : a = axis (a.top-1) (ordPaint w)

private structure OrdReady (d : Nat) (w : List Bool) (a : Axis) : Prop extends
    OrdView d w (w.length = d) a where
  paired : a.top-1 = w.length ∨ (a.top-1) % 2 = 0

private theorem ord_at_base (d : Nat) (w : List Bool) :
    OrdReady d w (axis w.length (ordPaint w)) :=
  ⟨⟨Nat.le_refl _,fun h => False.elim (Nat.lt_irrefl _ h),rfl⟩,.inl rfl⟩

private theorem OrdReady.short {d w a} (v : OrdReady d w a) (lt : w.length < d) :
    a.top-1 = w.length := by
  have g := v.base
  by_cases more : w.length < a.top-1
  · have := (v.extra more).2; omega
  · omega

private theorem ord_play_base (w : List Bool) (x : Bool) :
    putAxis (axis w.length (ordPaint w)) x = axis (w++[x]).length (ordPaint (w++[x])) := by
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  apply axis_put
  · intro y lt
    simp [ordPaint, lt, show y < w.length+1 by omega, color_append lt]
  · simp [ordPaint, color_last]

private theorem OrdView.changeMask {d w f g a} (v : OrdView d w f a) (imp : f → g) :
    OrdView d w g a := ⟨v.base,fun h => ⟨imp (v.extra h).1,(v.extra h).2⟩,v.image⟩

private theorem OrdView.read {d w f a} (v : OrdView d w f a) {x y}
    (stone : a.read (y+1) = .stone x) : y < a.top-1 ∧ ordPaint w y = x := by
  rw [v.image] at stone
  exact axis_cell.mp stone

private theorem ord_stutter {d H w a} (v : OrdReady d w a) (full : w.length = d)
    (ed : d % 2 = 0) (eh : H % 2 = 0) (legal : a.top ≤ H) :
    (putAxis a false).top ≤ H ∧ OrdView d w (w.length = d) (putAxis a false) ∧
      OrdReady d w (putAxis (putAxis a false) true) := by
  let n := a.top-1
  have hbase : w.length ≤ n := v.base
  have himg : a = axis n (ordPaint w) := v.image
  have ev : n % 2 = 0 := by rcases v.paired with eq | ev <;> dsimp [n] <;> omega
  have hn : n+1 ≤ H := by rw [himg] at legal; exact legal
  have b : putAxis a false = axis (n+1) (ordPaint w) := by
    rw [himg]; apply axis_put (fun _ _ => rfl)
    simp [ordPaint, Nat.not_lt.mpr hbase, ev]
  have wmove : putAxis (putAxis a false) true = axis (n+2) (ordPaint w) := by
    rw [b]; apply axis_put (fun _ _ => rfl)
    simp [ordPaint, show ¬ n+1 < w.length by omega, show (n+1)%2 = 1 by omega]
  rw [wmove,b]
  refine ⟨by change n+2 ≤ H; omega, ⟨by change _ ≤ n+1; omega, fun _ => ⟨full,full⟩,rfl⟩,
    ⟨⟨by change _ ≤ n+2; omega, fun _ => ⟨full,full⟩,rfl⟩,.inr ?_⟩⟩
  change (n+2)%2 = 0
  omega

private structure StemView (pre : List Bool) (o : Reserve) (a : Axis) : Prop where
  image : ∃ n sw, pre.length ≤ n ∧
    (∀ k, sw = some k → o = .white ∧ pre.length ≤ k ∧ k%2 = 1) ∧
    a = axis n (stemPaint pre sw)

private inductive StemReady (pre : List Bool) (H : Nat) : Reserve → Axis → Prop where
  | unused (n : Nat) (base : pre.length ≤ n) (odd : n%2 = 1) :
      StemReady pre H .unused (axis n (stemPaint pre none))
  | black (base : pre.length ≤ H) : StemReady pre H .black (axis H (stemPaint pre none))
  | white (k n : Nat) (base : pre.length ≤ k) (odd : k%2 = 1) (switched : k < n)
      (even : n%2 = 0) : StemReady pre H .white (axis n (stemPaint pre (some k)))

private theorem StemReady.view {pre H o a} (v : StemReady pre H o a) : StemView pre o a := by
  cases v with
  | unused n h _ => exact ⟨n,none,h,by simp,rfl⟩
  | black h => exact ⟨_,none,h,by simp,rfl⟩
  | white k n h odd lt _ => exact ⟨n,some k,by omega,by simp [h,odd],rfl⟩

private structure Ready (m : Model) (s : Columns) (o : Reserve) (p : Pos) : Prop where
  cap : ∀ c, (p.col c).top ≤ p.h+1
  ord : ∀ c, m.stem ≠ some c → OrdReady m.d (s c) (p.col c)
  tall : ∀ c, m.stem = some c → StemReady m.pre p.h o (p.col c)

private structure View (m : Model) (s : Columns) (full : Col → Prop) (o : Reserve)
    (p : Pos) : Prop where
  ord : ∀ c, m.stem ≠ some c → OrdView m.d (s c) (full c) (p.col c)
  tall : ∀ c, m.stem = some c → StemView m.pre o (p.col c)

private theorem Ready.view {m s o p} (v : Ready m s o p) : View m s (FullMask m s) o p :=
  ⟨fun c hc => (v.ord c hc).toOrdView.changeMask (fun h => ⟨hc,h⟩),
   fun c hc => (v.tall c hc).view⟩

private theorem stem_no_vertical {pre o a} (v : StemView pre o a) (valid : PrefixOK pre)
    (r : Nat) : ¬ ∀ i : Fin 4, a.read (r+i.val+1) = .stone false := by
  obtain ⟨n,sw,_,hs,rfl⟩ := v.image
  intro bad
  have black (i : Fin 4) := (axis_cell.mp (bad i)).2
  by_cases low : r+3 < pre.length
  · apply valid.2.2.2 ⟨r,by omega⟩ false low
    intro i
    have hi := i.isLt
    simpa [stemPaint, show r+i.val < pre.length by omega] using black i
  by_cases cross : r < pre.length
  · let i : Fin 4 := ⟨pre.length-1-r,by omega⟩
    have eq : r+i.val = pre.length-1 := by dsimp [i]; omega
    have h := black i
    simp [eq, stemPaint, show pre.length-1 < pre.length by omega, valid.2.2.1] at h
  have b₀ := black 0
  have b₁ := black 1
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_one] at b₀ b₁
  cases sw with
  | none =>
    simp [stemPaint,cross,show ¬ r+1 < pre.length by omega] at b₀ b₁
    omega
  | some k =>
    have odd := (hs k rfl).2.2
    simp only [stemPaint, ite_eq_right cross, ite_eq_right (show ¬ r+1 < pre.length by omega)] at b₀ b₁
    split at b₀ <;> split at b₁ <;> simp_all <;> omega

private theorem possible_of_black {m s f o p} (v : View m s f o p)
    (cap : ∀ c, (s c).length ≤ m.d) {c y}
    (b : (p.col c).read (y+1) = .stone false) : possible m s f o c y := by
  unfold possible
  split
  next tall =>
    obtain ⟨n,sw,_,hs,eq⟩ := (v.tall c tall).image
    rw [eq] at b
    have col := (axis_cell.mp b).2
    split
    next low => simpa [stemPaint,low] using col
    next high =>
      cases sw with
      | none => simp [stemPaint,high] at col; exact .inl (by omega)
      | some k => exact .inr (hs k rfl).1
  next normal =>
    have u := v.ord c normal
    obtain ⟨lt,col⟩ := u.read b
    split
    next low =>
      by_cases old : y < (s c).length
      · exact ⟨old,by simpa [ordPaint,old] using col⟩
      · have := (u.extra (by omega)).2
        omega
    next high =>
      have bound := cap c
      have old : ¬ y < (s c).length := by omega
      exact ⟨(u.extra (by omega)).1,by simp [ordPaint,old] at col; omega⟩


private def horizontal : Line → Bool
  | .hz _ => true
  | _ => false

private theorem ordinary_in_horizontal (t : Option Col) (c : Fin 3) :
    ∃ i, t ≠ some ((Line.hz c).col i) := by
  cases t with
  | none => exact ⟨0,by simp⟩
  | some t => exact (by decide :
      ∀ (t : Col) (c : Fin 3), ∃ i, some t ≠ some ((Line.hz c).col i)) t c

private theorem odd_ordinary_slot (m : Model) (a : Line) (r : Nat)
    (normal : OrdinaryLine m a) (slope : horizontal a = false) :
    ∃ i, m.stem ≠ some (a.col i) ∧ (r+a.dy i)%2 = 1 := by
  have small (t : Option Col) (k : Fin 2) (l : Line)
      (h : t = none ∨ verticalAt l ≠ t) (n : horizontal l = false) :
      ∃ i, t ≠ some (l.col i) ∧ (k.val+l.dy i)%2 = 1 := by
    cases t with
    | none => exact (by decide : ∀ (k : Fin 2) (l : Line), horizontal l = false →
        ∃ i, (none : Option Col) ≠ some (l.col i) ∧ (k.val+l.dy i)%2 = 1) k l n
    | some t => exact (by decide : ∀ (t : Col) (k : Fin 2) (l : Line),
        (some t = none ∨ verticalAt l ≠ some t) → horizontal l = false →
        ∃ i, some t ≠ some (l.col i) ∧ (k.val+l.dy i)%2 = 1) t k l h n
  obtain ⟨i,ord,par⟩ := small m.stem ⟨r%2,by omega⟩ a normal slope
  exact ⟨i,ord,by change (r%2+a.dy i)%2 = 1 at par; omega⟩

private abbrev ValidStem (m : Model) :=
  (∀ c, m.stem = some c → PrefixOK m.pre) ∧ m.pre.length ≤ m.d+3

private theorem window_safe {m s f o p} (v : View m s f o p) (cap : ∀ c, (s c).length ≤ m.d)
    (valid : ValidStem m) (checked : SafeWindows m s f o)
    (high : ∀ c : Fin 3, ∀ r, m.d < r → ¬ ∀ i, AtCell p false ((Line.hz c).col i) r) :
    ¬ Four p false := by
  intro win
  obtain ⟨a,r,cells⟩ := (four_lines ..).mp win
  by_cases nl : OrdinaryLine m a
  · have poss (i : Fin 4) := possible_of_black v cap (cells i).2
    by_cases low : r ≤ m.d
    · exact checked ⟨r,by omega⟩ a nl poss
    by_cases h : horizontal a = false
    · obtain ⟨i,norm,odd⟩ := odd_ordinary_slot m a r nl h
      have bad := poss i
      simp [possible,norm,show ¬ r+a.dy i < m.d by omega,odd] at bad
    · cases a with
      | hz c => exact high c r (by omega) (fun i => cells i)
      | _ => contradiction
  · cases a with
    | v c =>
      have tall : m.stem = some c := by
        by_cases e : m.stem = some c
        · exact e
        · exact False.elim (nl (.inr (Ne.symm e)))
      exact stem_no_vertical (v.tall c tall) (valid.1 c tall) r (fun i => (cells i).2)
    | _ => exact nl (by unfold OrdinaryLine; cases m.stem <;> simp [verticalAt])

private theorem white_below_high {m s f o p} (v : View m s f o p) (cap : ∀ c, (s c).length ≤ m.d)
    (ed : m.d%2 = 0) (valid : ValidStem m) {c y} (high : m.d < y) (ev : y%2 = 0)
    (black : AtCell p false c y) : AtCell p true c (y-1) := by
  obtain ⟨lim,stone⟩ := black
  refine ⟨by omega,?_⟩
  by_cases tall : m.stem = some c
  · obtain ⟨n,sw,_,hs,eq⟩ := (v.tall c tall).image
    rw [eq] at stone ⊢
    obtain ⟨lt,col⟩ := axis_cell.mp stone
    apply axis_cell.mpr
    refine ⟨by omega,?_⟩
    have bound := valid.2
    have last := (valid.1 c tall).2.2.1
    by_cases low : y < m.pre.length
    · have e : y = m.pre.length-1 := by omega
      simp [stemPaint,low,e ▸ last] at col
    · cases sw with
      | none => simp [stemPaint,low,ev] at col
      | some k =>
        obtain ⟨_,qk,odd⟩ := hs k rfl
        have used : k ≤ y := by
          by_cases used : k ≤ y
          · exact used
          · simp [stemPaint,low,used,ev] at col
        simp [stemPaint,show ¬ y-1 < m.pre.length by omega,show k ≤ y-1 by omega,
          show (y-1)%2 = 1 by omega]
  · have u := v.ord c tall
    have lt := (u.read stone).1
    rw [u.image]
    apply axis_cell.mpr
    have bound := cap c
    exact ⟨by omega,by simp [ordPaint,show ¬ y-1 < (s c).length by omega,
      show (y-1)%2 = 1 by omega]⟩

private theorem safe_without_white {m s f o p} (v : View m s f o p) (cap : ∀ c, (s c).length ≤ m.d)
    (ed : m.d%2 = 0) (valid : ValidStem m) (checked : SafeWindows m s f o)
    (nw : ¬ Four p true) : ¬ Four p false := by
  apply window_safe v cap valid checked
  intro c r high cells
  obtain ⟨i,normal⟩ := ordinary_in_horizontal m.stem c
  have poss := possible_of_black v cap (cells i).2
  simp only [possible,ite_eq_right normal,ite_eq_right (show ¬ r < m.d by omega)] at poss
  apply nw
  exact (four_lines ..).mpr ⟨.hz c,r-1,fun j => white_below_high v cap ed valid high poss.2 (cells j)⟩

private theorem fixed_win {m s o p} (v : Ready m s o p) {x} (w : WinBelow (m.d+3) (known m s x)) :
    Four p x := by
  obtain ⟨r,a,cells⟩ := w
  apply (four_lines ..).mpr
  refine ⟨a,r.val,fun i => ?_⟩
  let c := a.col i
  let y := r.val+a.dy i
  have k : known m s x c y := (cells i).2
  change y < p.h ∧ (p.col c).read (y+1) = .stone x
  have bound := v.cap c
  by_cases tall : m.stem = some c
  · obtain ⟨n,sw,lo,_,eq⟩ := (v.view.tall c tall).image
    rw [eq] at bound ⊢
    change n+1 ≤ p.h+1 at bound
    obtain ⟨old,col⟩ : y < m.pre.length ∧ color m.pre y = x := by simpa [known,tall] using k
    exact ⟨by omega,axis_cell.mpr ⟨by omega,by simp [stemPaint,old,col]⟩⟩
  · have u := v.ord c tall
    obtain ⟨old,col⟩ : y < (s c).length ∧ color (s c) y = x := by simpa [known,tall] using k
    have base := u.base
    exact ⟨by omega,by rw [u.image]; exact axis_cell.mpr ⟨by omega,by simp [ordPaint,old,col]⟩⟩


private theorem moved_cap {m s o c} (cap : ∀ z, (s z).length ≤ m.d)
    (ok : explicit m s o c) (x : Bool) : ∀ z, ((moved m s c x) z).length ≤ m.d := by
  by_cases tall : m.stem = some c
  · simpa [moved,tall] using cap
  · have room : (s c).length < m.d := by simpa [explicit,tall] using ok
    intro z
    by_cases eq : z = c
    · subst z; simp [moved,tall,putWord]; omega
    · simpa [moved,tall,putWord,eq] using cap z

private theorem stem_explicit {pre H a} (v : StemReady pre H .unused a) (cap : a.top ≤ H+1)
    (eh : H%2 = 0) (x : Bool) (last : x = false → a.top = H) :
    a.top ≤ H ∧ StemReady pre H (if x then .white else .black) (putAxis a x) := by
  cases v with
  | unused n lo odd =>
    change n+1 ≤ H+1 at cap
    refine ⟨by change n+1 ≤ H; omega,?_⟩
    cases x with
    | false =>
      have endRow : n+1 = H := last rfl
      have move : putAxis (axis n (stemPaint pre none)) false =
          axis (n+1) (stemPaint pre none) := by
        apply axis_put (fun _ _ => rfl)
        simp [stemPaint,Nat.not_lt.mpr lo,odd]
      rw [move,endRow]
      exact .black (by omega)
    | true =>
      have move : putAxis (axis n (stemPaint pre none)) true =
          axis (n+1) (stemPaint pre (some n)) := by
        apply axis_put
        · intro y lt; simp [stemPaint,Nat.not_le.mpr lt]
        · simp [stemPaint,Nat.not_lt.mpr lo,odd]
      rw [move]
      exact .white n (n+1) lo odd (by omega) (by omega)

private theorem stem_stutter {pre H o a} (v : StemReady pre H o a) (legal : a.top ≤ H)
    (eh : H%2 = 0) (skip : ¬ (o = .unused ∧ a.top = H)) :
    (putAxis a false).top ≤ H ∧ StemView pre o (putAxis a false) ∧
      StemReady pre H o (putAxis (putAxis a false) true) := by
  cases v with
  | black _ => change H+1 ≤ H at legal; omega
  | unused n lo odd =>
    have notLast : n+1 ≠ H := fun eq => skip ⟨rfl,eq⟩
    change n+1 ≤ H at legal
    have b : putAxis (axis n (stemPaint pre none)) false = axis (n+1) (stemPaint pre none) := by
      apply axis_put (fun _ _ => rfl); simp [stemPaint,Nat.not_lt.mpr lo,odd]
    rw [b]
    have w : putAxis (axis (n+1) (stemPaint pre none)) true = axis (n+2) (stemPaint pre none) := by
      apply axis_put (fun _ _ => rfl)
      simp [stemPaint,show ¬ n+1 < pre.length by omega,show (n+1)%2 = 0 by omega]
    rw [w]
    exact ⟨by change n+2 ≤ H; omega,⟨n+1,none,by omega,by simp,rfl⟩,
      .unused (n+2) (by omega) (by omega)⟩
  | white k n base odd used even =>
    change n+1 ≤ H at legal
    have b : putAxis (axis n (stemPaint pre (some k))) false =
        axis (n+1) (stemPaint pre (some k)) := by
      apply axis_put (fun _ _ => rfl)
      simp [stemPaint,show ¬ n < pre.length by omega,Nat.le_of_lt used,even]
    rw [b]
    have w : putAxis (axis (n+1) (stemPaint pre (some k))) true =
        axis (n+2) (stemPaint pre (some k)) := by
      apply axis_put (fun _ _ => rfl)
      simp [stemPaint,show ¬ n+1 < pre.length by omega,show k ≤ n+1 by omega,
        show (n+1)%2 = 1 by omega]
    rw [w]
    exact ⟨by change n+2 ≤ H; omega,⟨n+1,some k,by omega,by simp [base,odd],rfl⟩,
      .white k (n+2) base odd (by omega) (by omega)⟩

private structure StepResult (m : Model) (s : Columns) (o : Reserve) (p : Pos)
    (c : Col) (x : Bool) : Prop where
  free : Free p c
  ready : Ready m (moved m s c x) (spent m o c x) (play p c x)
  oldMask : View m (moved m s c x) (FullMask m s) (spent m o c x) (play p c x)

private theorem explicit_step {m s o p c x} (v : Ready m s o p) (fits : m.d ≤ p.h)
    (even : p.h%2 = 0) (ok : explicit m s o c)
    (last : m.stem = some c → x = false → (p.col c).top = p.h) : StepResult m s o p c x := by
  by_cases tall : m.stem = some c
  · have unused : o = .unused := by simpa [explicit,tall] using ok
    subst o
    obtain ⟨legal,after⟩ := stem_explicit (v.tall c tall) (v.cap c) even x (last tall)
    have next : Ready m (moved m s c x) (spent m .unused c x) (play p c x) := by
      refine ⟨play_preserves_cap legal v.cap x,?_,?_⟩
      · intro z hz
        have ne : z ≠ c := fun eq => hz (eq ▸ tall)
        simpa [moved,tall,play,ne] using v.ord z hz
      · intro z hz
        have eq : z = c := Option.some.inj (hz.symm.trans tall)
        subst z
        simpa [spent,tall,play] using after
    exact ⟨legal,next,by simpa [moved,tall] using next.view⟩
  · have lt : (s c).length < m.d := by simpa [explicit,tall] using ok
    have u := v.ord c tall
    have base : p.col c = axis (s c).length (ordPaint (s c)) := by
      have h := u.image
      rwa [u.short lt] at h
    have legal : Free p c := by unfold Free; rw [base]; change (s c).length+1 ≤ _; omega
    have changed : (play p c x).col c = axis ((s c)++[x]).length (ordPaint ((s c)++[x])) := by
      simpa only [play,↓reduceIte,base] using ord_play_base (s c) x
    have next : Ready m (moved m s c x) (spent m o c x) (play p c x) := by
      refine ⟨play_preserves_cap legal v.cap x,?_,?_⟩
      · intro z hz
        by_cases eq : z = c
        · subst z; rw [changed]; simpa [moved,tall,putWord] using ord_at_base m.d ((s c)++[x])
        · simpa [moved,tall,putWord,play,eq] using v.ord z hz
      · intro z hz
        have ne : z ≠ c := fun eq => tall (eq ▸ hz)
        simpa [spent,tall,play,ne] using v.tall z hz
    refine ⟨legal,next,⟨?_,next.view.tall⟩⟩
    intro z hz
    have curr := next.view.ord z hz
    by_cases eq : z = c
    · subst z
      -- The move can fill this column, but it cannot put a tail above it.
      refine ⟨curr.base,?_,curr.image⟩
      intro extra
      simp [moved,tall,putWord,changed,axis] at extra
    · exact curr.changeMask (by simp [FullMask,moved,tall,putWord,eq])

private abbrev UsesRow (m : Model) (s : Columns) (o : Reserve) (p : Pos) (c : Col) :=
  if m.stem = some c then o = .unused ∧ (p.col c).top = p.h else (s c).length < m.d

private theorem stutter_step {m s o p c} (v : Ready m s o p) (cap : ∀ z, (s z).length ≤ m.d)
    (ed : m.d%2 = 0) (eh : p.h%2 = 0) (legal : Free p c) (skip : ¬ UsesRow m s o p c) :
    Free (play p c false) c ∧ View m s (FullMask m s) o (play p c false) ∧
      Ready m s o (play (play p c false) c true) := by
  let b := play p c false
  let w := play b c true
  have sameB (z : Col) (ne : z ≠ c) : b.col z = p.col z := by simp [b,play,ne]
  have sameW (z : Col) (ne : z ≠ c) : w.col z = p.col z := by simp [w,b,play,ne]
  have hitB : b.col c = putAxis (p.col c) false := by simp [b,play]
  have hitW : w.col c = putAxis (putAxis (p.col c) false) true := by simp [w,b,play]
  change Free b c ∧ View m s (FullMask m s) o b ∧ Ready m s o w
  suffices h : Free b c ∧
      (∀ z, m.stem ≠ some z → OrdView m.d (s z) (FullMask m s z) (b.col z) ∧
        OrdReady m.d (s z) (w.col z)) ∧
      (∀ z, m.stem = some z → StemView m.pre o (b.col z) ∧ StemReady m.pre p.h o (w.col z)) by
    exact ⟨h.1,⟨fun z hz => (h.2.1 z hz).1,fun z hz => (h.2.2 z hz).1⟩,
      ⟨play_preserves_cap h.1 (play_preserves_cap legal v.cap false) true,
       fun z hz => (h.2.1 z hz).2,fun z hz => (h.2.2 z hz).2⟩⟩
  by_cases tall : m.stem = some c
  · have noLast : ¬ (o = .unused ∧ (p.col c).top = p.h) := by simpa [UsesRow,tall] using skip
    obtain ⟨room,mid,after⟩ := stem_stutter (v.tall c tall) legal eh noLast
    refine ⟨by change (b.col c).top ≤ p.h; rwa [hitB],?_,?_⟩
    · intro z hz
      have ne : z ≠ c := fun e => hz (e ▸ tall)
      rw [sameB z ne,sameW z ne]; exact ⟨v.view.ord z hz,v.ord z hz⟩
    · intro z hz
      have eq : z = c := Option.some.inj (hz.symm.trans tall)
      subst z; rw [hitB,hitW]; exact ⟨mid,after⟩
  · have full : (s c).length = m.d := by
      have bound := cap c
      simp [UsesRow,tall] at skip
      omega
    obtain ⟨room,mid,after⟩ := ord_stutter (v.ord c tall) full ed eh legal
    refine ⟨by change (b.col c).top ≤ p.h; rwa [hitB],?_,?_⟩
    · intro z hz
      by_cases eq : z = c
      · subst z; rw [hitB,hitW]; exact ⟨mid.changeMask (fun h => ⟨tall,h⟩),after⟩
      · rw [sameB z eq,sameW z eq]; exact ⟨v.view.ord z hz,v.ord z hz⟩
    · intro z hz
      have ne : z ≠ c := fun eq => tall (eq ▸ hz)
      rw [sameB z ne,sameW z ne]; exact ⟨(v.tall z hz).view,v.tall z hz⟩


private theorem axis_stack (n : Nat) (f : Nat → Bool) : Stack (axis n f) := by
  refine ⟨by exact Nat.zero_lt_succ _,rfl,?_,?_⟩
  · intro r pos below
    cases r with
    | zero => omega
    | succ y =>
      change y+1 < n+1 at below
      exact ⟨f y,axis_cell.mpr ⟨by omega,rfl⟩⟩
  · intro r high
    change n+1 ≤ r at high
    cases r with
    | zero => omega
    | succ y => simp [axis,show ¬ y < n by omega]

private theorem ready_stacks {m s o p} (v : Ready m s o p) (c : Col) : Stack (p.col c) := by
  by_cases tall : m.stem = some c
  · obtain ⟨_,_,_,_,eq⟩ := (v.view.tall c tall).image
    rw [eq]; apply axis_stack
  · rw [(v.ord c tall).image]; apply axis_stack

private theorem tails_of_ready {m s o p} (v : Ready m s o p) (ordinary : m.stem = none)
    (ed : m.d%2 = 0) : VerticalTails (toBoard6 m.d s) (Complete.posToBoard6 p) := by
  have u (c : Col) := v.ord c (by simp [ordinary])
  refine ⟨fun c => (u c).base,?_,?_,?_⟩
  · intro c lt
    change (s c).length < (p.col c).top-1 at lt
    have full := ((u c).extra lt).2
    have ev := ((u c).paired).resolve_left (by omega)
    exact ⟨full ▸ ed,ev⟩
  · intro c y lt
    change y < (s c).length at lt
    change decide ((p.col c).read (y+1) = .stone false) = (decide (y < (s c).length) && !color (s c) y)
    have bound := (u c).base
    rw [(u c).image]
    simp [axis,ordPaint,lt,show y < (p.col c).top-1 by omega]
  · intro c y lo hi
    change (s c).length ≤ y at lo
    change y < (p.col c).top-1 at hi
    change decide ((p.col c).read (y+1) = .stone false) = _
    rw [(u c).image]
    simp [axis,hi,ordPaint,Nat.not_lt.mpr lo]

private theorem some_orientation {b : Board6} (M : CrossPairing b) :
    ∃ o, ValidOrient b M o := by
  refine ⟨fun c => decide ((M.partner c).val < c.val),fun c odd => ?_⟩
  have ne : (M.partner c).val ≠ c.val := fun eq => M.partner_ne c odd (Fin.ext eq)
  dsimp only
  rw [M.partner_invol c odd]
  by_cases lt : c.val < (M.partner c).val <;> simp [lt] <;> omega

private theorem leaf_closes {p : Pos} (st : ∀ c, Stack (p.col c)) (cap : ∀ c, (p.col c).top ≤ p.h+1)
    (nb : ¬ Four p false) {M : CrossPairing (Complete.posToBoard6 p)}
    (cert : PairLeafProp p.h (Complete.posToBoard6 p) M) : WWin false p := by
  by_cases white : Four p true
  · exact .terminal white nb
  by_cases free : ∃ c, Free p c
  · exact Complete.pairleaf_implies_wwin ⟨nb,white,free⟩ cert.1 st ⟨M,cert⟩
  have full (c : Col) : (Complete.posToBoard6 p).ht c = p.h := by
    have b := cap c
    have e : ¬ (p.col c).top ≤ p.h := fun h => free ⟨c,h⟩
    change (p.col c).top-1 = p.h
    omega
  obtain ⟨o,valid⟩ := some_orientation M
  have bridge := (Complete.board6_pos_bridge p (fun c => ⟨st c,by have := cap c; omega⟩)).1
  apply False.elim (white (bridge.mpr ?_))
  apply hasFour_mono _ (cert.2.2 o valid).1
  intro c y h
  rcases h with old | ⟨lo,hi,_⟩ | ⟨⟨odd,_⟩,_⟩
  · exact old
  · rw [full] at lo; omega
  · rw [full,cert.1] at odd; contradiction

/-- Starting the static pairing after pre-playing complete BW groups in
even-height columns is sound on the actual physical board. -/
theorem pairLeaf_with_completed_tails {b : Board6} {M : CrossPairing b} {p : Pos}
    (pl : PairLeafProp p.h b M) (tails : VerticalTails b (Complete.posToBoard6 p))
    (stacks : ∀ c, Stack (p.col c)) (cap : ∀ c, (p.col c).top ≤ p.h+1)
    (safe : ¬ Four p false) : WWin false p := by
  have bnd (c : Col) : (p.col c).top-1 ≤ p.h := by have := cap c; omega
  have bridge := (Complete.board6_pos_bridge p (fun c => ⟨stacks c,bnd c⟩)).2
  exact leaf_closes stacks cap safe (pairLeaf_vertical_tails tails pl bnd
    (fun b4 => safe (bridge.mpr b4)))

private theorem physical_leaf {m s o p atK partner} (v : Ready m s o p) (ord : m.stem = none)
    (cap : ∀ c, (s c).length ≤ m.d) (ed : m.d%2 = 0) (eh : p.h%2 = 0)
    (minH : (if atK then m.d else m.d+2) ≤ p.h) (nb : ¬ Four p false)
    (leaf : leafCheck m.d atK s partner = true) : WWin false p := by
  obtain ⟨M,pl⟩ := leaf_height leaf cap ed eh minH
  exact pairLeaf_with_completed_tails pl (tails_of_ready v ord ed) (ready_stacks v) v.cap nb

/-- Each round consumes two real holes, including rounds that keep the same
table index. A full drawn board cannot produce either a legal branch or a win. -/
private theorem round_induction (I : Pos → Prop)
    (step : ∀ p, I p → ¬ Four p false → ¬ Four p true →
      WWin false p ∨ ((∃ c, Free p c) ∧ ∀ c, Free p c →
        ∃ e, Free (play p c false) e ∧ ¬ Four (play p c false) false ∧
          (Four (play (play p c false) e true) true ∨ I (play (play p c false) e true)))) :
    ∀ p, I p → ¬ Four p false → WWin false p := by
  suffices finish : ∀ n p, holes p = n → I p → ¬ Four p false → WWin false p from
    fun p => finish (holes p) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p measure valid safe
    by_cases white : Four p true
    · exact .terminal white safe
    obtain closed | ⟨free,all⟩ := step p valid safe white
    · exact closed
    apply WWin.black ⟨safe,white,free⟩
    intro c legal
    obtain ⟨e,room,safeB,out⟩ := all c legal
    have noW : ¬ Four (play p c false) true := fun win => white (other_before (x := true) win)
    apply WWin.white ⟨safeB,noW,e,room⟩ e room
    have safeW : ¬ Four (play (play p c false) e true) false :=
      fun win => safeB (other_before (x := false) win)
    rcases out with win | next
    · exact .terminal win safeW
    · apply ih _ _ _ rfl next safeW
      have hb := holes_play legal false
      have hw := holes_play room true
      omega

private def Member (m : Model) (ns : Array LiftCertNode) (H : Nat) (p : Pos) : Prop :=
  p.h = H ∧ ∃ i : Fin ns.size, Ready m (decodeCeilingKey m.d ns[i].key) ns[i].reserve p

private theorem member_at {m ns H p j s o} (height : p.h = H)
    (ok : points m ns j s o = true) (cap : ∀ c, (s c).length ≤ m.d) (v : Ready m s o p) :
    Member m ns H p := by
  obtain ⟨i,_,board,res⟩ := points_spec ok cap
  refine ⟨height,i,?_⟩
  rw [board,res]
  exact v

private theorem row_fields {m atK rb ns row} (ok : rowOK m atK rb ns row = true) :
    let s := decodeCeilingKey m.d row.key
    (∀ c, (s c).length ≤ m.d) ∧
    match row.instructions with
    | .pairLeaf p => m.stem = none ∧ leafCheck m.d atK s p = true
    | .replies f => (∃ c, explicit m s row.reserve c) ∧ SafeWindows m s (FullMask m s) row.reserve ∧
        ∀ c, branchOK m ns s row.reserve c (f c) = true := by
  simp only [rowOK,rowOKWith,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.2.1,?_⟩
  rcases row with ⟨key,ins,owner⟩
  cases ins <;> simpa [branchOK] using ok.2

private theorem table_strategy {m ns H atK rb}
    (fits : m.d ≤ H) (ed : m.d%2 = 0) (eh : H%2 = 0) (valid : ValidStem m)
    (leafMin : m.stem = none → (if atK then m.d else m.d+2) ≤ H)
    (rows : ∀ i : Fin ns.size, rowOK m atK rb ns ns[i] = true) :
    ∀ p, Member m ns H p → ¬ Four p false → WWin false p := by
  apply round_induction
  intro p mem safe nw
  obtain ⟨height,i,v⟩ := mem
  let row := ns[i]
  let s := decodeCeilingKey m.d row.key
  let o := row.reserve
  change Ready m s o p at v
  obtain ⟨cap,rule⟩ := row_fields (rows i)
  change ∀ c, (s c).length ≤ m.d at cap
  change (match row.instructions with
    | .pairLeaf f => m.stem = none ∧ leafCheck m.d atK s f = true
    | .replies f => (∃ c, explicit m s o c) ∧ SafeWindows m s (FullMask m s) o ∧
        ∀ c, branchOK m ns s o c (f c) = true) at rule
  cases ins : row.instructions with
  | pairLeaf partner =>
    rw [ins] at rule
    exact .inl (physical_leaf v rule.1 cap ed (height ▸ eh) (height ▸ leafMin rule.1) safe rule.2)
  | replies f =>
    rw [ins] at rule
    obtain ⟨⟨c₀,can⟩,before,branches⟩ := rule
    have evp : p.h%2 = 0 := height ▸ eh
    have dp : m.d ≤ p.h := height ▸ fits
    right
    refine ⟨⟨c₀,(explicit_step (x := true) v dp evp can (by simp)).free⟩,?_⟩
    intro c legal
    have noW : ¬ Four (play p c false) true := fun win => nw (other_before (x := true) win)
    by_cases uses : UsesRow m s o p c
    · have canB : explicit m s o c := by
        by_cases tall : m.stem = some c <;> simp_all [explicit,UsesRow]
      have last : m.stem = some c → false = false → (p.col c).top = p.h := by
        intro tall _; exact (show o = .unused ∧ _ from by simpa [UsesRow,tall] using uses).2
      have b := explicit_step (x := false) v dp evp canB last
      have hbranch := branches c
      simp only [branchOK,branchOKWith,ite_eq_left canB] at hbranch
      cases entry : f c with
      | none => simp [entry] at hbranch
      | some reply =>
        obtain ⟨e,z⟩ := reply
        simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at hbranch
        obtain ⟨⟨checked,canW⟩,out⟩ := hbranch
        have midCap := moved_cap cap canB false
        have safeB := safe_without_white b.oldMask midCap ed valid checked noW
        have w := explicit_step (x := true) b.ready dp evp canW (by simp)
        refine ⟨e,w.free,safeB,?_⟩
        cases z with
        | win => exact .inl (fixed_win w.ready (of_decide_eq_true out))
        | node j => exact .inr (member_at height out (moved_cap midCap canW true) w.ready)
    · obtain ⟨room,mid,after⟩ := stutter_step v cap ed evp legal uses
      exact ⟨c,room,safe_without_white mid cap ed valid before noW,
        .inr ⟨height,i,after⟩⟩


private theorem root_fields {m atK s ns} (ok : rootChecks m atK s ns = true) :
    ((∀ c, (s c).length ≤ m.d) ∧ ¬ WinBelow (m.d+3) (known m s false) ∧
      ¬ WinBelow (m.d+3) (known m s true)) ∧ points m ns 0 s .unused = true ∧
      ∀ i : Fin ns.size, rowOK m atK (balance s) ns ns[i] = true := by
  obtain ⟨⟨hdr,root⟩,rows⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  exact ⟨of_decide_eq_true hdr,root,fun i => Array.all_eq_true.mp rows i.val i.isLt⟩

private theorem pure_ready {K H s} (fits : K ≤ H) (cap : ∀ c, (s c).length ≤ K) :
    Ready ⟨K,none,[]⟩ s .unused (pureAirPos H s) := by
  refine ⟨fun c => ?_,fun c _ => ord_at_base K (s c),by simp⟩
  change (s c).length+1 ≤ H+1
  have := cap c; omega

private theorem pure_four_below {K H x s} (cap : ∀ c, (s c).length ≤ K)
    (win : Four (pureAirPos H s) x) : WinBelow (K+3) (known ⟨K,none,[]⟩ s x) := by
  obtain ⟨a,r,cells⟩ := (four_lines ..).mp win
  have inWord (i : Fin 4) : InWord (s (a.col i)) (r+a.dy i) x := by
    obtain ⟨lo,col⟩ := axis_cell.mp (cells i).2
    exact ⟨lo,by simpa [ordPaint,lo] using col⟩
  have start := (inWord 0).1
  have bound := cap (a.col 0)
  refine ⟨⟨r,by omega⟩,a,fun i => ?_⟩
  have lo := (inWord i).1
  have hi := cap (a.col i)
  exact ⟨by change r+a.dy i < K+3; omega,inWord i⟩

theorem ceiling_root_nonterminal {K atK s ns} (ok : checkCeilingCert K atK s ns = true)
    (H : Nat) : ¬ Four (pureAirPos H s) false ∧ ¬ Four (pureAirPos H s) true := by
  have h := (root_fields (Bool.and_eq_true_iff.mp ok).2).1
  exact ⟨fun win => h.2.1 (pure_four_below h.1 win),fun win => h.2.2 (pure_four_below h.1 win)⟩

/-- Sound at every finite even real height in the certificate's chosen range. -/
theorem ceiling_cert_sound {K H : Nat} {requireAtK : Bool} {rootCols : Columns}
    {nodes : Array LiftCertNode} (checked : checkCeilingCert K requireAtK rootCols nodes = true)
    (even : H%2 = 0) (height : (if requireAtK then K else K+2) ≤ H) :
    SW.WWin false (pureAirPos H rootCols) := by
  have ⟨hdr,root⟩ := Bool.and_eq_true_iff.mp checked
  have ed := (of_decide_eq_true hdr).2.2.1
  obtain ⟨⟨cap,_,_⟩,idx,rows⟩ := root_fields root
  have fits : K ≤ H := by cases requireAtK <;> simp_all <;> omega
  have valid : ValidStem ⟨K,none,[]⟩ := ⟨by simp,by simp⟩
  exact table_strategy fits ed even valid (fun _ => height) rows _
    (member_at rfl idx cap (pure_ready fits cap)) (ceiling_root_nonterminal checked H).1

private theorem tall_ready {d H s t pre j}
    (cap : ∀ c, (ordinaryRoot ⟨d,some t,pre⟩ s c).length ≤ d)
    (fits : d ≤ H) (room : pre.length+2*j+1 ≤ H) (odd : pre.length%2 = 1) :
    Ready ⟨d,some t,pre⟩ (ordinaryRoot ⟨d,some t,pre⟩ s) .unused
      (tallColExtendedPos H s t pre j) := by
  constructor
  · intro c
    by_cases eq : c = t
    · subst c; simp [tallColExtendedPos,axis]; omega
    · have ne := Ne.symm eq
      have small : (s c).length ≤ d := by simpa [ordinaryRoot,ne] using cap c
      simp [tallColExtendedPos,eq,pureAirPos,axis]; omega
  · intro c hc
    have ne : c ≠ t := fun eq => hc (eq ▸ rfl)
    simpa [tallColExtendedPos,ne,ordinaryRoot,Ne.symm ne,pureAirPos] using ord_at_base d (s c)
  · intro c hc
    have eq : c = t := (Option.some.inj hc).symm
    subst c
    simpa [tallColExtendedPos] using (StemReady.unused (pre := pre) (H := H)
      (pre.length+2*j) (by omega) (by omega))

/-- Both the initial odd stem length and the even physical board height are
universally quantified. An ordinary column can be on either side of the stem. -/
theorem tallcol_cert_sound {d q : Nat} {tallCol : Col} {rootCols : Columns}
    {prefixColors : List Bool} {nodes : Array LiftCertNode}
    (checked : checkTallColCert d q tallCol rootCols prefixColors nodes = true)
    (j H : Nat) (even : H%2 = 0) (height : max d (q+2*j+1) ≤ H) :
    SW.WWin false (tallColExtendedPos H rootCols tallCol prefixColors j) := by
  let m : Model := ⟨d,some tallCol,prefixColors⟩
  let s := ordinaryRoot m rootCols
  let p := tallColExtendedPos H rootCols tallCol prefixColors j
  have ⟨hdr,root⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,_,ed,len,pbound,prefixOK⟩ := of_decide_eq_true hdr
  obtain ⟨⟨cap,_,_⟩,idx,rows⟩ := root_fields root
  have fits : d ≤ H := Nat.le_trans (Nat.le_max_left ..) height
  have room := Nat.le_trans (Nat.le_max_right ..) height
  have v : Ready m s .unused p := tall_ready cap fits (by omega) prefixOK.2.1
  have valid : ValidStem m := ⟨fun _ _ => prefixOK,by change prefixColors.length ≤ d+3; omega⟩
  apply table_strategy (m := m) (atK := false) fits ed even valid (by simp [m]) rows p
    (member_at rfl idx cap v)
  -- At the root all five ordinary columns end at or below d. This also
  -- establishes Black safety when the long initial stem already wins for White.
  obtain ⟨i,_,board,owner⟩ := points_spec idx cap
  have rule := (row_fields (rows i)).2
  change decodeCeilingKey m.d nodes[i].key = s at board
  change (match nodes[i].instructions with
    | .pairLeaf f => m.stem = none ∧ leafCheck m.d false (decodeCeilingKey m.d nodes[i].key) f = true
    | .replies f =>
      (∃ c, explicit m (decodeCeilingKey m.d nodes[i].key) nodes[i].reserve c) ∧
      SafeWindows m (decodeCeilingKey m.d nodes[i].key) (FullMask m (decodeCeilingKey m.d nodes[i].key))
        nodes[i].reserve ∧
      ∀ c, branchOK m nodes (decodeCeilingKey m.d nodes[i].key) nodes[i].reserve c (f c) = true) at rule
  rw [board,owner] at rule
  cases ins : nodes[i].instructions with
  | pairLeaf f => rw [ins] at rule; cases rule.1
  | replies f =>
    rw [ins] at rule
    apply window_safe v.view cap valid rule.2.1
    intro c r high cells
    obtain ⟨k,hk⟩ := ordinary_in_horizontal m.stem c
    let z := (Line.hz c).col k
    have ne : z ≠ tallCol := fun eq => hk (by change some tallCol = some z; rw [eq])
    have lo := (cells k).2
    change (p.col z).read (r+1) = .stone false at lo
    have stone : (axis (rootCols z).length (ordPaint (rootCols z))).read (r+1) = .stone false := by
      simpa [p,tallColExtendedPos,ne,pureAirPos] using lo
    have lt := (axis_cell.mp stone).1
    have bound : (rootCols z).length ≤ d := by simpa [ordinaryRoot,Ne.symm ne] using cap z
    change d < r at high
    omega

/-- Count the stones in the six finite columns, including zero-height ones. -/
def ceilingStoneCount (s : Columns) : Nat :=
  (s 0).length + (s 1).length + (s 2).length + (s 3).length + (s 4).length + (s 5).length

private theorem count_putWord (s : Columns) (c : Col) (x : Bool) :
    ceilingStoneCount (putWord s c x) = ceilingStoneCount s + 1 := by
  have six : ∀ k : Col, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide
  rcases six c with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ceilingStoneCount,putWord] <;> omega

private theorem count_bounded {s : Columns} {K : Nat} (cap : ∀ c, (s c).length ≤ K) :
    ceilingStoneCount s ≤ 6*K := by
  unfold ceilingStoneCount
  have h0 := cap 0; have h1 := cap 1; have h2 := cap 2
  have h3 := cap 3; have h4 := cap 4; have h5 := cap 5
  omega

/-- Every accepted explicit node edge has a valid index and adds exactly two
stones below the ceiling. This rules out cycles independently of row ordering. -/
theorem ceiling_node_progress {K atK s ns} (ok : checkCeilingCert K atK s ns = true)
    (i : Fin ns.size) {f c e j} (ins : ns[i].instructions = .replies f)
    (entry : f c = some (e,.node j)) :
    ∃ hj : j < ns.size,
      ceilingStoneCount (decodeCeilingKey K ns[j].key) =
        ceilingStoneCount (decodeCeilingKey K ns[i].key) + 2 ∧
      ceilingStoneCount (decodeCeilingKey K ns[j].key) ≤ 6*K := by
  let m : Model := ⟨K,none,[]⟩
  let w := decodeCeilingKey K ns[i].key
  let o := ns[i].reserve
  have rows := (root_fields (Bool.and_eq_true_iff.mp ok).2).2.2
  obtain ⟨cap,rules⟩ := row_fields (rows i)
  rw [ins] at rules
  have h : branchOK m ns w o c (f c) = true := rules.2.2 c
  have legal : explicit m w o c := by
    by_cases le : explicit m w o c
    · exact le
    · simp [branchOK,branchOKWith,le,entry] at h
  simp only [branchOK,branchOKWith,ite_eq_left legal,entry,Bool.and_eq_true,decide_eq_true_eq] at h
  have cap' := moved_cap (moved_cap cap legal false) h.1.2 true
  obtain ⟨idx,hi,key,_⟩ := points_spec h.2 cap'
  subst j
  refine ⟨idx.isLt,?_,?_⟩
  · change ceilingStoneCount (decodeCeilingKey m.d ns[idx].key) = ceilingStoneCount w + 2
    rw [key]
    simp [m,moved,count_putWord,Nat.add_assoc]
  · change ceilingStoneCount (decodeCeilingKey m.d ns[idx].key) ≤ 6*K
    rw [key]
    exact count_bounded cap'

/-- The input prefix is literal. Above it the first new stone is Black on
the even physical row q+1, followed by White on the next odd row. -/
theorem tallColExtendedPos_read {H : Nat} {s : Columns} {t : Col} {pre : List Bool} {j y : Nat}
    (occupied : y < pre.length+2*j) :
    ((tallColExtendedPos H s t pre j).col t).read (y+1) =
      .stone (if hy : y < pre.length then pre[y] else decide (y%2 = 0)) := by
  by_cases low : y < pre.length <;> simp [tallColExtendedPos,axis,stemPaint,color,occupied,low]

theorem tallColExtendedPos_alternating {H : Nat} {s : Columns} {t : Col}
    {pre : List Bool} {j r : Nat}
    (alternates : ∀ y : Fin pre.length, pre[y.val] = decide (y.val%2 = 0))
    (pos : 0 < r) (occupied : r ≤ pre.length+2*j) :
    ((tallColExtendedPos H s t pre j).col t).read r = .stone (decide (r%2 = 1)) := by
  have e : r-1+1 = r := by omega
  have h := tallColExtendedPos_read (H := H) (s := s) (t := t) (pre := pre) (j := j)
    (y := r-1) (by omega)
  rw [e] at h
  rw [h]
  have par : ((r-1)%2 = 0) ↔ r%2 = 1 := by omega
  split
  next low => rw [alternates ⟨r-1,low⟩]; simp [par]
  next => simp [par]

theorem ceiling_tree_of_blocks {K H n : Nat} {requireAtK : Bool} {rootCols : Columns}
    {t : LiftTree n} (hdr : ceilingHeaderOK K rootCols t = true) (lengths : List Nat)
    (cover : n ≤ lengths.sum) (blocks : CeilingBlocksOK K requireAtK rootCols t 0 lengths)
    (even : H % 2 = 0) (height : (if requireAtK then K else K + 2) ≤ H) :
    SW.WWin false (pureAirPos H rootCols) :=
  ceiling_cert_sound (ceilingBlocks_all_ok hdr lengths cover blocks) even height

theorem tallcol_tree_of_blocks {d q n : Nat} {tallCol : Col} {rootCols : Columns}
    {prefixColors : List Bool} {t : LiftTree n}
    (hdr : tallcolHeaderOK d q tallCol rootCols prefixColors t = true) (lengths : List Nat)
    (cover : n ≤ lengths.sum) (blocks : TallColBlocksOK d tallCol prefixColors rootCols t 0 lengths)
    (j H : Nat) (even : H % 2 = 0) (height : max d (q + 2 * j + 1) ≤ H) :
    SW.WWin false (tallColExtendedPos H rootCols tallCol prefixColors j) :=
  tallcol_cert_sound (tallcolBlocks_all_ok hdr lengths cover blocks) j H even height

#print axioms LiftTree.lookup_rows
#print axioms LiftTree.size_rows
#print axioms checkCeilingCert
#print axioms checkTallColCert
#print axioms ceilingBlocks_all_ok
#print axioms tallcolBlocks_all_ok
#print axioms ceiling_tree_of_blocks
#print axioms tallcol_tree_of_blocks
#print axioms ceiling_cert_sound
#print axioms tallcol_cert_sound

end PairLeaf180.AllEven


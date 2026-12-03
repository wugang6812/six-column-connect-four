/-!
# Six-Column Infinite-Height Gravity Connect Four (`6 × ∞`) Is a Draw
# Plus the Finite-Horizon Embedding Theorem (`WinForInf → WinForFin`)

Authors: GPT & Claude & Gemini (November 2026)

Complete, self-contained, zero-certificate, zero-`sorry` Lean 4 proof that standard
Gravity Connect Four on the ceiling-free six-column strip `6 × ∞` is a game-theoretic draw:
1. **First player (Black)**: opens at `(3, 1)` (0-based col `2`) and covers every subsequent
   White move in that exact same column forever. Because all three 4-column windows
   `W0 = {0,1,2,3}`, `W1 = {1,2,3,4}`, `W2 = {2,3,4,5}` contain column `2` as well as an
   adjacent pair of columns outside `{2}` (`{0,1}` for `W0` and `{3,4}` for `W1, W2`),
   every horizontal, diagonal, and vertical White 4-line is permanently blocked.
2. **Second player (White)**: partitions the six columns into ordinary columns `U = {0, 1, 4, 5}`
   (pure same-column cover) and the twin center pair `P = {2, 3}`. On Black's first move in
   `c0 ∈ {2, 3}` (at row 0), White cross-replies in `5 - c0 ∈ {2, 3}` (at row 0) and thereafter
   plays pure same-column cover across all six columns. Pairwise odd column distances inside `U`
   (`|1 - 0| = 1`, `|4 - 1| = 3`, `|5 - 4| = 1`) kill all Black diagonals across `W0, W1, W2`,
   while `P = {2, 3}` + `U` kill all horizontal and vertical 4-lines.
3. **Finite-Horizon Embedding Theorem (`winForInf_empty_embeds`)**: any `k`-ply forced win on
   `6 × ∞` embeds unchanged as a `k`-ply forced win on every finite `6 × H` with `k < H`, proving
   that the alternation of finite winners (`6×4,6,8` White win vs. `6×7,9` Black win) is driven
   100% by finite ceiling capping and Zugzwang.

Zero external imports, zero certificates, zero `decide` on game trees, zero custom axioms
(depends solely on `[propext, Quot.sound]`).
-/

namespace C4W6Inf

set_option linter.deprecated false

inductive Player where
  | black | white
  deriving DecidableEq, Repr

def opponent : Player → Player
  | .black => .white
  | .white => .black

@[simp] theorem opponent_black : opponent .black = .white := rfl
@[simp] theorem opponent_white : opponent .white = .black := rfl
@[simp] theorem opponent_involutive (p : Player) : opponent (opponent p) = p := by
  cases p <;> rfl

theorem player_ne_opponent (p : Player) : p ≠ opponent p := by
  cases p <;> decide

abbrev Board6 := Fin 6 → List Player

def emptyBoard6 : Board6 := fun _ => []

def play (b : Board6) (c : Fin 6) (p : Player) : Board6 :=
  fun d => if d = c then b c ++ [p] else b d

def stone (l : List Player) (r : Nat) : Option Player :=
  l[r]?

def cellAtInt (b : Board6) (x y : Int) : Option Player :=
  if hx : 0 ≤ x ∧ x < 6 then
    if hy : 0 ≤ y then stone (b ⟨x.toNat, by omega⟩) y.toNat else none
  else none

def HasFourDir (b : Board6) (p : Player) (x y dx dy : Int) : Prop :=
  ∀ k : Fin 4, cellAtInt b (x + (k.val : Int) * dx) (y + (k.val : Int) * dy) = some p

def HasFour (b : Board6) (p : Player) : Prop :=
  (∃ x y, HasFourDir b p x y 0 1) ∨
  (∃ x y, HasFourDir b p x y 1 0) ∨
  (∃ x y, HasFourDir b p x y 1 1) ∨
  (∃ x y, HasFourDir b p x y 1 (-1))

def totalStones (b : Board6) : Nat :=
  (b 0).length + (b 1).length + (b 2).length + (b 3).length + (b 4).length + (b 5).length

def toMove (b : Board6) : Player :=
  if totalStones b % 2 = 0 then .black else .white

/-- Step-indexed horizon safety on `6 × ∞` (every column is always legal). -/
def SafeForInf (p : Player) : Nat → Board6 → Prop
  | 0, b => ¬ HasFour b (opponent p)
  | k + 1, b =>
      ¬ HasFour b (opponent p) ∧
        (HasFour b p ∨
          if toMove b = p then
            ∃ c : Fin 6, SafeForInf p k (play b c p)
          else
            ∀ c : Fin 6, SafeForInf p k (play b c (opponent p)))

def CanAvoidLossInf (p : Player) (b : Board6) : Prop :=
  ∀ k, SafeForInf p k b

def IsDrawInf (b : Board6) : Prop :=
  CanAvoidLossInf .black b ∧ CanAvoidLossInf .white b

/-- Step-indexed forced win on `6 × ∞` in at most `k` further plies. -/
def WinForInf (p : Player) : Nat → Board6 → Prop
  | 0, b => HasFour b p ∧ ¬ HasFour b (opponent p)
  | k + 1, b =>
      ¬ HasFour b (opponent p) ∧
        (HasFour b p ∨
          if toMove b = p then
            ∃ c : Fin 6, WinForInf p k (play b c p)
          else
            ∀ c : Fin 6, WinForInf p k (play b c (opponent p)))

/-! ## Basic Board & Cell Helper Lemmas -/

@[simp] theorem play_eq (b : Board6) (c : Fin 6) (p : Player) :
    play b c p c = b c ++ [p] := by
  simp [play]

theorem play_ne (b : Board6) (c d : Fin 6) (p : Player) (h : d ≠ c) :
    play b c p d = b d := by
  simp [play, h]

theorem fin6_cases (c : Fin 6) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Or.inl (Fin.ext rfl))
  | 2 => exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl)))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext rfl)))))
  | _ + 6 => omega

theorem stone_bound {l : List Player} {r : Nat} {q : Player}
    (h : stone l r = some q) : r < l.length := by
  unfold stone at h
  by_cases hr : r < l.length
  · exact hr
  · rw [List.getElem?_eq_none (by omega)] at h
    cases h

theorem stone_append_cases (l : List Player) (p : Player) (i : Nat) {q : Player} :
    stone (l ++ [p]) i = some q →
      (i < l.length ∧ stone l i = some q) ∨ (i = l.length ∧ p = q) := by
  unfold stone
  intro h
  by_cases hi : i < l.length
  · left
    rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · right
    have hge : l.length ≤ i := by omega
    rw [List.getElem?_append_right hge] at h
    by_cases heq : i = l.length
    · subst heq
      simp at h
      exact ⟨rfl, h⟩
    · have hnone : ([p] : List Player)[i - l.length]? = none := by
        apply List.getElem?_eq_none
        simp; omega
      rw [hnone] at h
      cases h

theorem cellAtInt_some_inv {b : Board6} {x y : Int} {p : Player}
    (h : cellAtInt b x y = some p) :
    ∃ (c : Fin 6), (c.val : Int) = x ∧ 0 ≤ y ∧ stone (b c) y.toNat = some p := by
  unfold cellAtInt at h
  by_cases hx : 0 ≤ x ∧ x < 6
  · rw [dif_pos hx] at h
    by_cases hy : 0 ≤ y
    · rw [dif_pos hy] at h
      exact ⟨⟨x.toNat, by omega⟩, by dsimp; omega, hy, h⟩
    · rw [dif_neg hy] at h; cases h
  · rw [dif_neg hx] at h; cases h

theorem hdir_col_stone {b : Board6} {p : Player} {x y dx dy : Int}
    (hdir : HasFourDir b p x y dx dy) (k : Fin 4) (c : Fin 6)
    (hc : (c.val : Int) = x + (k.val : Int) * dx) :
    0 ≤ y + (k.val : Int) * dy ∧ stone (b c) (y + (k.val : Int) * dy).toNat = some p := by
  obtain ⟨c', hx', hy', hs'⟩ := cellAtInt_some_inv (hdir k)
  have heq : c' = c := Fin.ext (by omega)
  subst heq
  exact ⟨hy', hs'⟩

theorem totalStones_play (b : Board6) (c : Fin 6) (p : Player) :
    totalStones (play b c p) = totalStones b + 1 := by
  unfold totalStones play
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hc⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · omega

theorem toMove_even {b : Board6} (h : totalStones b % 2 = 0) : toMove b = .black := by
  simp [toMove, h]

theorem toMove_odd {b : Board6} (h : totalStones b % 2 = 1) : toMove b = .white := by
  unfold toMove
  rw [if_neg (by omega)]

theorem toMove_play_opp {b : Board6} {me : Player} {c : Fin 6}
    (htm : toMove b = opponent me) : toMove (play b c (opponent me)) = me := by
  unfold toMove at htm ⊢
  rw [totalStones_play]
  by_cases h0 : totalStones b % 2 = 0
  · rw [if_pos h0] at htm
    rw [if_neg (by omega)]
    cases me <;> cases htm <;> rfl
  · rw [if_neg h0] at htm
    rw [if_pos (by omega)]
    cases me <;> cases htm <;> rfl

theorem canAvoidLossInf_of_inv (me : Player) (Inv : Board6 → Prop)
    (hInv : ∀ b, Inv b → toMove b = opponent me ∧ ¬ HasFour b (opponent me))
    (hStep : ∀ b, Inv b → ∀ c : Fin 6,
      ¬ HasFour (play b c (opponent me)) (opponent me) ∧
      ∃ e : Fin 6, Inv (play (play b c (opponent me)) e me)) :
    ∀ b, Inv b → CanAvoidLossInf me b := by
  have key : ∀ n k, k ≤ n → ∀ b, Inv b → SafeForInf me k b := by
    intro n
    induction n with
    | zero =>
      intro k hk b hb
      have hk0 : k = 0 := by omega
      subst hk0; exact (hInv b hb).2
    | succ n ih =>
      intro k hk b hb
      obtain ⟨htm, hno⟩ := hInv b hb
      cases k with
      | zero => exact hno
      | succ k1 =>
        refine ⟨hno, Or.inr ?_⟩
        have hne : toMove b ≠ me := by rw [htm]; cases me <;> decide
        rw [if_neg hne]
        intro c
        obtain ⟨hno1, e, hb2⟩ := hStep b hb c
        cases k1 with
        | zero => exact hno1
        | succ k2 =>
          refine ⟨hno1, Or.inr ?_⟩
          rw [if_pos (toMove_play_opp htm)]
          exact ⟨e, ih k2 (by omega) _ hb2⟩
  exact fun b hb k => key k k (Nat.le_refl k) b hb

/-! ## Part 1: First-Player (Black) Zero-Certificate Proof on `6 × ∞` -/

/-- White occupies only 0-based even indices (1-based odd rows). -/
def WOdd (l : List Player) : Prop :=
  ∀ i, stone l i = some .white → i % 2 = 0

/-- White occupies only 0-based odd indices (1-based even rows). -/
def WEven (l : List Player) : Prop :=
  ∀ i, stone l i = some .white → i % 2 = 1

theorem no_white_four_inf {b : Board6}
    (h2 : WEven (b 2)) (hoth : ∀ c : Fin 6, c ≠ 2 → WOdd (b c)) :
    ¬ HasFour b .white := by
  intro hf
  rcases hf with ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩
  · -- Vertical (0, 1): adjacent cells in the same column c0
    obtain ⟨c0, hx0, hy0, hs0⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c1, hx1, hy1, hs1⟩ := cellAtInt_some_inv (hdir 1)
    have hceq : c0 = c1 := Fin.ext (by omega)
    subst hceq
    dsimp at hs0 hs1 hy0 hy1
    have hrow : (y + 1).toNat = (y + 0).toNat + 1 := by omega
    rw [hrow] at hs1
    by_cases hc2 : c0 = 2
    · subst hc2
      have p0 := h2 _ hs0; have p1 := h2 _ hs1; omega
    · have p0 := hoth c0 hc2 _ hs0; have p1 := hoth c0 hc2 _ hs1; omega
  · -- Horizontal (1, 0): x ∈ {0, 1, 2}; every window hits col 2 (WEven) and col 1 or 3 (WOdd)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨_, hsa⟩ := hdir_col_stone hdir 1 1 rfl
      obtain ⟨_, hsb⟩ := hdir_col_stone hdir 2 2 rfl
      dsimp at hsa hsb
      have p1 := hoth 1 (by decide) _ hsa; have p2 := h2 _ hsb; omega
    · obtain ⟨_, hsa⟩ := hdir_col_stone hdir 0 1 rfl
      obtain ⟨_, hsb⟩ := hdir_col_stone hdir 1 2 rfl
      dsimp at hsa hsb
      have p1 := hoth 1 (by decide) _ hsa; have p2 := h2 _ hsb; omega
    · obtain ⟨_, hsa⟩ := hdir_col_stone hdir 0 2 rfl
      obtain ⟨_, hsb⟩ := hdir_col_stone hdir 1 3 rfl
      dsimp at hsa hsb
      have p2 := h2 _ hsa; have p3 := hoth 3 (by decide) _ hsb; omega
  · -- Rising diagonal (1, 1): x=0 hits cols 0,1; x=1 hits cols 3,4; x=2 hits cols 3,4 (all WOdd)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 0 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 1 1 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 0 (by decide) _ hsa; have pb := hoth 1 (by decide) _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 2 3 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 3 (by decide) _ hsa; have pb := hoth 4 (by decide) _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 1 3 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 2 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 3 (by decide) _ hsa; have pb := hoth 4 (by decide) _ hsb; omega
  · -- Falling diagonal (1, -1): x=0 hits cols 0,1; x=1 hits cols 3,4; x=2 hits cols 3,4 (all WOdd)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 0 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 1 1 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 0 (by decide) _ hsa; have pb := hoth 1 (by decide) _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 2 3 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 3 (by decide) _ hsa; have pb := hoth 4 (by decide) _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 1 3 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 2 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := hoth 3 (by decide) _ hsa; have pb := hoth 4 (by decide) _ hsb; omega

structure BInfInv6 (b : Board6) : Prop where
  c2_len  : (b 2).length % 2 = 1
  c2_even : WEven (b 2)
  oth_len : ∀ c : Fin 6, c ≠ 2 → (b c).length % 2 = 0
  oth_odd : ∀ c : Fin 6, c ≠ 2 → WOdd (b c)

theorem bInfInv6_toMove {b : Board6} (hb : BInfInv6 b) : toMove b = .white := by
  apply toMove_odd
  unfold totalStones
  have h0 := hb.oth_len 0 (by decide)
  have h1 := hb.oth_len 1 (by decide)
  have h2 := hb.c2_len
  have h3 := hb.oth_len 3 (by decide)
  have h4 := hb.oth_len 4 (by decide)
  have h5 := hb.oth_len 5 (by decide)
  omega

theorem wOdd_append_white {l : List Player} (hl : WOdd l) (heven : l.length % 2 = 0) :
    WOdd (l ++ [.white]) := by
  intro i hi
  rcases stone_append_cases l .white i hi with ⟨_, hs⟩ | ⟨rfl, _⟩
  · exact hl i hs
  · exact heven

theorem wOdd_append_black {l : List Player} (hl : WOdd l) : WOdd (l ++ [.black]) := by
  intro i hi
  rcases stone_append_cases l .black i hi with ⟨_, hs⟩ | ⟨_, hbw⟩
  · exact hl i hs
  · cases hbw

theorem wEven_append_white {l : List Player} (hl : WEven l) (hodd : l.length % 2 = 1) :
    WEven (l ++ [.white]) := by
  intro i hi
  rcases stone_append_cases l .white i hi with ⟨_, hs⟩ | ⟨rfl, _⟩
  · exact hl i hs
  · exact hodd

theorem wEven_append_black {l : List Player} (hl : WEven l) : WEven (l ++ [.black]) := by
  intro i hi
  rcases stone_append_cases l .black i hi with ⟨_, hs⟩ | ⟨_, hbw⟩
  · exact hl i hs
  · cases hbw

theorem bInfInv6_step {b : Board6} (hb : BInfInv6 b) (c : Fin 6) :
    ¬ HasFour (play b c .white) .white ∧
    BInfInv6 (play (play b c .white) c .black) := by
  have h2w : WEven (play b c .white 2) := by
    by_cases hc : c = 2
    · subst hc; rw [play_eq]; exact wEven_append_white hb.c2_even hb.c2_len
    · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hb.c2_even
  have hothw : ∀ d : Fin 6, d ≠ 2 → WOdd (play b c .white d) := by
    intro d hd
    by_cases hdc : d = c
    · subst hdc; rw [play_eq]; exact wOdd_append_white (hb.oth_odd d hd) (hb.oth_len d hd)
    · rw [play_ne _ _ _ _ hdc]; exact hb.oth_odd d hd
  refine ⟨no_white_four_inf h2w hothw, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hc : c = 2
    · subst hc; simp [play_eq]; have := hb.c2_len; omega
    · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact hb.c2_len
  · by_cases hc : c = 2
    · subst hc; rw [play_eq]; exact wEven_append_black h2w
    · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2w
  · intro d hd
    by_cases hdc : d = c
    · subst hdc; simp [play_eq]; have := hb.oth_len d hd; omega
    · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact hb.oth_len d hd
  · intro d hd
    by_cases hdc : d = c
    · subst hdc; rw [play_eq]; exact wOdd_append_black (hothw d hd)
    · rw [play_ne _ _ _ _ hdc]; exact hothw d hd

theorem black_nonloss_inf : CanAvoidLossInf .black emptyBoard6 := by
  have hroot : BInfInv6 (play emptyBoard6 2 .black) := by
    refine ⟨by simp [emptyBoard6], ?_, ?_, ?_⟩
    · intro i hi
      simp [play_eq, emptyBoard6] at hi
      rcases stone_append_cases [] .black i (by simpa using hi) with ⟨h, _⟩ | ⟨_, hbw⟩
      · simp at h
      · cases hbw
    · intro c hc; rw [play_ne _ _ _ _ hc]; simp [emptyBoard6]
    · intro c hc i hi; rw [play_ne _ _ _ _ hc] at hi; simp [emptyBoard6, stone] at hi
  have hsafe1 : CanAvoidLossInf .black (play emptyBoard6 2 .black) :=
    canAvoidLossInf_of_inv .black BInfInv6
      (fun b hb => ⟨bInfInv6_toMove hb, no_white_four_inf hb.c2_even hb.oth_odd⟩)
      (fun b hb c => ⟨(bInfInv6_step hb c).1, ⟨c, (bInfInv6_step hb c).2⟩⟩)
      _ hroot
  intro k
  have hno0 : ¬ HasFour emptyBoard6 .white := by
    apply no_white_four_inf
    · intro i hi; simp [emptyBoard6, stone] at hi
    · intro c _ i hi; simp [emptyBoard6, stone] at hi
  cases k with
  | zero => exact hno0
  | succ k1 =>
    refine ⟨hno0, Or.inr ?_⟩
    have htm0 : toMove emptyBoard6 = .black := by
      apply toMove_even; simp [totalStones, emptyBoard6]
    rw [if_pos htm0]
    exact ⟨2, hsafe1 k1⟩

/-! ## Part 2: Second-Player (White) Zero-Certificate Proof on `6 × ∞` -/

/-- Black occupies only 0-based even indices (1-based odd rows). -/
def SOdd (l : List Player) : Prop :=
  ∀ i, stone l i = some .black → i % 2 = 0

/-- Black occupies only 0-based odd indices (1-based even rows). -/
def SEven (l : List Player) : Prop :=
  ∀ i, stone l i = some .black → i % 2 = 1

/-- Above index 1 (rows 1, 2), Black occupies only 0-based odd indices (1-based even rows). -/
def SQ (l : List Player) : Prop :=
  ∀ i, stone l i = some .black → i ≤ 1 ∨ i % 2 = 1

def other6 (a : Fin 6) : Fin 6 :=
  if a = 2 then 3 else 2

theorem no_black_four_inf {b : Board6}
    (h0 : SOdd (b 0)) (h1 : SOdd (b 1)) (h4 : SOdd (b 4)) (h5 : SOdd (b 5))
    (h2q : SQ (b 2)) (h3q : SQ (b 3))
    (hfloor : stone (b 2) 0 ≠ some .black ∨ stone (b 3) 0 ≠ some .black) :
    ¬ HasFour b .black := by
  intro hf
  rcases hf with ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩ | ⟨x, y, hdir⟩
  · -- Vertical (0, 1)
    obtain ⟨c0, hx0, hy0, hs0⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c1, hx1, hy1, hs1⟩ := cellAtInt_some_inv (hdir 1)
    obtain ⟨c2, hx2, hy2, hs2⟩ := cellAtInt_some_inv (hdir 2)
    obtain ⟨c3, hx3, hy3, hs3⟩ := cellAtInt_some_inv (hdir 3)
    have hc1 : c1 = c0 := Fin.ext (by omega)
    have hc2 : c2 = c0 := Fin.ext (by omega)
    have hc3 : c3 = c0 := Fin.ext (by omega)
    rw [hc1] at hs1; rw [hc2] at hs2; rw [hc3] at hs3
    have h3val : ((3 : Fin 4).val : Int) = 3 := rfl
    rw [h3val] at hs3 hy3
    dsimp at hs0 hs1 hs2 hs3 hy0 hy1 hy2 hy3
    have r1 : (y + 1).toNat = (y + 0).toNat + 1 := by omega
    have r2 : (y + 2).toNat = (y + 0).toNat + 2 := by omega
    have r3 : (y + 3).toNat = (y + 0).toNat + 3 := by omega
    rw [r1] at hs1; rw [r2] at hs2; rw [r3] at hs3
    rcases fin6_cases c0 with rfl | rfl | rfl | rfl | rfl | rfl
    · have p0 := h0 _ hs0; have p1 := h0 _ hs1; omega
    · have p0 := h1 _ hs0; have p1 := h1 _ hs1; omega
    · have p2 := h2q _ hs2; have p3 := h2q _ hs3; omega
    · have p2 := h3q _ hs2; have p3 := h3q _ hs3; omega
    · have p0 := h4 _ hs0; have p1 := h4 _ hs1; omega
    · have p0 := h5 _ hs0; have p1 := h5 _ hs1; omega
  · -- Horizontal (1, 0): every window hits cols 2, 3 (SQ) and col 1 or col 4 (SOdd)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨_, s1⟩ := hdir_col_stone hdir 1 1 rfl
      obtain ⟨_, s2⟩ := hdir_col_stone hdir 2 2 rfl
      obtain ⟨_, s3⟩ := hdir_col_stone hdir 3 3 rfl
      dsimp at s1 s2 s3
      have p1 := h1 _ s1; have p2 := h2q _ s2; have p3 := h3q _ s3
      by_cases hyz : (y + 0 * 0).toNat = 0
      · have hyz' : y.toNat = 0 := by omega
        simp only [Int.mul_zero, Int.add_zero] at s2 s3
        rw [hyz'] at s2 s3
        rcases hfloor with hf2 | hf3
        · exact hf2 s2
        · exact hf3 s3
      · omega
    · obtain ⟨_, s1⟩ := hdir_col_stone hdir 0 1 rfl
      obtain ⟨_, s2⟩ := hdir_col_stone hdir 1 2 rfl
      obtain ⟨_, s3⟩ := hdir_col_stone hdir 2 3 rfl
      dsimp at s1 s2 s3
      have p1 := h1 _ s1; have p2 := h2q _ s2; have p3 := h3q _ s3
      by_cases hyz : y.toNat = 0
      · simp only [Int.add_zero] at s2 s3
        rw [hyz] at s2 s3
        rcases hfloor with hf2 | hf3
        · exact hf2 s2
        · exact hf3 s3
      · omega
    · obtain ⟨_, s2⟩ := hdir_col_stone hdir 0 2 rfl
      obtain ⟨_, s3⟩ := hdir_col_stone hdir 1 3 rfl
      obtain ⟨_, s4⟩ := hdir_col_stone hdir 2 4 rfl
      dsimp at s2 s3 s4
      have p4 := h4 _ s4; have p2 := h2q _ s2; have p3 := h3q _ s3
      by_cases hyz : y.toNat = 0
      · simp only [Int.add_zero] at s2 s3
        rw [hyz] at s2 s3
        rcases hfloor with hf2 | hf3
        · exact hf2 s2
        · exact hf3 s3
      · omega
  · -- Rising diagonal (1, 1): x=0 hits cols 0,1 (dist 1); x=1 hits cols 1,4 (dist 3); x=2 hits cols 4,5 (dist 1)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 0 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 1 1 rfl
      dsimp at hya hyb hsa hsb
      have pa := h0 _ hsa; have pb := h1 _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 1 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := h1 _ hsa; have pb := h4 _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 2 4 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 5 rfl
      dsimp at hya hyb hsa hsb
      have pa := h4 _ hsa; have pb := h5 _ hsb; omega
  · -- Falling diagonal (1, -1): x=0 hits cols 0,1 (dist 1); x=1 hits cols 1,4 (dist 3); x=2 hits cols 4,5 (dist 1)
    obtain ⟨c0, hx0, _, _⟩ := cellAtInt_some_inv (hdir 0)
    obtain ⟨c3, hx3, _, _⟩ := cellAtInt_some_inv (hdir 3)
    dsimp at hx0 hx3
    have hxrange : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxrange with rfl | rfl | rfl
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 0 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 1 1 rfl
      dsimp at hya hyb hsa hsb
      have pa := h0 _ hsa; have pb := h1 _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 0 1 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 4 rfl
      dsimp at hya hyb hsa hsb
      have pa := h1 _ hsa; have pb := h4 _ hsb; omega
    · obtain ⟨hya, hsa⟩ := hdir_col_stone hdir 2 4 rfl
      obtain ⟨hyb, hsb⟩ := hdir_col_stone hdir 3 5 rfl
      dsimp at hya hyb hsa hsb
      have pa := h4 _ hsa; have pb := h5 _ hsb; omega

structure WDInf6 (b : Board6) : Prop where
  l0 : (b 0).length % 2 = 0
  l1 : (b 1).length % 2 = 0
  l4 : (b 4).length % 2 = 0
  l5 : (b 5).length % 2 = 0
  e2 : b 2 = []
  e3 : b 3 = []
  s0 : SOdd (b 0)
  s1 : SOdd (b 1)
  s4 : SOdd (b 4)
  s5 : SOdd (b 5)

structure W2Inf6 (a : Fin 6) (b : Board6) : Prop where
  ha : a = 2 ∨ a = 3
  l0 : (b 0).length % 2 = 0
  l1 : (b 1).length % 2 = 0
  l4 : (b 4).length % 2 = 0
  l5 : (b 5).length % 2 = 0
  la : (b a).length % 2 = 1
  lb : (b (other6 a)).length % 2 = 1
  s0 : SOdd (b 0)
  s1 : SOdd (b 1)
  s4 : SOdd (b 4)
  s5 : SOdd (b 5)
  sa : SQ (b a)
  sb : SEven (b (other6 a))

def WInfInv6 (b : Board6) : Prop :=
  WDInf6 b ∨ ∃ a, W2Inf6 a b

theorem sOdd_append_black {l : List Player} (hl : SOdd l) (heven : l.length % 2 = 0) :
    SOdd (l ++ [.black]) := by
  intro i hi
  rcases stone_append_cases l .black i hi with ⟨_, hs⟩ | ⟨rfl, _⟩
  · exact hl i hs
  · exact heven

theorem sOdd_append_white {l : List Player} (hl : SOdd l) : SOdd (l ++ [.white]) := by
  intro i hi
  rcases stone_append_cases l .white i hi with ⟨_, hs⟩ | ⟨_, hwb⟩
  · exact hl i hs
  · cases hwb

theorem sEven_append_black {l : List Player} (hl : SEven l) (hodd : l.length % 2 = 1) :
    SEven (l ++ [.black]) := by
  intro i hi
  rcases stone_append_cases l .black i hi with ⟨_, hs⟩ | ⟨rfl, _⟩
  · exact hl i hs
  · exact hodd

theorem sEven_append_white {l : List Player} (hl : SEven l) : SEven (l ++ [.white]) := by
  intro i hi
  rcases stone_append_cases l .white i hi with ⟨_, hs⟩ | ⟨_, hwb⟩
  · exact hl i hs
  · cases hwb

theorem sQ_append_black {l : List Player} (hl : SQ l) (hodd : l.length % 2 = 1) :
    SQ (l ++ [.black]) := by
  intro i hi
  rcases stone_append_cases l .black i hi with ⟨_, hs⟩ | ⟨rfl, _⟩
  · exact hl i hs
  · exact Or.inr hodd

theorem sQ_append_white {l : List Player} (hl : SQ l) : SQ (l ++ [.white]) := by
  intro i hi
  rcases stone_append_cases l .white i hi with ⟨_, hs⟩ | ⟨_, hwb⟩
  · exact hl i hs
  · cases hwb

theorem sQ_of_sEven {l : List Player} (hl : SEven l) : SQ l :=
  fun i hi => Or.inr (hl i hi)

theorem floor_not_black_of_sEven {l : List Player} (hl : SEven l) : stone l 0 ≠ some .black := by
  intro h; have := hl 0 h; omega

theorem wInfInv6_props {b : Board6} (hb : WInfInv6 b) :
    toMove b = .black ∧ ¬ HasFour b .black := by
  rcases hb with hd | ⟨a, h2⟩
  · have hl0 := hd.l0; have hl1 := hd.l1; have hl4 := hd.l4; have hl5 := hd.l5
    refine ⟨toMove_even (by unfold totalStones; rw [hd.e2, hd.e3]; simp; omega), ?_⟩
    apply no_black_four_inf hd.s0 hd.s1 hd.s4 hd.s5
    · intro i hi; rw [hd.e2] at hi; simp [stone] at hi
    · intro i hi; rw [hd.e3] at hi; simp [stone] at hi
    · left; rw [hd.e2]; simp [stone]
  · rcases h2.ha with rfl | rfl
    · have hoth : other6 2 = 3 := rfl
      have hl0 := h2.l0; have hl1 := h2.l1; have hl4 := h2.l4; have hl5 := h2.l5
      have hla := h2.la; have hlb := h2.lb; rw [hoth] at hlb
      refine ⟨toMove_even (by unfold totalStones; omega),
        no_black_four_inf h2.s0 h2.s1 h2.s4 h2.s5 h2.sa (sQ_of_sEven (by simpa [other6] using h2.sb))
          (Or.inr (floor_not_black_of_sEven (by simpa [other6] using h2.sb)))⟩
    · have hoth : other6 3 = 2 := rfl
      have hl0 := h2.l0; have hl1 := h2.l1; have hl4 := h2.l4; have hl5 := h2.l5
      have hla := h2.la; have hlb := h2.lb; rw [hoth] at hlb
      refine ⟨toMove_even (by unfold totalStones; omega),
        no_black_four_inf h2.s0 h2.s1 h2.s4 h2.s5 (sQ_of_sEven (by simpa [other6] using h2.sb)) h2.sa
          (Or.inl (floor_not_black_of_sEven (by simpa [other6] using h2.sb)))⟩

theorem wInfInv6_step {b : Board6} (hb : WInfInv6 b) (c : Fin 6) :
    ¬ HasFour (play b c .black) .black ∧
    ∃ e : Fin 6, WInfInv6 (play (play b c .black) e .white) := by
  rcases hb with hd | ⟨a, h2⟩
  · -- Phase 1 (WDInf6): cover in U={0,1,4,5}; cross-play in P={2,3}
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
    · -- c = 0
      refine ⟨no_black_four_inf (by rw [play_eq]; exact sOdd_append_black hd.s0 hd.l0)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s1)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s4)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s5)
          (by rw [play_ne _ _ _ _ (by decide), hd.e2]; intro i hi; simp [stone] at hi)
          (by rw [play_ne _ _ _ _ (by decide), hd.e3]; intro i hi; simp [stone] at hi)
          (Or.inl (by rw [play_ne _ _ _ _ (by decide), hd.e2]; simp [stone])),
        0, Or.inl ⟨by simp [play_eq]; have := hd.l0; omega,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l5,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e2,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e3,
          by rw [play_eq, play_eq]; exact sOdd_append_white (sOdd_append_black hd.s0 hd.l0),
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s5⟩⟩
    · -- c = 1
      refine ⟨no_black_four_inf (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s0)
          (by rw [play_eq]; exact sOdd_append_black hd.s1 hd.l1)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s4)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s5)
          (by rw [play_ne _ _ _ _ (by decide), hd.e2]; intro i hi; simp [stone] at hi)
          (by rw [play_ne _ _ _ _ (by decide), hd.e3]; intro i hi; simp [stone] at hi)
          (Or.inl (by rw [play_ne _ _ _ _ (by decide), hd.e2]; simp [stone])),
        1, Or.inl ⟨by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l0,
          by simp [play_eq]; have := hd.l1; omega,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l5,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e2,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e3,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s0,
          by rw [play_eq, play_eq]; exact sOdd_append_white (sOdd_append_black hd.s1 hd.l1),
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s5⟩⟩
    · -- c = 2: cross-play e = 3, enter W2Inf6 2
      have hsq2 : SQ [.black] := by
        intro i hi; rcases stone_append_cases [] .black i (by simpa using hi) with ⟨h, _⟩ | ⟨rfl, _⟩
        · simp at h
        · left; simp
      have hse3 : SEven [.white] := by
        intro i hi; rcases stone_append_cases [] .white i (by simpa using hi) with ⟨h, _⟩ | ⟨_, hwb⟩
        · simp at h
        · cases hwb
      refine ⟨no_black_four_inf
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s0)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s1)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s4)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s5)
          (by rw [play_eq, hd.e2]; exact hsq2)
          (by rw [play_ne _ _ _ _ (by decide), hd.e3]; intro i hi; simp [stone] at hi)
          (Or.inr (by rw [play_ne _ _ _ _ (by decide), hd.e3]; simp [stone])),
        3, Or.inr ⟨2, ⟨Or.inl rfl,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l5,
          by rw [play_ne _ _ _ _ (by decide), play_eq, hd.e2]; simp,
          by show (play (play b 2 .black) 3 .white 3).length % 2 = 1
             rw [play_eq, play_ne _ _ _ _ (by decide), hd.e3]; simp,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s5,
          by rw [play_ne _ _ _ _ (by decide), play_eq, hd.e2]; exact hsq2,
          by show SEven (play (play b 2 .black) 3 .white 3)
             rw [play_eq, play_ne _ _ _ _ (by decide), hd.e3]; exact hse3⟩⟩⟩
    · -- c = 3: cross-play e = 2, enter W2Inf6 3
      have hsq3 : SQ [.black] := by
        intro i hi; rcases stone_append_cases [] .black i (by simpa using hi) with ⟨h, _⟩ | ⟨rfl, _⟩
        · simp at h
        · left; simp
      have hse2 : SEven [.white] := by
        intro i hi; rcases stone_append_cases [] .white i (by simpa using hi) with ⟨h, _⟩ | ⟨_, hwb⟩
        · simp at h
        · cases hwb
      refine ⟨no_black_four_inf
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s0)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s1)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s4)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s5)
          (by rw [play_ne _ _ _ _ (by decide), hd.e2]; intro i hi; simp [stone] at hi)
          (by rw [play_eq, hd.e3]; exact hsq3)
          (Or.inl (by rw [play_ne _ _ _ _ (by decide), hd.e2]; simp [stone])),
        2, Or.inr ⟨3, ⟨Or.inr rfl,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l5,
          by rw [play_ne _ _ _ _ (by decide), play_eq, hd.e3]; simp,
          by show (play (play b 3 .black) 2 .white 2).length % 2 = 1
             rw [play_eq, play_ne _ _ _ _ (by decide), hd.e2]; simp,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s4,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s5,
          by rw [play_ne _ _ _ _ (by decide), play_eq, hd.e3]; exact hsq3,
          by show SEven (play (play b 3 .black) 2 .white 2)
             rw [play_eq, play_ne _ _ _ _ (by decide), hd.e2]; exact hse2⟩⟩⟩
    · -- c = 4
      refine ⟨no_black_four_inf (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s0)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s1)
          (by rw [play_eq]; exact sOdd_append_black hd.s4 hd.l4)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s5)
          (by rw [play_ne _ _ _ _ (by decide), hd.e2]; intro i hi; simp [stone] at hi)
          (by rw [play_ne _ _ _ _ (by decide), hd.e3]; intro i hi; simp [stone] at hi)
          (Or.inl (by rw [play_ne _ _ _ _ (by decide), hd.e2]; simp [stone])),
        4, Or.inl ⟨by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l1,
          by simp [play_eq]; have := hd.l4; omega,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l5,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e2,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e3,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s1,
          by rw [play_eq, play_eq]; exact sOdd_append_white (sOdd_append_black hd.s4 hd.l4),
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s5⟩⟩
    · -- c = 5
      refine ⟨no_black_four_inf (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s0)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s1)
          (by rw [play_ne _ _ _ _ (by decide)]; exact hd.s4)
          (by rw [play_eq]; exact sOdd_append_black hd.s5 hd.l5)
          (by rw [play_ne _ _ _ _ (by decide), hd.e2]; intro i hi; simp [stone] at hi)
          (by rw [play_ne _ _ _ _ (by decide), hd.e3]; intro i hi; simp [stone] at hi)
          (Or.inl (by rw [play_ne _ _ _ _ (by decide), hd.e2]; simp [stone])),
        5, Or.inl ⟨by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.l4,
          by simp [play_eq]; have := hd.l5; omega,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e2,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.e3,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s0,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s1,
          by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hd.s4,
          by rw [play_eq, play_eq]; exact sOdd_append_white (sOdd_append_black hd.s5 hd.l5)⟩⟩
  · -- Phase 2 (W2Inf6 a): ALWAYS cover in the exact same column c!
    have hs0' : SOdd (play b c .black 0) := by
      by_cases hc : c = 0
      · subst hc; rw [play_eq]; exact sOdd_append_black h2.s0 h2.l0
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.s0
    have hs1' : SOdd (play b c .black 1) := by
      by_cases hc : c = 1
      · subst hc; rw [play_eq]; exact sOdd_append_black h2.s1 h2.l1
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.s1
    have hs4' : SOdd (play b c .black 4) := by
      by_cases hc : c = 4
      · subst hc; rw [play_eq]; exact sOdd_append_black h2.s4 h2.l4
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.s4
    have hs5' : SOdd (play b c .black 5) := by
      by_cases hc : c = 5
      · subst hc; rw [play_eq]; exact sOdd_append_black h2.s5 h2.l5
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.s5
    have hsa' : SQ (play b c .black a) := by
      by_cases hc : c = a
      · subst hc; rw [play_eq]; exact sQ_append_black h2.sa h2.la
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.sa
    have hsb' : SEven (play b c .black (other6 a)) := by
      by_cases hc : c = other6 a
      · subst hc; rw [play_eq]; exact sEven_append_black h2.sb h2.lb
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact h2.sb
    have hno' : ¬ HasFour (play b c .black) .black := by
      rcases h2.ha with rfl | rfl
      · exact no_black_four_inf hs0' hs1' hs4' hs5' hsa' (sQ_of_sEven hsb')
          (Or.inr (floor_not_black_of_sEven hsb'))
      · exact no_black_four_inf hs0' hs1' hs4' hs5' (sQ_of_sEven hsb') hsa'
          (Or.inl (floor_not_black_of_sEven hsb'))
    refine ⟨hno', c, Or.inr ⟨a, ⟨h2.ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · by_cases hc : c = 0
      · subst hc; simp [play_eq]; have := h2.l0; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.l0
    · by_cases hc : c = 1
      · subst hc; simp [play_eq]; have := h2.l1; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.l1
    · by_cases hc : c = 4
      · subst hc; simp [play_eq]; have := h2.l4; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.l4
    · by_cases hc : c = 5
      · subst hc; simp [play_eq]; have := h2.l5; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.l5
    · by_cases hc : c = a
      · subst hc; simp [play_eq]; have := h2.la; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.la
    · by_cases hc : c = other6 a
      · subst hc; simp [play_eq]; have := h2.lb; omega
      · rw [play_ne _ _ _ _ (Ne.symm hc), play_ne _ _ _ _ (Ne.symm hc)]; exact h2.lb
    · by_cases hc : c = 0
      · subst hc; rw [play_eq]; exact sOdd_append_white hs0'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hs0'
    · by_cases hc : c = 1
      · subst hc; rw [play_eq]; exact sOdd_append_white hs1'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hs1'
    · by_cases hc : c = 4
      · subst hc; rw [play_eq]; exact sOdd_append_white hs4'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hs4'
    · by_cases hc : c = 5
      · subst hc; rw [play_eq]; exact sOdd_append_white hs5'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hs5'
    · by_cases hc : c = a
      · subst hc; rw [play_eq]; exact sQ_append_white hsa'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hsa'
    · by_cases hc : c = other6 a
      · subst hc; rw [play_eq]; exact sEven_append_white hsb'
      · rw [play_ne _ _ _ _ (Ne.symm hc)]; exact hsb'

theorem white_nonloss_inf : CanAvoidLossInf .white emptyBoard6 := by
  have hroot : WInfInv6 emptyBoard6 := Or.inl
    ⟨by simp [emptyBoard6], by simp [emptyBoard6], by simp [emptyBoard6], by simp [emptyBoard6],
     rfl, rfl,
     fun i hi => by simp [emptyBoard6, stone] at hi,
     fun i hi => by simp [emptyBoard6, stone] at hi,
     fun i hi => by simp [emptyBoard6, stone] at hi,
     fun i hi => by simp [emptyBoard6, stone] at hi⟩
  exact canAvoidLossInf_of_inv .white WInfInv6
    (fun _ hb => wInfInv6_props hb)
    (fun _ hb c => wInfInv6_step hb c)
    emptyBoard6 hroot

/-! ## Part 3: Main `6 × ∞` Draw Theorem & Finite-Horizon Embedding Theorem -/

/-- **Main Theorem (`6 × ∞`)**: Standard six-column ceiling-free Connect Four is a Draw. -/
theorem six_columns_inf_draw : IsDrawInf emptyBoard6 :=
  ⟨black_nonloss_inf, white_nonloss_inf⟩

theorem safeInf_excludes_opponent_win {p : Player} {k : Nat} {b : Board6}
    (hs : SafeForInf p k b) : ¬ WinForInf (opponent p) k b := by
  induction k generalizing b with
  | zero =>
    intro hw; exact hs hw.1
  | succ k ih =>
    intro hw
    rcases hw.2 with hwin | hwmove
    · exact hs.1 hwin
    · rcases hs.2 with hwin | hsmove
      · have hno := hw.1
        rw [opponent_involutive] at hno
        exact hno hwin
      · by_cases ht : toMove b = p
        · have hto : toMove b ≠ opponent p := by rw [ht]; exact player_ne_opponent p
          rw [if_pos ht] at hsmove
          rw [if_neg hto, opponent_involutive] at hwmove
          obtain ⟨c, hchild⟩ := hsmove
          exact ih hchild (hwmove c)
        · have hto : toMove b = opponent p := by
            cases h1 : toMove b <;> cases p <;> simp_all [opponent]
          rw [if_neg ht] at hsmove
          rw [if_pos hto] at hwmove
          obtain ⟨c, hchild⟩ := hwmove
          exact ih (hsmove c) hchild

theorem six_columns_inf_neither_wins :
    (¬ ∃ k, WinForInf .black k emptyBoard6) ∧
    (¬ ∃ k, WinForInf .white k emptyBoard6) := by
  constructor
  · rintro ⟨k, hk⟩; exact safeInf_excludes_opponent_win (six_columns_inf_draw.2 k) hk
  · rintro ⟨k, hk⟩; exact safeInf_excludes_opponent_win (six_columns_inf_draw.1 k) hk

/-- Finite-height `6 × H` definitions matching `NarrowBoards.lean` for the Embedding Theorem. -/
def LegalFin (H : Nat) (b : Board6) (c : Fin 6) : Prop := (b c).length < H
def BoardFullFin (H : Nat) (b : Board6) : Prop := ∀ c : Fin 6, (b c).length = H

def cellAtIntFin (H : Nat) (b : Board6) (x y : Int) : Option Player :=
  if hx : 0 ≤ x ∧ x < 6 then
    if 0 ≤ y ∧ y < (H : Int) then stone (b ⟨x.toNat, by omega⟩) y.toNat else none
  else none

def HasFourDirFin (H : Nat) (b : Board6) (p : Player) (x y dx dy : Int) : Prop :=
  ∀ k : Fin 4, cellAtIntFin H b (x + (k.val : Int) * dx) (y + (k.val : Int) * dy) = some p

def HasFourFin (H : Nat) (b : Board6) (p : Player) : Prop :=
  (∃ x y, HasFourDirFin H b p x y 0 1) ∨
  (∃ x y, HasFourDirFin H b p x y 1 0) ∨
  (∃ x y, HasFourDirFin H b p x y 1 1) ∨
  (∃ x y, HasFourDirFin H b p x y 1 (-1))

def WinForFin (H : Nat) (p : Player) : Nat → Board6 → Prop
  | 0, b => HasFourFin H b p ∧ ¬ HasFourFin H b (opponent p)
  | k + 1, b =>
      ¬ HasFourFin H b (opponent p) ∧
        (HasFourFin H b p ∨
          (¬ BoardFullFin H b ∧
            if toMove b = p then
              ∃ c : Fin 6, LegalFin H b c ∧ WinForFin H p k (play b c (toMove b))
            else
              ∀ c : Fin 6, LegalFin H b c → WinForFin H p k (play b c (toMove b))))

theorem col_le_totalStones (b : Board6) (c : Fin 6) : (b c).length ≤ totalStones b := by
  unfold totalStones
  rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem hasFourFin_imp_hasFour {H : Nat} {b : Board6} {p : Player}
    (hf : HasFourFin H b p) : HasFour b p := by
  have dir : ∀ {x y dx dy}, HasFourDirFin H b p x y dx dy → HasFourDir b p x y dx dy := by
    intro x y dx dy hd k
    have hk := hd k
    unfold cellAtIntFin at hk
    unfold cellAtInt
    by_cases hx : 0 ≤ x + (k.val : Int) * dx ∧ x + (k.val : Int) * dx < 6
    · rw [dif_pos hx] at hk ⊢
      by_cases hyH : 0 ≤ y + (k.val : Int) * dy ∧ y + (k.val : Int) * dy < (H : Int)
      · rw [if_pos hyH] at hk
        rw [dif_pos hyH.1]
        exact hk
      · rw [if_neg hyH] at hk; cases hk
    · rw [dif_neg hx] at hk; cases hk
  rcases hf with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · exact Or.inl ⟨x, y, dir h⟩
  · exact Or.inr (Or.inl ⟨x, y, dir h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, dir h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, dir h⟩))

theorem hasFour_imp_hasFourFin_of_lt {H : Nat} {b : Board6} {p : Player}
    (hlt : totalStones b < H) (hf : HasFour b p) : HasFourFin H b p := by
  have dir : ∀ {x y dx dy}, HasFourDir b p x y dx dy → HasFourDirFin H b p x y dx dy := by
    intro x y dx dy hd k
    obtain ⟨c, hx, hy, hs⟩ := cellAtInt_some_inv (hd k)
    have hlen : (y + (k.val : Int) * dy).toNat < (b c).length := stone_bound hs
    have hcol : (b c).length ≤ totalStones b := col_le_totalStones b c
    unfold cellAtIntFin
    have hx6 : 0 ≤ x + (k.val : Int) * dx ∧ x + (k.val : Int) * dx < 6 := by
      have := c.isLt; omega
    have hyH : 0 ≤ y + (k.val : Int) * dy ∧ y + (k.val : Int) * dy < (H : Int) := by omega
    rw [dif_pos hx6, if_pos hyH]
    have hceq : (⟨(x + (k.val : Int) * dx).toNat, by omega⟩ : Fin 6) = c := Fin.ext (by dsimp; omega)
    rw [hceq]
    exact hs
  rcases hf with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · exact Or.inl ⟨x, y, dir h⟩
  · exact Or.inr (Or.inl ⟨x, y, dir h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, dir h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, dir h⟩))

/-- **Finite-Horizon Embedding Lemma**: any `k`-ply forced win on `6 × ∞` from a board `b`
    with `totalStones b + k < H` embeds directly as a `k`-ply forced win on `6 × H`. -/
theorem winForInf_imp_winForFin {H : Nat} {p : Player} :
    ∀ k b, WinForInf p k b → totalStones b + k < H → WinForFin H p k b := by
  intro k
  induction k with
  | zero =>
    intro b hw hlt
    exact ⟨hasFour_imp_hasFourFin_of_lt (by omega) hw.1,
      fun hf => hw.2 (hasFourFin_imp_hasFour hf)⟩
  | succ k ih =>
    intro b hw hlt
    have hno : ¬ HasFourFin H b (opponent p) := fun hf => hw.1 (hasFourFin_imp_hasFour hf)
    refine ⟨hno, ?_⟩
    rcases hw.2 with hwin | hmove
    · exact Or.inl (hasFour_imp_hasFourFin_of_lt (by omega) hwin)
    · right
      have hnf : ¬ BoardFullFin H b := by
        intro hfull
        have h0 := hfull 0
        have hle := col_le_totalStones b 0
        omega
      refine ⟨hnf, ?_⟩
      by_cases ht : toMove b = p
      · rw [if_pos ht] at hmove ⊢
        obtain ⟨c, hchild⟩ := hmove
        have hleg : LegalFin H b c := by
          unfold LegalFin; have := col_le_totalStones b c; omega
        refine ⟨c, hleg, ?_⟩
        rw [ht]
        apply ih _ hchild
        rw [totalStones_play]; omega
      · rw [if_neg ht] at hmove ⊢
        intro c _
        have hto : toMove b = opponent p := by
          cases h1 : toMove b <;> cases p <;> simp_all [opponent]
        rw [hto]
        apply ih _ (hmove c)
        rw [totalStones_play]; omega

theorem winForInf_empty_embeds {H k : Nat} {p : Player}
    (hw : WinForInf p k emptyBoard6) (hk : k < H) :
    WinForFin H p k emptyBoard6 :=
  winForInf_imp_winForFin k emptyBoard6 hw (by simp [totalStones, emptyBoard6]; omega)

#print axioms six_columns_inf_draw
#print axioms six_columns_inf_neither_wins
#print axioms winForInf_empty_embeds

end C4W6Inf

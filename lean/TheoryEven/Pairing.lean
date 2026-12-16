import TheoryEven.Game

/-! ## Leaves -/

/-!
Throughout, the side to answer is White. A column cutoff is a *length*, so
the last stone allowed by a cutoff k is at row k-1. An attack can stop play
before a proposed reply. Timing therefore tests lines just after the attack.
-/

namespace C4EvenTheory

variable {w : Nat} {b q p : Board w}

/-- Inclusion of every occupied cell, ignoring data above the stacks. -/
structure Below (b p : Board w) : Prop where
  height : b.h = p.h
  le : ∀ c, b.ht c ≤ p.ht c
  agree : ∀ c y, y < b.ht c → b.stone c y = p.stone c y

theorem Below.refl (b : Board w) : Below b b :=
  ⟨rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Below.trans (u : Below b q) (v : Below q p) : Below b p :=
  ⟨u.height.trans v.height, fun c => Nat.le_trans (u.le c) (v.le c),
    fun c y e => (u.agree c y e).trans (v.agree c y (Nat.lt_of_lt_of_le e (u.le c)))⟩

theorem Below.four (u : Below b p) {x : Bool} (win : Four b x) : Four p x := by
  obtain ⟨cs, off, z, pat, cells⟩ := win
  refine ⟨cs, off, z, pat, fun i => ?_⟩
  obtain ⟨lim, ht, mark⟩ := cells i
  exact ⟨u.height ▸ lim, Nat.lt_of_lt_of_le ht (u.le _), (u.agree _ _ ht).symm.trans mark⟩

theorem below_play (b : Board w) (c : Fin w) (x : Bool) : Below b (play b c x) := by
  refine ⟨rfl, fun i => ?_, fun i y hy => ?_⟩
  · simp only [play]
    split <;> omega
  · simp [play, Nat.ne_of_lt hy]

theorem Below.put (u : Below b p) {c : Fin w} {x : Bool}
    (space : b.ht c < p.ht c) (color : p.stone c (b.ht c) = x) :
    Below (play b c x) p := by
  refine ⟨u.height, fun i => ?_, fun i y hy => ?_⟩
  · by_cases eq : i = c
    · subst i
      simpa only [play, ite_true] using Nat.succ_le_of_lt space
    · simpa only [play, ite_eq_right eq] using u.le i
  · simp only [play] at hy ⊢
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact color.symm
    · next h =>
      apply u.agree
      split at hy
      · next eq => have := mt (And.intro eq) h; omega
      · exact hy

theorem whiteClear {c : Fin w} (safe : ¬ Four b false) :
    ¬ Four (play b c true) false := by
  rintro ⟨cs, off, z, pat, cells⟩
  apply safe
  refine ⟨cs, off, z, pat, fun i => ?_⟩
  obtain ⟨lim, ht, mark⟩ := cells i
  refine ⟨lim, ?_⟩
  simp only [play] at ht mark
  split at mark
  · contradiction
  · next ne =>
    refine ⟨?_, mark⟩
    split at ht
    · next eq => have := mt (And.intro eq) ne; omega
    · exact ht

private def room (b : Board w) (l : List (Fin w)) :=
  (l.map fun c => b.h - b.ht c).sum

private theorem room_drop {c : Fin w} {x : Bool} (f : Free b c)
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

/-- An invariant may resume itself after a reply, or hand over to an established
    win. Every actual move consumes a cell, so no fairness premise is needed. -/
theorem forceWhite (I : Board w → Prop) (start : I b) (clear : ¬ Four b false)
    (step : ∀ q, I q → ¬ Four q false → ¬ Four q true → (∃ c, Free q c) ∧
      ∀ c, Free q c → ¬ Four (play q c false) false ∧
        ∃ d, Free (play q c false) d ∧
          (I (play (play q c false) d true) ∨ WinFor false (play (play q c false) d true))) :
    WinFor false b := by
  suffices aux : ∀ n q, room q (List.finRange w) = n → I q → ¬ Four q false →
      WinFor false q from aux _ _ rfl start clear
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro q rfl iq safe
    by_cases won : Four q true
    · exact .terminal won safe
    obtain ⟨nonfull, replies⟩ := step q iq safe won
    refine .black ⟨safe, won, nonfull⟩ fun c f => ?_
    obtain ⟨guard, d, g, back⟩ := replies c f
    by_cases already : Four (play q c false) true
    · exact .terminal already guard
    refine .white ⟨guard, already, d, g⟩ d g ?_
    rcases back with next | win
    · exact ih _ (Nat.lt_trans ((room_drop (x := true) g _).2 (List.mem_finRange d))
        ((room_drop f _).2 (List.mem_finRange c))) _ rfl next (whiteClear guard)
    · exact win

/-- Colour every proposed extension by alternating Black, White in that column. -/
def capped (b : Board w) (k : Fin w → Nat) : Board w :=
  ⟨b.h, k, fun c y => if y < b.ht c then b.stone c y else decide (y % 2 ≠ b.ht c % 2)⟩

def filled (b : Board w) : Board w := capped b fun _ => b.h

variable {k : Fin w → Nat}

theorem below_capped (lo : ∀ i, b.ht i ≤ k i) : Below b (capped b k) :=
  ⟨rfl, lo, fun _ _ e => (ite_eq_left e).symm⟩

/-- A whole number of Black/White pairs has been played in each file. -/
structure Phase (b : Board w) (k : Fin w → Nat) (q : Board w) : Prop where
  low : Below b q
  high : Below q (capped b k)
  parity : ∀ i, q.ht i % 2 = b.ht i % 2

theorem Phase.attack (s : Phase b k q) {c : Fin w} (e : q.ht c < k c) :
    Below (play q c false) (capped b k) := by
  refine s.high.put e ?_
  simp [capped, Nat.not_lt.mpr (s.low.le c), s.parity]

theorem Phase.pair (s : Phase b k q) {c : Fin w} (e : q.ht c + 1 < k c) :
    Phase b k (play (play q c false) c true) := by
  have h := s.attack (Nat.lt_of_succ_lt e)
  refine ⟨(s.low.trans (below_play ..)).trans (below_play ..), h.put ?_ ?_, fun i => ?_⟩
  · simpa only [play, capped, ite_true]
  · have lo := s.low.le c
    have par := s.parity c
    simp only [play, capped, ite_true, ite_eq_right (show ¬ q.ht c + 1 < b.ht c by omega)]
    exact decide_eq_true (by omega)
  · have par := s.parity i
    simp only [play]
    split <;> omega

/-- For each eventual Black four and each possible last attacking cell, use
    only guaranteed earlier stones. An older Black attack has already received
    its White cap and therefore requires a height of at least r+2. -/
def Timing (b : Board w) (k : Fin w → Nat) : Prop :=
  ∀ (cs : Fin 4 → Fin w) (off : Fin 4 → Nat) (z : Nat), Pattern cs off →
    (∀ i, z + off i < b.h ∧ z + off i < k (cs i) ∧
      (capped b k).stone (cs i) (z + off i) = false) →
    ∀ (last : Fin 4), b.ht (cs last) ≤ z + off last →
    ∀ t : Fin w → Nat, (∀ c, b.ht c ≤ t c) →
    (∀ i, let r := z + off i
          let c := cs i
          r < b.ht c ∨ (if c = cs last ∧ r = z + off last then r else r + 2) ≤ t c) →
    Four (capped b t) true

theorem timing_vacuous (safe : ¬ Four (capped b k) false) : Timing b k :=
  fun cs off z pat cells => (safe ⟨cs, off, z, pat, cells⟩).elim

theorem Timing.guard (time : Timing b k) (s : Phase b k q)
    (safe : ¬ Four q false) (live : ¬ Four q true) {c : Fin w} (e : q.ht c < k c) :
    ¬ Four (play q c false) false := by
  rintro ⟨cs, off, z, pat, cells⟩
  have endgame := s.attack e
  have all : ∀ i, z + off i < b.h ∧ z + off i < k (cs i) ∧
      (capped b k).stone (cs i) (z + off i) = false := by
    intro i
    obtain ⟨lim, ht, mark⟩ := cells i
    exact ⟨endgame.height ▸ lim, Nat.lt_of_lt_of_le ht (endgame.le _),
      (endgame.agree _ _ ht).symm.trans mark⟩
  have final : ∃ i, cs i = c ∧ z + off i = q.ht c := by
    apply Classical.byContradiction
    intro none
    apply safe
    refine ⟨cs, off, z, pat, fun i => ?_⟩
    obtain ⟨lim, ht, mark⟩ := cells i
    have small : z + off i < q.ht (cs i) := by
      simp only [play] at ht
      split at ht
      · next eq =>
        rw [eq] at ht ⊢
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) (fun ee => none ⟨i, eq, ee⟩)
      · exact ht
    exact ⟨lim, small, ((below_play q c false).agree _ _ small).trans mark⟩
  obtain ⟨last, eq, row⟩ := final
  have trunc : Below (capped b q.ht) q :=
    ⟨s.low.height, fun _ => Nat.le_refl _, fun i y h => (s.high.agree i y h).symm⟩
  apply live
  apply trunc.four
  refine time cs off z pat all last (by rw [row, eq]; exact s.low.le c) q.ht s.low.le ?_
  intro i
  dsimp only
  by_cases old : z + off i < b.ht (cs i)
  · exact .inl old
  right
  have ht := (cells i).2.1
  have black := (all i).2.2
  simp [capped, old] at black
  have par := s.parity (cs i)
  simp only [play] at ht
  rw [eq, row]
  by_cases col : cs i = c
  · rw [col] at ht black par ⊢
    simp only [ite_true, true_and] at ht ⊢
    split <;> omega
  · simp only [col, false_and, ite_false] at ht ⊢
    omega

/-- A script may stop before the physical roof. For each column ending on
    a White move, it must have won by that stop. For a column ending on a
    Black move, a new script takes over at the last attack. -/
theorem phaseWin (b : Board w) (k : Fin w → Nat)
    (bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h)
    (safe : ¬ Four b false) (time : Timing b k)
    (finish : (∀ c, k c % 2 = b.ht c % 2) → Four (capped b k) true)
    (urgent : ∀ c, k c < b.h → k c % 2 = b.ht c % 2 →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true)
    (switch : ∀ q, Phase b k q → ¬ Four q false → ¬ Four q true →
      ∀ c, q.ht c + 1 = k c → ¬ Four (play q c false) false →
        ∃ d, Free (play q c false) d ∧ WinFor false (play (play q c false) d true)) :
    WinFor false b := by
  have start : Phase b k b :=
    ⟨Below.refl _, below_capped (fun c => (bounds c).1), fun _ => rfl⟩
  refine forceWhite (Phase b k) start safe ?_
  intro q s clear live
  have le : ∀ i, q.ht i ≤ k i := s.high.le
  constructor
  · apply Classical.byContradiction
    intro full
    have eq (i : Fin w) : k i = q.ht i := by
      have no : ¬ q.ht i < q.h := fun f => full ⟨i, f⟩
      have := (bounds i).2
      have := s.low.height
      have := le i
      omega
    have cap : Below (capped b k) q := by
      refine ⟨s.low.height, fun i => Nat.le_of_eq (eq i), fun i y h => ?_⟩
      exact (s.high.agree i y (by change y < k i at h; rwa [eq] at h)).symm
    exact live (cap.four (finish fun i => by rw [eq]; exact s.parity i))
  intro c f
  have lt : q.ht c < k c := by
    refine Nat.lt_of_le_of_ne (le c) ?_
    intro e
    have lim : k c < b.h := by rw [← e, s.low.height]; exact f
    have par : k c % 2 = b.ht c % 2 := by rw [← e]; exact s.parity c
    have lower : ∀ d, (if d = c then k c else b.ht d) ≤ q.ht d := by
      intro d
      split
      · next eq => rw [eq, e]; exact Nat.le_refl _
      · exact s.low.le d
    have cap : Below (capped b (fun d => if d = c then k c else b.ht d)) q :=
      ⟨s.low.height, lower, fun i y h =>
        (s.high.agree i y (Nat.lt_of_lt_of_le h (lower i))).symm⟩
    exact live (cap.four (urgent c lim par))
  have guard := time.guard s clear live lt
  refine ⟨guard, ?_⟩
  by_cases last : q.ht c + 1 = k c
  · obtain ⟨d, fd, win⟩ := switch q s clear live c last guard
    exact ⟨d, fd, .inr win⟩
  · have room : q.ht c + 1 < k c := by omega
    refine ⟨c, ?_, .inl (s.pair room)⟩
    simp only [Free, play, ite_true, ← s.low.height]
    exact Nat.lt_of_lt_of_le room (bounds c).2

/-- Ordinary column pairing with static stops and an earlier-win test. -/
theorem oplLT (b : Board w) (k : Fin w → Nat)
    (bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (safe : ¬ Four b false) (time : Timing b k)
    (hit : Four (capped b k) true)
    (urgent : ∀ c, k c < b.h →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true) :
    WinFor false b := by
  refine phaseWin b k (fun i => ⟨(bounds i).1, (bounds i).2.1⟩) safe time
    (fun _ => hit) (fun i h _ => urgent i h) ?_
  intro q s _ _ c last _
  have := s.parity c
  have := (bounds c).2.2
  omega

theorem opl (b : Board w) (k : Fin w → Nat)
    (bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (safe : ¬ Four (capped b k) false)
    (hit : Four (capped b k) true)
    (urgent : ∀ c, k c < b.h →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true) :
    WinFor false b :=
  oplLT b k bounds (fun h => safe ((below_capped (fun i => (bounds i).1)).four h))
    (timing_vacuous safe) hit urgent

theorem sameColumn (b : Board w)
    (par : ∀ c, b.ht c % 2 = b.h % 2)
    (safe : ¬ Four (filled b) false) (hit : Four (filled b) true) :
    WinFor false b := by
  -- Heights beyond the board are carried through unchanged.
  let endHt := fun c => max (b.ht c) b.h
  have eq (x : Bool) : Four (filled b) x ↔ Four (capped b endHt) x := by
    constructor
    · rintro ⟨a, d, z, pat, cells⟩
      exact ⟨a, d, z, pat, fun i => ⟨(cells i).1,
        Nat.lt_of_lt_of_le (cells i).1 (Nat.le_max_right ..), (cells i).2.2⟩⟩
    · rintro ⟨a, d, z, pat, cells⟩
      exact ⟨a, d, z, pat, fun i => ⟨(cells i).1, (cells i).1, (cells i).2.2⟩⟩
  have base : Phase b endHt b :=
    ⟨Below.refl _, below_capped (fun _ => Nat.le_max_left ..), fun _ => rfl⟩
  refine forceWhite (Phase b endHt) base
    (fun h => safe ((eq _).mpr (base.high.four h))) ?_
  intro q s _ live
  constructor
  · apply Classical.byContradiction
    intro full
    apply live
    obtain ⟨a, d, z, pat, cells⟩ := hit
    refine ⟨a, d, z, pat, fun i => ?_⟩
    have lim : z + d i < q.h := s.low.height ▸ (cells i).1
    have ht : z + d i < q.ht (a i) :=
      Nat.lt_of_lt_of_le lim (Nat.le_of_not_lt fun f => full ⟨a i, f⟩)
    exact ⟨lim, ht, (s.high.agree _ _ ht).trans (cells i).2.2⟩
  intro c f
  have p := (s.parity c).trans (par c)
  have h := s.low.height
  unfold Free at f
  have e : q.ht c + 1 < b.h := by omega
  have d : q.ht c + 1 < endHt c := Nat.lt_of_lt_of_le e (Nat.le_max_right ..)
  refine ⟨fun win => safe ((eq _).mpr ((s.attack (Nat.lt_of_succ_lt d)).four win)),
    c, ?_, .inl (s.pair d)⟩
  simpa only [Free, play, ite_true, ← h]

end C4EvenTheory

/-! ## Lift -/

/-!
An ordinary same-column script needs only *one* row of headroom to lift.
All columns reaching the old ceiling finish on White. A Black diagonal
crossing the ceiling would need consecutive rows of the same parity.
Above it, a Black horizontal line has a prior White line immediately below.
-/

namespace C4EvenTheory

variable {w H : Nat} {b : Board w} {k : Fin w → Nat}

def raise (b : Board w) (H : Nat) : Board w := { b with h := H }

def raiseCut (b : Board w) (k : Fin w → Nat) (H : Nat) (c : Fin w) : Nat :=
  if k c = b.h then H else k c

theorem growFour {x : Bool} {j : Fin w → Nat} (h : b.h ≤ H)
    (inc : ∀ c, k c ≤ j c) (win : Four (capped b k) x) :
    Four (capped (raise b H) j) x := by
  obtain ⟨cs, off, z, pat, cells⟩ := win
  exact ⟨cs, off, z, pat, fun i => ⟨Nat.lt_of_lt_of_le (cells i).1 h,
    Nat.lt_of_lt_of_le (cells i).2.1 (inc _), (cells i).2.2⟩⟩

theorem high_rows {cs : Fin 4 → Fin w} {off : Fin 4 → Nat} {z : Nat}
    (room : ∀ c, b.ht c < b.h)
    (bounds : ∀ c, k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (pat : Pattern cs off)
    (cells : ∀ i, z + off i < raiseCut b k H (cs i) ∧
      (capped b k).stone (cs i) (z + off i) = false)
    (high : ¬ ∀ i, z + off i < b.h) : b.h ≤ z := by
  have color (i : Fin 4) (near : b.h ≤ z + off i + 1) :
      (z + off i) % 2 = b.h % 2 := by
    obtain ⟨ht, black⟩ := cells i
    have lo := room (cs i)
    simp [capped, show ¬ z + off i < b.ht (cs i) by omega] at black
    have eq : k (cs i) = b.h := by
      by_cases e : k (cs i) = b.h
      · exact e
      · simp only [raiseCut, ite_eq_right e] at ht
        have := (bounds (cs i)).1
        omega
    exact black.trans ((bounds (cs i)).2.symm.trans (congrArg (· % 2) eq))
  have slope (hi prev : Fin 4) (top : off hi = 3) (mid : off prev = 2)
      (maxOff : ∀ i, off i ≤ 3) : False := by
    have tall : b.h ≤ z + 3 := Nat.le_of_not_lt (fun h =>
      high (fun i => Nat.lt_of_le_of_lt (Nat.add_le_add_left (maxOff i) _) h))
    have a := color hi (by omega)
    have d := color prev (by omega)
    omega
  rcases pat with ⟨_, up⟩ | ⟨_, flat | up | dn⟩
  · exact (slope 3 2 (up 3) (up 2) fun i => by rw [up]; omega).elim
  · exact Nat.le_of_not_lt fun lt => high fun i => by rw [flat]; exact lt
  · exact (slope 3 2 (up 3) (up 2) fun i => by rw [up]; omega).elim
  · exact (slope 0 1 (dn 0) (dn 1) fun i => by rw [dn]; omega).elim

/-- The earlier-win test transports even when the finite script used timing.
    It is enough that no base column is already full. -/
theorem Timing.lift (time : Timing b k) (room : ∀ c, b.ht c < b.h)
    (bounds : ∀ c, k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (le : b.h ≤ H) : Timing (raise b H) (raiseCut b k H) := by
  intro cs off z pat cells last fresh t low need
  by_cases short : ∀ i, z + off i < b.h
  · have old (i : Fin 4) : z + off i < b.h ∧ z + off i < k (cs i) ∧
        (capped b k).stone (cs i) (z + off i) = false := by
      refine ⟨short i, ?_, (cells i).2.2⟩
      by_cases e : k (cs i) = b.h
      · rw [e]; exact short i
      · simpa only [raiseCut, ite_eq_right e] using (cells i).2.1
    exact growFour le (fun _ => Nat.le_refl _) (time cs off z pat old last fresh t low need)
  · have hi := high_rows (H := H) room bounds pat (fun i => (cells i).2) short
    have pos := room (cs 0)
    refine ⟨cs, off, z - 1, pat, fun i => ?_⟩
    have lo := room (cs i)
    have lim : z + off i < H := (cells i).1
    have used := need i
    have ink : (capped b k).stone (cs i) (z + off i) = false := (cells i).2.2
    simp [capped, show ¬ z + off i < b.ht (cs i) by omega] at ink
    change z - 1 + off i < H ∧ z - 1 + off i < t (cs i) ∧
      (capped b t).stone (cs i) (z - 1 + off i) = true
    simp only [raise] at used
    refine ⟨by omega, ?_, ?_⟩
    · split at used <;> omega
    · simp only [capped, ite_eq_right (show ¬ z - 1 + off i < b.ht (cs i) by omega)]
      exact decide_eq_true (by omega)

theorem oplLTLift (b : Board w) (k : Fin w → Nat)
    (bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (safe : ¬ Four b false) (time : Timing b k)
    (hit : Four (capped b k) true)
    (urgent : ∀ c, k c < b.h →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true)
    (H : Nat) (room : ∀ c, b.ht c < b.h) (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    WinFor false (raise b H) := by
  have inc (i : Fin w) : k i ≤ raiseCut b k H i := by
    unfold raiseCut
    split <;> omega
  refine oplLT (raise b H) (raiseCut b k H) ?_ ?_
    (time.lift room (fun c => (bounds c).2) le) (growFour le inc hit) ?_
  · intro c
    obtain ⟨lo, hi, eq⟩ := bounds c
    simp only [raiseCut, raise]
    split <;> omega
  · rintro ⟨cs, off, z, pat, cells⟩
    exact safe ⟨cs, off, z, pat, fun i =>
      ⟨Nat.lt_trans (cells i).2.1 (room _), (cells i).2⟩⟩
  · intro c h
    have lt : k c < b.h := by
      have := (bounds c).2.1
      simp only [raiseCut, raise] at h
      split at h <;> omega
    apply growFour le _ (urgent c lt)
    intro i
    split
    · exact inc c
    · exact Nat.le_refl _

/-- An ordinary finite capped certificate lifts to every taller board of
    equal parity if each stack has at least one free cell. -/
theorem oplLift (b : Board w) (k : Fin w → Nat)
    (bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2)
    (safe : ¬ Four (capped b k) false) (hit : Four (capped b k) true)
    (urgent : ∀ c, k c < b.h →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true)
    (H : Nat) (room : ∀ c, b.ht c < b.h) (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    WinFor false (raise b H) :=
  oplLTLift b k bounds (fun h => safe ((below_capped (fun i => (bounds i).1)).four h))
    (timing_vacuous safe) hit urgent H room le par

end C4EvenTheory

/-! ## StrongLeaf -/

/-!
Paired files can change phase. In an immediate exchange either active file
may be attacked first. In a delayed exchange a full file triggers a reply
in its mate. The latter can reserve consecutive winning rows, one for
each possible phase of play.
-/

namespace C4EvenTheory

variable {w : Nat} {b q : Board w} {k r t : Fin w → Nat} {i j : Fin w}

structure OPL (b : Board w) (k : Fin w → Nat) : Prop where
  bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2
  safe : ¬ Four (capped b k) false
  hit : Four (capped b k) true
  urgent : ∀ c, k c < b.h →
    Four (capped b (fun d => if d = c then k c else b.ht d)) true

theorem Phase.extend (s : Phase b k q) (le : ∀ c, k c ≤ r c) : Phase b r q :=
  ⟨s.low, s.high.trans ⟨rfl, le, fun _ _ _ => rfl⟩, s.parity⟩

theorem Phase.ink (s : Phase b k q) (i : Fin w) (y : Nat) :
    (capped q k).stone i y = (capped b k).stone i y := by
  by_cases old : y < q.ht i
  · exact (ite_eq_left old).trans (s.high.agree _ _ old)
  · have := s.low.le i
    simp [capped, old, show ¬ y < b.ht i by omega, s.parity]

theorem Phase.one (s : Phase b k q) (i : Fin w) :
    Below (capped b (fun c => if c = i then k i else b.ht c))
      (capped q (fun c => if c = i then k i else q.ht c)) := by
  refine ⟨s.low.height, fun c => ?_, fun c y _ => (s.ink c y).symm⟩
  simp only [capped]
  split
  · exact Nat.le_refl _
  · exact s.low.le c

theorem Phase.stop (s : Phase b k q) (e : q.ht i = k i)
    (hit : Four (capped b (fun c => if c = i then k i else b.ht c)) true) :
    Four q true := by
  have below : Below (capped b (fun c => if c = i then k i else b.ht c)) q := by
    have le (c : Fin w) : (if c = i then k i else b.ht c) ≤ q.ht c := by
      split
      · next eq => rw [eq, e]; exact Nat.le_refl _
      · exact s.low.le c
    exact ⟨s.low.height, le, fun c y h =>
      (s.high.agree c y (Nat.lt_of_lt_of_le h (le c))).symm⟩
  exact below.four hit

/-- The test on a post-exchange board also protects every intervening
    attack before the exchange. -/
private structure Leg (b : Board w) (k : Fin w → Nat) : Prop where
  bounds : ∀ c, b.ht c ≤ k c ∧ k c ≤ b.h ∧ k c % 2 = b.ht c % 2
  guard : ∀ {a : Board w} {c}, ¬ Four a true →
    Below (play a c false) (capped b k) → ¬ Four (play a c false) false
  hit : Four (capped b k) true
  urgent : ∀ c, k c < b.h →
    Four (capped b (fun d => if d = c then k c else b.ht d)) true

private theorem OPL.leg (plan : OPL b k) : Leg b k :=
  ⟨plan.bounds, fun _ sub h => plan.safe (sub.four h), plan.hit, plan.urgent⟩

private theorem Leg.resume (plan : Leg b k) (s : Phase b k q)
    (clear : ¬ Four q false) : WinFor false q := by
  refine forceWhite (Phase b k) s clear ?_
  intro a u _ live
  constructor
  · apply Classical.byContradiction
    intro full
    have le (i : Fin w) : k i ≤ a.ht i := Nat.le_trans
      (u.low.height ▸ (plan.bounds i).2.1) (Nat.le_of_not_lt fun f => full ⟨i, f⟩)
    have back : Below (capped b k) a :=
      ⟨u.low.height, le, fun i y h =>
        (u.high.agree i y (Nat.lt_of_lt_of_le h (le i))).symm⟩
    exact live (back.four plan.hit)
  intro c f
  have ht : a.ht c ≤ k c := u.high.le c
  have h := u.low.height
  unfold Free at f
  by_cases stop : a.ht c = k c
  · exact (live (u.stop stop (plan.urgent c (by omega)))).elim
  obtain ⟨_, lim, par⟩ := plan.bounds c
  have := u.parity c
  have more : a.ht c + 1 < k c := by omega
  exact ⟨plan.guard live (u.attack (Nat.lt_of_succ_lt more)), c,
    by simp only [Free, play, ite_true]; omega, .inl (u.pair more)⟩

/-- A certificate remains usable after any prefix of its prescribed pairs. -/
theorem OPL.resume (plan : OPL b k) (s : Phase b k q) : WinFor false q :=
  plan.leg.resume s (fun h => plan.safe (s.high.four h))

/-- Replay a move in an untouched file, leaving all other cutoffs alone. -/
theorem Phase.sync (s : Phase b k q) (same : q.ht i = b.ht i) (x : Bool) :
    Phase (play b i x) (fun c => if c = i then b.ht i + 1 else k c) (play q i x) := by
  constructor
  · refine ⟨s.low.height, fun c => ?_, fun c y h => ?_⟩
    · simp only [play]
      have := s.low.le c
      split <;> omega
    · by_cases eq : c = i
      · subst c
        simp only [play, same, true_and, ite_true] at h ⊢
        split
        · rfl
        · exact s.low.agree _ _ (by omega)
      · simp only [play, eq, false_and, ite_false] at h ⊢
        exact s.low.agree _ _ h
  · refine ⟨s.high.height, fun c => ?_, fun c y h => ?_⟩
    · by_cases eq : c = i
      · subst c
        simp [play, capped, same]
      · simpa only [play, capped, ite_eq_right eq] using s.high.le c
    · by_cases eq : c = i
      · subst c
        simp only [play, same, ite_true] at h
        simp only [play, capped, same, true_and, ite_true, ite_eq_left h]
        split
        · rfl
        · exact (s.low.agree _ _ (by omega)).symm
      · simp only [play, eq, false_and, ite_false, capped] at h ⊢
        exact s.high.agree _ _ h
  · intro c
    by_cases eq : c = i
    · subst c
      simp only [play, same, ite_true]
    · simpa only [play, ite_eq_right eq] using s.parity c

def exchange (b : Board w) (i j : Fin w) := play (play b i false) j true

theorem Phase.exchange (s : Phase b k q) (ne : i ≠ j)
    (a : q.ht i = b.ht i) (d : q.ht j = b.ht j)
    (fit : ∀ c, c ≠ i → c ≠ j → k c ≤ r c)
    (lo : ∀ c, (C4EvenTheory.exchange b i j).ht c ≤ r c) :
    Phase (C4EvenTheory.exchange b i j) r (C4EvenTheory.exchange q i j) := by
  have u := s.sync a false
  have e : (play q i false).ht j = (play b i false).ht j := by
    simp only [play, ite_eq_right (Ne.symm ne), d]
  refine (u.sync e true).extend ?_
  intro c
  by_cases ei : c = i
  · subst c
    simpa only [C4EvenTheory.exchange, play, ite_eq_right ne, ite_true] using lo i
  by_cases ej : c = j
  · subst c
    simpa only [C4EvenTheory.exchange, play, ite_true] using lo j
  simpa only [ite_eq_right ei, ite_eq_right ej] using fit c ei ej

abbrev PassiveStops (b : Board w) (i j : Fin w) (k r t : Fin w → Nat) : Prop :=
  ∀ c, c ≠ i → c ≠ j → b.ht c ≤ k c ∧ k c ≤ b.h ∧
    k c % 2 = b.ht c % 2 ∧ k c ≤ r c ∧ k c ≤ t c ∧ (k c < b.h →
      Four (capped b (fun d => if d = c then k c else b.ht d)) true)

private theorem exchangeWin (b : Board w) (i j : Fin w) (k r t : Fin w → Nat)
    (ne : i ≠ j) (fi : Free b i) (fj : Free b j)
    (passive : PassiveStops b i j k r t) (clear : ¬ Four b false)
    (ij : Leg (exchange b i j) r) (ji : Leg (exchange b j i) t) :
    WinFor false b := by
  let K := fun c => if c = i ∨ c = j then b.ht c else k c
  have same {a : Board w} (s : Phase b K a) (c : Fin w) (e : c = i ∨ c = j) :
      a.ht c = b.ht c :=
    Nat.le_antisymm (by simpa only [K, capped, ite_eq_left e] using s.high.le c) (s.low.le c)
  have post {a : Board w} (s : Phase b K a) : Phase (exchange b i j) r (exchange a i j) :=
    s.exchange ne (same s i (.inl rfl)) (same s j (.inr rfl))
      (fun c p q => by simpa [K, p, q] using (passive c p q).2.2.2.1)
      (fun c => (ij.bounds c).1)
  have start : Phase b K b := by
    refine ⟨Below.refl _, below_capped ?_, fun _ => rfl⟩
    intro c
    unfold K
    split
    · exact Nat.le_refl _
    · next h => exact (passive c (fun e => h (.inl e)) (fun e => h (.inr e))).1
  refine forceWhite (Phase b K) start clear ?_
  intro q s _ live
  have a := same s i (.inl rfl)
  have d := same s j (.inr rfl)
  have h := s.low.height
  refine ⟨⟨i, by simpa only [Free, a, ← h] using fi⟩, fun c f => ?_⟩
  by_cases ei : c = i
  · subst c
    have u := post s
    have guard := ij.guard live ((below_play ..).trans u.high)
    exact ⟨guard,
      j, by simpa only [Free, play, ite_eq_right (Ne.symm ne), d, ← h] using fj,
      .inr (ij.resume u (whiteClear guard))⟩
  by_cases ej : c = j
  · subst c
    have u := s.exchange (Ne.symm ne) d a
      (r := t) (fun c p q => by simpa [K, p, q] using (passive c q p).2.2.2.2.1)
      (fun c => (ji.bounds c).1)
    have guard := ji.guard live ((below_play ..).trans u.high)
    exact ⟨guard,
      i, by simpa only [Free, play, ite_eq_right ne, a, ← h] using fi,
      .inr (ji.resume u (whiteClear guard))⟩
  obtain ⟨_, lim, par, _, _, urgent⟩ := passive c ei ej
  have cap : K c = k c := by simp [K, ei, ej]
  have upper : q.ht c ≤ K c := s.high.le c
  have room : q.ht c + 1 < K c := by
    have := s.parity c
    unfold Free at f
    by_cases e : q.ht c = K c
    · exact (live (s.stop e (by rw [cap]; exact urgent (by omega)))).elim
    · omega
  have back := s.pair room
  have sub : Below (play q c false) (capped (exchange b i j) r) :=
    (below_play ..).trans ((below_play ..).trans ((below_play ..).trans (post back).high))
  exact ⟨ij.guard live sub,
    c, by simp only [Free, play, ite_true]; omega, .inl back⟩

private theorem OPL.before (ij : OPL (exchange b i j) r) : ¬ Four b false := by
  have start := below_capped (b := exchange b i j) (k := r) fun c => (ij.bounds c).1
  exact fun h => ij.safe (start.four (((below_play ..).trans (below_play ..)).four h))

/-- Pair two active files immediately on first contact. The other files
    may have lower stops that force White's win before either is attacked.
    The two post-exchange plans can choose different cutoffs. -/
theorem cross (b : Board w) (i j : Fin w) (k r t : Fin w → Nat)
    (ne : i ≠ j) (fi : Free b i) (fj : Free b j) (passive : PassiveStops b i j k r t)
    (ij : OPL (exchange b i j) r) (ji : OPL (exchange b j i) t) :
    WinFor false b :=
  exchangeWin b i j k r t ne fi fj passive ij.before ij.leg ji.leg

private theorem OPL.tall (plan : OPL b k) {H : Nat}
    (room : ∀ c, b.ht c < b.h) (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    Leg (raise b H) (raiseCut b k H) := by
  have inc (i : Fin w) : k i ≤ raiseCut b k H i := by
    unfold raiseCut
    split <;> omega
  refine ⟨?_, ?_, growFour le inc plan.hit, ?_⟩
  · intro c
    obtain ⟨lo, hi, eq⟩ := plan.bounds c
    simp only [raiseCut, raise]
    split <;> omega
  · intro a c live sub
    rintro ⟨cs, off, z, pat, cells⟩
    have all (i : Fin 4) : z + off i < raiseCut b k H (cs i) ∧
        (capped b k).stone (cs i) (z + off i) = false := by
      obtain ⟨_, ht, mark⟩ := cells i
      exact ⟨Nat.lt_of_lt_of_le ht (sub.le _), (sub.agree _ _ ht).symm.trans mark⟩
    by_cases low : ∀ i, z + off i < b.h
    · apply plan.safe
      refine ⟨cs, off, z, pat, fun i => ⟨low i, ?_, (all i).2⟩⟩
      by_cases eq : k (cs i) = b.h
      · simpa only [capped, eq] using low i
      · simpa only [capped, raiseCut, ite_eq_right eq] using (all i).1
    have hi := high_rows room (fun j => (plan.bounds j).2) pat all low
    apply live
    refine ⟨cs, off, z - 1, pat, fun i => ?_⟩
    have lo := room (cs i)
    obtain ⟨lim, ht, _⟩ := cells i
    simp only [play] at lim ht
    have used : z - 1 + off i < a.ht (cs i) := by split at ht <;> omega
    have below : Below a (capped (raise b H) (raiseCut b k H)) := (below_play ..).trans sub
    refine ⟨by omega, used, (below.agree _ _ used).trans ?_⟩
    have ink := (all i).2
    simp [capped, show ¬ z + off i < b.ht (cs i) by omega] at ink
    change (capped b k).stone (cs i) (z - 1 + off i) = true
    simp only [capped, ite_eq_right (show ¬ z - 1 + off i < b.ht (cs i) by omega)]
    exact decide_eq_true (by omega)
  · intro c h
    have old : k c < b.h := by
      have := (plan.bounds c).2.1
      simp only [raiseCut, raise] at h
      split at h <;> omega
    apply growFour le _ (plan.urgent c old)
    intro i
    split
    · exact inc c
    · exact Nat.le_refl _

/-- Lift the entire exchange, including an arbitrarily long delay in the
    passive files. Both orders occupy the same two cells. -/
theorem crossLift (b : Board w) (i j : Fin w) (k r t : Fin w → Nat)
    (ne : i ≠ j) (fi : Free b i) (fj : Free b j) (passive : PassiveStops b i j k r t)
    (ij : OPL (exchange b i j) r) (ji : OPL (exchange b j i) t)
    (H : Nat) (roomIJ : ∀ c, (exchange b i j).ht c < b.h)
    (le : b.h ≤ H) (par : H % 2 = b.h % 2) : WinFor false (raise b H) := by
  have roomJI (c : Fin w) : (exchange b j i).ht c < b.h := by
    have h := roomIJ c
    simp only [exchange, play] at h ⊢
    by_cases a : c = i <;> by_cases d : c = j <;> simp [a, d, ne, Ne.symm ne] at h ⊢ <;> omega
  refine exchangeWin (raise b H) i j (raiseCut b k H) (raiseCut b r H) (raiseCut b t H)
    ne (Nat.lt_of_lt_of_le fi le) (Nat.lt_of_lt_of_le fj le) ?_ ?_
    (ij.tall roomIJ le par) (ji.tall roomJI le par)
  · intro c ei ej
    obtain ⟨lo, hi, eq, ri, ti, win⟩ := passive c ei ej
    have rhi : r c ≤ b.h := (ij.bounds c).2.1
    have thi : t c ≤ b.h := (ji.bounds c).2.1
    by_cases cap : k c = b.h
    · have rc : r c = b.h := by omega
      have tc : t c = b.h := by omega
      simp only [raiseCut, raise, cap, rc, tc, ite_true]
      exact ⟨by omega, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
        fun e => (Nat.lt_irrefl _ e).elim⟩
    have fixed : raiseCut b k H c = k c := ite_eq_right cap
    rw [fixed]
    refine ⟨lo, Nat.le_trans hi le, eq, ?_, ?_, fun _ => ?_⟩
    · unfold raiseCut
      split <;> omega
    · unfold raiseCut
      split <;> omega
    · exact growFour le (fun _ => Nat.le_refl _) (win (Nat.lt_of_le_of_ne hi cap))
  · rintro ⟨cs, off, z, pat, cells⟩
    apply ij.before
    have sub : Below b (exchange b i j) := (below_play ..).trans (below_play ..)
    exact ⟨cs, off, z, pat, fun a => ⟨Nat.lt_trans
      (Nat.lt_of_lt_of_le (cells a).2.1 (sub.le _)) (roomIJ _), (cells a).2⟩⟩

end C4EvenTheory

/-! ## Switch -/

/-!
One delayed exchange with two consecutive static targets. The first
target covers ordinary replies until the other file fills. White then
puts the extra reply in the target file and switches to the other target.
Only the row of that reply matters. No search over interleavings of the
remaining file pairs is required.
-/

namespace C4EvenTheory

variable {w : Nat} {b q : Board w} {k : Fin w → Nat} {m s : Fin w}
  {r v u : Nat}

/-- Earlier-win evidence persists after any prefix of paired replies. -/
theorem Timing.resume (time : Timing b k) (p : Phase b k q) : Timing q k := by
  intro cs off z pat line last fresh t lo need
  have old (i : Fin 4) : z + off i < b.h ∧ z + off i < k (cs i) ∧
      (capped b k).stone (cs i) (z + off i) = false :=
    ⟨p.low.height.symm ▸ (line i).1, (line i).2.1,
      (p.ink _ _).symm.trans (line i).2.2⟩
  have sub : Below (capped b t) (capped q t) :=
    ⟨p.low.height, fun _ => Nat.le_refl _, fun i y _ => (p.ink i y).symm⟩
  apply sub.four
  refine time cs off z pat old last (Nat.le_trans (p.low.le _) fresh)
    t (fun i => Nat.le_trans (p.low.le i) (lo i)) ?_
  intro i
  rcases need i with taken | bound
  · by_cases prior : z + off i < b.ht (cs i)
    · exact .inl prior
    have color := (old i).2.2
    simp [capped, prior] at color
    have := p.parity (cs i)
    have := lo (cs i)
    right
    split <;> omega
  · exact .inr bound

/-- A static target means that owning this cell, together with the fixed
    position, suffices. The cell need not be playable yet. -/
def Target (b : Board w) (s : Fin w) (r : Nat) : Prop :=
  ∀ a, Below b a → r < a.ht s → a.stone s r = true → Four a true

/-- A single line with a hole proves the static target property. -/
theorem targetOfLine (cs : Fin 4 → Fin w) (off : Fin 4 → Nat) (z : Nat)
    (pat : Pattern cs off) (inside : ∀ i, z + off i < b.h)
    (stones : ∀ i, (cs i = s ∧ z + off i = r) ∨
      (z + off i < b.ht (cs i) ∧ b.stone (cs i) (z + off i) = true)) : Target b s r := by
  intro a ext ht mark
  refine ⟨cs, off, z, pat, fun i => ⟨ext.height ▸ inside i, ?_⟩⟩
  rcases stones i with ⟨same, eq⟩ | ⟨old, white⟩
  · rw [same, eq]; exact ⟨ht, mark⟩
  · exact ⟨Nat.lt_of_lt_of_le old (ext.le _), (ext.agree _ _ old).symm.trans white⟩

theorem Target.cap (target : Target b s r) (base : Below b q)
    (room : q.ht s ≤ r) (par : r % 2 ≠ q.ht s % 2)
    (bounds : ∀ c, q.ht c ≤ k c) (hit : r < k s) : Four (capped q k) true := by
  apply target _ (base.trans (below_capped bounds)) hit
  simp [capped, Nat.not_lt.mpr room, par]

def stopAt (b : Board w) (s : Fin w) (r : Nat) (i : Fin w) :=
  if i = s then r + 1 else b.h

def waiting (b : Board w) (m s : Fin w) (u : Nat) :=
  capped b (fun c => if c = m then b.h else if c = s then u else b.ht c)

def collected (b : Board w) (m s : Fin w) (u : Nat) :=
  play (waiting b m s u) s true

/-- The two phase screens are finite. In the second phase it suffices to
    check one board per possible collection row in the target file. -/
structure StackPlan (b : Board w) (m s : Fin w) (r v : Nat) : Prop where
  distinct : m ≠ s
  valid : ∀ i, b.ht i ≤ b.h
  odd : b.ht m % 2 ≠ b.h % 2
  even : ∀ i, i ≠ m → i ≠ s → b.ht i % 2 = b.h % 2
  initial : b.ht s ≤ r ∧ r < b.h ∧ Target b s r
  final : b.ht s ≤ v ∧ v < b.h ∧ Target b s v
  clear : ¬ Four b false
  before : Timing b (stopAt b s r)
  after : ∀ u, b.ht s ≤ u → u ≤ r → u < v → u % 2 = b.ht s % 2 →
    Timing (collected b m s u) (stopAt b s v)

private theorem transfer (plan : StackPlan b m s r v) (p : Phase b (stopAt b s r) q)
    (last : q.ht m + 1 = b.h) (under : q.ht s < v) :
    Phase (collected b m s (q.ht s)) (stopAt b s v) (exchange q m s) := by
  have ne := plan.distinct
  let a := play q m false
  let seed := waiting b m s (q.ht s)
  let k0 := fun c => if c = s then q.ht s else b.h
  have sm : a.ht m = b.h := by simp [a, play, last]
  have ss : a.ht s = q.ht s := by simp [a, play, Ne.symm ne]
  have eq : a.ht s = seed.ht s := by simp [ss, seed, waiting, capped, Ne.symm ne]
  have high : Below a (capped b (stopAt b s r)) :=
    p.attack (by simp [stopAt, ne]; omega)
  have weak : Below b a := p.low.trans (below_play ..)
  have le (i : Fin w) : seed.ht i ≤ a.ht i := by
    by_cases x : i = m
    · subst i; simp [seed, waiting, capped, sm]
    by_cases y : i = s
    · subst i; exact Nat.le_of_eq eq.symm
    simpa [seed, waiting, capped, x, y] using weak.le i
  have raw : Phase seed k0 a := by
    constructor
    · exact ⟨weak.height, le, fun i y h =>
        (high.agree i y (Nat.lt_of_lt_of_le h (le i))).symm⟩
    · refine ⟨weak.height.symm, fun i => ?_, fun i y h => ?_⟩
      · change a.ht i ≤ k0 i
        by_cases x : i = s
        · subst i; simp [ss, k0]
        have hi : a.ht i ≤ stopAt b s r i := high.le i
        simpa [stopAt, k0, x] using hi
      · refine (high.agree i y h).trans ?_
        by_cases old : y < seed.ht i
        · exact (ite_eq_left old).symm
        have x : i ≠ m := by
          rintro rfl
          simp [seed, waiting, capped] at old
          omega
        have d : i ≠ s := by rintro rfl; omega
        have same : seed.ht i = b.ht i := by simp [seed, waiting, capped, x, d]
        simp only [capped, same]
        rw [ite_eq_right (show ¬ y < b.ht i by omega),
          ite_eq_right (show ¬ y < b.ht i by omega)]
    · intro i
      by_cases x : i = m
      · subst i; simp [seed, waiting, capped, sm]
      by_cases y : i = s
      · subst i; rw [eq]
      simpa [a, play, seed, waiting, capped, x, y] using p.parity i
  refine (raw.sync eq true).extend ?_
  intro i
  by_cases e : i = s
  · subst i
    rw [← eq, ss]
    simp only [stopAt, ite_true]
    omega
  · simp [e, stopAt, k0]

private theorem switched (plan : StackPlan b m s r v) (par : v % 2 = b.ht s % 2)
    (p : Phase b (stopAt b s r) q) (last : q.ht m + 1 = b.h) (h : q.ht s ≤ r)
    (under : q.ht s < v) (safe : ¬ Four (play q m false) false) :
    WinFor false (exchange q m s) := by
  let a := exchange q m s
  let k := stopAt b s v
  have ne := plan.distinct
  have cap := transfer plan p last under
  have time := plan.after _ (p.low.le _) h under (p.parity s)
  have base : Below b a := (p.low.trans (below_play ..)).trans (below_play ..)
  have len : a.ht s = q.ht s + 1 := by simp [a, exchange, play, Ne.symm ne]
  have height := base.height
  have lim := plan.final.2.1
  have bounds (i : Fin w) : a.ht i ≤ k i ∧ k i ≤ a.h ∧ k i % 2 = a.ht i % 2 := by
    have le : a.ht i ≤ k i := cap.high.le i
    refine ⟨le, ?_, ?_⟩
    · simp only [k, stopAt]
      split <;> omega
    · by_cases y : i = s
      · subst i
        have := p.parity s
        simp only [k, stopAt, ite_true, len]
        omega
      by_cases x : i = m
      · subst i
        simp [k, stopAt, a, exchange, play, y, last]
      simp [k, stopAt, a, exchange, play, x, y, p.parity, plan.even i x y]
  have diff : v % 2 ≠ a.ht s % 2 := by have := p.parity s; omega
  have win := plan.final.2.2.cap (k := k) base (by omega) diff
  refine oplLT a k bounds (whiteClear safe) (time.resume cap)
    (win (fun i => (bounds i).1) (by simp [k, stopAt])) ?_
  intro i stop
  by_cases e : i = s
  · subst i
    apply plan.final.2.2.cap base (by omega) diff
    · intro c
      split
      · next eq => subst c; exact (bounds s).1
      · exact Nat.le_refl _
    · simp [k, stopAt]
  · simp [k, stopAt, e, ← height] at stop

/-- Delayed exchange for either order of consecutive targets. -/
theorem StackPlan.sound (plan : StackPlan b m s r v)
    (adj : r + 1 = v ∨ v + 1 = r) (par : r % 2 ≠ b.ht s % 2) : WinFor false b := by
  have ne := plan.distinct
  obtain ⟨low, high, target⟩ := plan.initial
  refine phaseWin b (stopAt b s r) ?_ plan.clear plan.before ?_ ?_ ?_
  · intro i
    by_cases e : i = s
    · subst i; simp [stopAt]; omega
    · simpa [stopAt, e] using plan.valid i
  · intro h
    exact (plan.odd (by simpa [stopAt, ne] using (h m).symm)).elim
  · intro c bound _
    by_cases e : c = s
    · subst c
      apply target.cap (Below.refl _) low par
      · intro i
        by_cases h : i = s
        · subst i; simp [stopAt]; omega
        · simp [h]
      · simp [stopAt]
    · simp [stopAt, e] at bound
  intro a p _ live c last safe
  have mate : c = m := by
    by_cases x : c = m
    · exact x
    have := p.parity c
    by_cases y : c = s
    · subst c
      simp [stopAt] at last
      omega
    · simp [stopAt, y] at last
      have := plan.even c x y
      omega
  subst c
  simp [stopAt, ne] at last
  have ht : a.ht s ≤ r := by
    have le : a.ht s ≤ stopAt b s r s := p.high.le s
    apply Nat.le_of_not_lt
    intro past
    apply live (target _ p.low past ?_)
    refine (p.high.agree s r past).trans ?_
    simp [capped, Nat.not_lt.mpr low, par]
  refine ⟨s, ?_, ?_⟩
  · simp only [Free, play, ite_eq_right (Ne.symm ne), ← p.low.height]
    omega
  · have := p.parity s
    by_cases eq : a.ht s = v
    · refine .terminal (plan.final.2.2 _
        ((p.low.trans (below_play ..)).trans (below_play ..)) ?_ ?_) (whiteClear safe)
      · simp [play, Ne.symm ne, eq]
      · simp [play, Ne.symm ne, eq]
    · exact switched plan (by omega) p last ht (by omega) safe

/-- The lower target has the same parity as the initial file height. -/
theorem L2A (plan : StackPlan b m s (u + 1) u) (par : u % 2 = b.ht s % 2) :
    WinFor false b :=
  plan.sound (.inr rfl) (by omega)

/-- The lower target has the opposite parity to the initial file height. -/
theorem L2B (plan : StackPlan b m s u (u + 1)) (par : u % 2 ≠ b.ht s % 2) :
    WinFor false b :=
  plan.sound (.inl rfl) par

end C4EvenTheory

/-! ## Locks -/

/-!
A passive column is answered locally until some active move changes the
plan. A certificate over a cover handles every interleaving of local pairs.
The optional roof event permits a handoff when any paired column fills.
-/

namespace C4EvenTheory

variable {w : Nat} {b q : Board w} {L M : Fin w → Bool}

def lockLimit (b : Board w) (L : Fin w → Bool) (c : Fin w) :=
  if L c then b.h else b.ht c

def LockOK (b : Board w) (L : Fin w → Bool) :=
  ∀ c, b.ht c ≤ b.h ∧ (L c = true → b.ht c % 2 = b.h % 2)

def PassiveCover (b : Board w) (L : Fin w → Bool) (q : Board w) :=
  Phase b (lockLimit b L) q

def QuietWalk (b : Board w) (L : Fin w → Bool) (q : Board w) :=
  PassiveCover b L q ∧ ∀ i, L i = true → Free q i

def CoverWin (b : Board w) (L : Fin w → Bool) :=
  ∀ q, PassiveCover b L q → WinFor false q

theorem LockOK.start (ok : LockOK b L) : PassiveCover b L b := by
  refine ⟨Below.refl _, below_capped ?_, fun _ => rfl⟩
  intro i
  unfold lockLimit
  split
  · exact (ok i).1
  · exact Nat.le_refl _

theorem CoverWin.real (win : CoverWin b L) (ok : LockOK b L) : WinFor false b :=
  win b ok.start

theorem PassiveCover.more (s : PassiveCover b L q) (ok : LockOK b M)
    (inc : ∀ c, L c = true → M c = true) : PassiveCover b M q := by
  have le (i : Fin w) : lockLimit b L i ≤ lockLimit b M i := by
    unfold lockLimit
    have := inc i
    have := (ok i).1
    split <;> split <;> first | omega | contradiction | grind
  exact ⟨s.low, s.high.trans ⟨rfl, le, fun _ _ _ => rfl⟩, s.parity⟩

theorem PassiveCover.unlocked (s : PassiveCover b L q) {i : Fin w} (e : L i = false) :
    q.ht i = b.ht i := by
  have hi : q.ht i ≤ lockLimit b L i := s.high.le i
  exact Nat.le_antisymm (by simpa [lockLimit, e] using hi) (s.low.le i)

theorem PassiveCover.legal (s : PassiveCover b L q) {i : Fin w} (e : L i = false) :
    Free q i ↔ Free b i := by
  simp only [Free, s.unlocked e, s.low.height]

/-- An active move can be replayed on every member of the cover. -/
theorem PassiveCover.active (s : PassiveCover b L q) {i : Fin w}
    (e : L i = false) (x : Bool) : PassiveCover (play b i x) L (play q i x) := by
  have ht := s.unlocked e
  constructor
  · refine ⟨s.low.height, fun j => ?_, fun j y h => ?_⟩
    · have := s.low.le j
      simp only [play]
      split <;> omega
    · by_cases eq : j = i
      · subst j
        simp only [play, ht, true_and, ite_true] at h ⊢
        split
        · rfl
        · exact s.low.agree _ _ (by omega)
      · simp [play, eq] at h ⊢
        exact s.low.agree _ _ h
  · refine ⟨s.low.height.symm, fun j => ?_, fun j y h => ?_⟩
    · by_cases eq : j = i
      · subst j
        simp [play, capped, lockLimit, e, ht]
      · simpa only [play, lockLimit, capped, ite_eq_right eq] using s.high.le j
    · by_cases eq : j = i
      · subst j
        simp only [play, ht, ite_true] at h
        simp only [play, capped, ht, true_and, ite_true, ite_eq_left h]
        split
        · rfl
        · exact (s.low.agree _ _ (by omega)).symm
      · simp only [play, eq, false_and, ite_false, capped] at h ⊢
        exact s.high.agree _ _ h
  · intro j
    by_cases eq : j = i
    · subst j
      simp only [play, ht, ite_true]
    · simpa only [play, ite_eq_right eq] using s.parity j

theorem PassiveCover.locked (s : PassiveCover b L q) (ok : LockOK b L)
    {i : Fin w} (e : L i = true) (f : Free q i) :
    Free (play q i false) i ∧ PassiveCover b L (play (play q i false) i true) := by
  have par := (s.parity i).trans ((ok i).2 e)
  have height := s.low.height
  unfold Free at f
  have lt : q.ht i + 1 < b.h := by omega
  exact ⟨by simpa only [Free, play, ite_true, ← height],
    Phase.pair s (by simpa only [lockLimit, e, ite_true])⟩

/-- Active responses are checked once on the base. The Black safety tests
    pessimistically fill the paired files. On a filled board White must win. -/
theorem passive (b : Board w) (L : Fin w → Bool) (ok : LockOK b L)
    (safe : ¬ Four (capped b (lockLimit b L)) false)
    (finish : (∀ c, L c = false → ¬ Free b c) → Four (capped b (lockLimit b L)) true)
    (active : ∀ c, L c = false → Free b c →
      ¬ Four (play (capped b (lockLimit b L)) c false) false ∧
      ∃ d, L d = false ∧ Free (play b c false) d ∧
        CoverWin (play (play b c false) d true) L) : CoverWin b L := by
  intro a cover
  refine forceWhite (PassiveCover b L) cover (fun f => safe (cover.high.four f)) ?_
  intro q s _ live
  constructor
  · apply Classical.byContradiction
    intro full
    have rev : Below (capped b (lockLimit b L)) q := by
      have eq (i : Fin w) : lockLimit b L i ≤ q.ht i := by
        have h : q.h ≤ q.ht i := Nat.le_of_not_lt fun f => full ⟨i, f⟩
        have := s.low.height
        have := (ok i).1
        unfold lockLimit
        split <;> omega
      exact ⟨s.low.height, eq, fun i y h =>
        (s.high.agree i y (Nat.lt_of_lt_of_le h (eq i))).symm⟩
    exact live (rev.four (finish fun c e f => full ⟨c, (s.legal e).mpr f⟩))
  intro c f
  cases hit : L c with
  | true =>
    obtain ⟨free, back⟩ := s.locked ok hit f
    exact ⟨fun h => safe (back.high.four ((below_play ..).four h)), c, free, .inl back⟩
  | false =>
    obtain ⟨guard, d, openD, leg, win⟩ := active c hit ((s.legal hit).mp f)
    have after := s.active hit false
    refine ⟨?_, d, (after.legal openD).mpr leg, .inr (win _ (after.active openD true))⟩
    have matchHt : (capped b (lockLimit b L)).ht c = q.ht c := by
      simp [capped, lockLimit, hit, s.unlocked hit]
    have sub : Below (play q c false) (play (capped b (lockLimit b L)) c false) := by
      refine ⟨s.high.height, fun i => ?_, fun i y h => ?_⟩
      · have := s.high.le i
        simp only [play]
        split <;> omega
      · by_cases eq : i = c
        · subst i
          simp only [play, matchHt, true_and, ite_true] at h ⊢
          split
          · rfl
          · exact s.high.agree _ _ (by omega)
        · simp only [play, eq, false_and, ite_false] at h ⊢
          exact s.high.agree _ _ h
    exact fun h => guard (sub.four h)

/-- Keep moving through a passive cover until either a locked roof is
    reached or an active attack calls a separate winning continuation. -/
theorem quietWalk (b : Board w) (L : Fin w → Bool) (ok : LockOK b L)
    (start : ∀ c, L c = true → Free b c) (safe : ¬ Four b false)
    (nonfull : ∀ q, QuietWalk b L q → ¬ Four q true → ∃ c, Free q c)
    (silent : ∀ q, QuietWalk b L q → ¬ Four q true → ∀ c, L c = true →
      ¬ Four (play q c false) false)
    (roof : ∀ q, QuietWalk b L q → ¬ Four q true → ∀ c, L c = true →
      ¬ Free (play (play q c false) c true) c → WinFor false (play (play q c false) c true))
    (watch : ∀ q, QuietWalk b L q → ¬ Four q true → ∀ c, L c = false → Free q c →
      ¬ Four (play q c false) false ∧ ∃ d, Free (play q c false) d ∧
        WinFor false (play (play q c false) d true)) : WinFor false b := by
  refine forceWhite (QuietWalk b L) ⟨ok.start, start⟩ safe ?_
  intro q walk _ live
  refine ⟨nonfull q walk live, fun c f => ?_⟩
  cases hit : L c with
  | false =>
    obtain ⟨guard, d, free, win⟩ := watch q walk live c hit f
    exact ⟨guard, d, free, .inr win⟩
  | true =>
    obtain ⟨free, back⟩ := walk.1.locked ok hit f
    refine ⟨silent q walk live c hit, c, free, ?_⟩
    by_cases more : Free (play (play q c false) c true) c
    · refine .inl ⟨back, fun i eq => ?_⟩
      by_cases same : i = c
      · exact same.symm ▸ more
      · simpa only [Free, play, ite_eq_right same] using walk.2 i eq
    · exact .inr (roof q walk live c hit more)

end C4EvenTheory

/-! ## Ceiling -/

/-!
One-sided ceilings and a finite allowance of White moves above them.
Only Black can play above the current frontier without using a credit.
Before Black has won, each file then protrudes by at most three cells.
Every credit can raise the frontier by four. No parity assumption enters
this argument, so both types of bounded strategy transport to odd boards.
-/

namespace C4EvenTheory.Ceiling

variable {w : Nat} {b : Board w} {K : Fin w → Nat} {t : Bool} {n a H M D : Nat}

def fee (K : Fin w → Nat) (b : Board w) (c : Fin w) : Nat :=
  if b.ht c < K c then 0 else 1

/-- `n` counts individual moves, `a` counts White moves landing at or above K. -/
def Spend (K : Fin w → Nat) : Nat → Nat → Bool → Board w → Prop
  | 0, _, _, b => ¬ Four b false ∧ Four b true
  | n+1, a, t, b => ¬ Four b false ∧ (Four b true ∨
    if t then ∃ c, Free b c ∧ fee K b c ≤ a ∧ Spend K n (a - fee K b c) false (play b c true)
    else (∃ c, Free b c) ∧ ∀ c, Free b c → Spend K n a true (play b c false))

abbrev Limited (K : Fin w → Nat) (n : Nat) (t : Bool) (b : Board w) :=
  Spend K n 0 t b

/-- The unrestricted game with a move bound. -/
def Within (n : Nat) (t : Bool) (b : Board w) := Limited (fun _ => b.h) n t b

theorem Spend.sound (win : Spend K n a t b) : WinFor t b := by
  induction n generalizing a t b with
  | zero => exact .terminal win.2 win.1
  | succ n ih =>
    by_cases won : Four b true
    · exact .terminal won win.1
    have go := win.2.resolve_left won
    cases t
    · exact .black ⟨win.1,won,go.1⟩ fun c free => ih (go.2 c free)
    · obtain ⟨c,free,_,next⟩ := go
      exact .white ⟨win.1,won,c,free⟩ c free (ih next)

/-- The frontier is a vertical offset D above each file's static limit. -/
private def Tail (K : Fin w → Nat) (D : Nat) (b : Board w) :=
  ∀ c y, K c + D ≤ y → y < b.ht c → b.stone c y = false

private theorem headroom (valid : ∀ c, b.ht c ≤ b.h) (r : Tail K D b)
    (safe : ¬ Four b false) (c : Fin w) : b.ht c < K c + D + 4 := by
  apply Nat.lt_of_not_le
  intro bad
  refine safe ⟨fun _ => c, fun i => i.val, K c + D, .inl ⟨fun _ => rfl,fun _ => rfl⟩, ?_⟩
  intro i
  have := valid c
  exact ⟨by dsimp; omega,by dsimp; omega,r c (K c + D + i.val) (by omega) (by omega)⟩

private theorem after (r : Tail K D b) {c : Fin w} {x : Bool} {E : Nat} (le : D ≤ E)
    (under : x = false ∨ b.ht c < K c + E) : Tail K E (play b c x) := by
  intro j y high low
  simp only [play] at low ⊢
  split
  · next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    exact under.resolve_right (by omega)
  · next ne =>
    apply r _ _ (by omega)
    split at low
    · next eq => have := mt (And.intro eq) ne; omega
    · exact low

private theorem valid_play {c : Fin w} {x : Bool}
    (v : ∀ j, b.ht j ≤ H) (l : b.ht c < H) : ∀ j, (play b c x).ht j ≤ H := by
  intro j
  simp only [play]
  split
  · next eq => subst j; exact l
  · exact v j

private theorem resize {x : Bool} (v : ∀ j, b.ht j ≤ b.h) (vh : ∀ j, b.ht j ≤ H) :
    Four b x ↔ Four (raise b H) x := by
  constructor <;> rintro ⟨cs,off,z,pat,cells⟩ <;> refine ⟨cs,off,z,pat,fun i => ?_⟩
  · exact ⟨Nat.lt_of_lt_of_le (cells i).2.1 (vh _), (cells i).2⟩
  · exact ⟨Nat.lt_of_lt_of_le (cells i).2.1 (v _), (cells i).2⟩

private theorem black_cannot_give {c : Fin w} (no : ¬ Four b true) :
    ¬ Four (play b c false) true := by
  rintro ⟨cs,off,z,pat,cells⟩
  apply no
  refine ⟨cs,off,z,pat,fun i => ?_⟩
  obtain ⟨lim,ht,mark⟩ := cells i
  refine ⟨lim, ?_⟩
  simp only [play] at ht mark
  split at mark
  · contradiction
  · next ne =>
    refine ⟨?_, mark⟩
    split at ht
    · next eq => have := mt (And.intro eq) ne; omega
    · exact ht

private theorem room {c : Fin w} (v : ∀ j, b.ht j ≤ b.h) (r : Tail K D b)
    (low : ∀ i, K i + D + 4*a ≤ H) (safe : ¬ Four b false)
    (afford : fee K b c ≤ a) : b.ht c < H := by
  have := headroom v r safe c
  have := low c
  unfold fee at afford
  split at afford <;> omega

/-- Transport preserves the time bound and the exact spending threshold.
    To rule out an earlier draw on a shorter board, consider one source
    attack. Its mandatory reply points to a still-free target file. -/
private theorem transport (v : ∀ j, b.ht j ≤ b.h) (vh : ∀ j, b.ht j ≤ H)
    (r : Tail K D b) (roof : ∀ i, K i + D + 4*a + 4 ≤ b.h)
    (low : ∀ i, K i + D + 4*a ≤ H) (win : Spend K n a t b) :
    Spend K n a t (raise b H) := by
  induction n generalizing b D a t with
  | zero =>
    exact ⟨fun h => win.1 ((resize v vh).mpr h), (resize v vh).mp win.2⟩
  | succ n ih =>
    refine ⟨fun h => win.1 ((resize v vh).mpr h), ?_⟩
    by_cases won : Four b true
    · exact .inl ((resize v vh).mp won)
    right
    have go := win.2.resolve_left won
    cases t with
    | true =>
      obtain ⟨c,free,afford,next⟩ := go
      have leg := room v r low win.1 afford
      let E := D + 4 * fee K b c
      have under : b.ht c < K c + E := by
        have := headroom v r win.1 c
        unfold E fee
        split <;> omega
      refine ⟨c,leg,afford,ih (a := a - fee K b c) (valid_play v free) (valid_play vh leg)
        (after r (by unfold E; omega) (.inr under)) ?_ ?_ next⟩
      · intro i
        have := roof i
        simp only [play,E]; omega
      · intro i
        have := low i
        unfold E; omega
    | false =>
      obtain ⟨⟨i,f⟩,all⟩ := go
      constructor
      · have e := all i f
        have clear := black_cannot_give (c := i) won
        cases n with
        | zero => exact (clear e.2).elim
        | succ n =>
          obtain ⟨c,_,afford,_⟩ := e.2.resolve_left clear
          have leg := room (valid_play v f) (after r (Nat.le_refl _) (.inl rfl)) low e.1 afford
          exact ⟨c,Nat.lt_of_le_of_lt ((below_play b i false).le c) leg⟩
      · intro c free
        have leg : Free b c := by
          have := roof c
          have := headroom v r win.1 c
          unfold Free; omega
        exact ih (valid_play v leg) (valid_play vh free) (after r (Nat.le_refl _) (.inl rfl))
          roof low (all c leg)

theorem spendCut (small : ∀ c, K c ≤ M) (init : ∀ c, b.ht c ≤ K c) :
    Spend K n a t (raise b (M + 4*a + 4)) ↔
    ∀ H, M + 4*a ≤ H → Spend K n a t (raise b H) := by
  constructor
  · intro win H le
    have ok (c) := Nat.le_trans (init c) (small c)
    exact transport (b := raise b (M + 4*a + 4)) (D := 0)
      (fun c => by simp only [raise]; have := ok c; omega)
      (fun c => by simp only [raise]; have := ok c; omega)
      (fun c _ e h => (Nat.not_lt_of_ge (Nat.le_trans (init c) e) h).elim)
      (fun c => by simp only [raise]; have := small c; omega)
      (fun c => by have := small c; omega) win
  · exact fun all => all _ (by omega)

theorem cutoff (small : ∀ c, K c ≤ M) (init : ∀ c, b.ht c ≤ K c) :
    Limited K n t (raise b (M+4)) ↔ ∀ H, M ≤ H → Limited K n t (raise b H) :=
  spendCut (a := 0) small init

theorem within_succ :
    Within (n+1) t b ↔ ¬ Four b false ∧ (Four b true ∨
    if t then ∃ c, Free b c ∧ Within n false (play b c true)
    else (∃ c, Free b c) ∧ ∀ c, Free b c → Within n true (play b c false)) := by
  cases t
  · exact Iff.rfl
  simp only [Within, Limited, Spend, ite_true]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨c,l,_,h⟩
    exact ⟨c,l,by rw [Nat.zero_sub] at h; exact h⟩
  · rintro ⟨c,l,h⟩
    have noFee : fee (fun _ => b.h) b c = 0 := ite_eq_left l
    exact ⟨c,l,by rw [noFee]; exact Nat.le_refl _,by rw [noFee]; exact h⟩

/-- Finite branching yields a common finite move bound for every win. -/
theorem win_iff : WinFor t b ↔ ∃ n, Within n t b := by
  classical
  refine ⟨fun win => ?_, fun ⟨_,h⟩ => Spend.sound h⟩
  suffices aux : ∃ L, ∀ n, L ≤ n → Within n t b by
    obtain ⟨L,h⟩ := aux
    exact ⟨L,h L (Nat.le_refl _)⟩
  induction win with
  | terminal four safe =>
    exact ⟨1,fun n hn => by
      cases n
      · omega
      · exact within_succ.mpr ⟨safe,.inl four⟩⟩
  | @black b live _ ih =>
    let f (c : Fin w) := if h : Free b c then (ih c h).choose else 0
    obtain ⟨j,_⟩ := live.2.2
    have nonempty : List.ofFn f ≠ [] := List.ne_nil_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩)
    refine ⟨(List.ofFn f).max nonempty + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    refine within_succ.mpr ⟨live.1,.inr ⟨live.2.2,fun c l => ?_⟩⟩
    have le : f c ≤ (List.ofFn f).max nonempty := List.le_max_of_mem
      (List.mem_ofFn.mpr ⟨c,rfl⟩)
    rw [show f c = (ih c l).choose from dite_eq_left l] at le
    exact (ih c l).choose_spec n (Nat.le_trans le (Nat.le_of_succ_le_succ hn))
  | white live c free _ ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨L+1, ?_⟩
    rintro (_ | n) hn
    · omega
    exact within_succ.mpr ⟨live.1,.inr ⟨c,free,h n (by omega)⟩⟩

/-- No extra four rows are needed for a time bound. At each nonterminal
    step of the induction *all* files are free on both boards. -/
theorem speedLift (v : ∀ c, b.ht c + n ≤ b.h) (vh : ∀ c, b.ht c + n ≤ H)
    (win : Within n t b) : Within n t (raise b H) := by
  induction n generalizing b t with
  | zero =>
    exact ⟨fun h => win.1 ((resize v vh).mpr h), (resize v vh).mp win.2⟩
  | succ n ih =>
    have same (x : Bool) : Four b x ↔ Four (raise b H) x :=
      resize (fun i => by have := v i; omega) (fun i => by have := vh i; omega)
    have child (i : Fin w) (x : Bool) (z : Within n (!x) (play b i x)) :
        Within n (!x) (play (raise b H) i x) := by
      refine ih (b := play b i x) ?_ ?_ z
      · intro c
        have := v c
        simp only [play]; split <;> omega
      · intro c
        have := vh c
        simp only [play]; split <;> omega
    rw [within_succ] at win ⊢
    refine ⟨fun h => win.1 ((same false).mpr h), ?_⟩
    rcases win.2 with won | go
    · exact .inl ((same true).mp won)
    right
    have free (c : Fin w) : Free (raise b H) c := by
      have := vh c
      change b.ht c < H
      omega
    cases t
    · obtain ⟨⟨j,_⟩,all⟩ := go
      exact ⟨⟨j,free j⟩,fun c _ => child c false (all c (by unfold Free; have := v c; omega))⟩
    · obtain ⟨c,_,next⟩ := go
      exact ⟨c,free c,child c true next⟩

theorem speed_iff (init : ∀ c, b.ht c ≤ M) :
    (∃ L, ∀ H, L ≤ H → H % 2 = 0 → Within n t (raise b H)) ↔
      Within n t (raise b (M + n)) := by
  constructor
  · rintro ⟨L,all⟩
    exact speedLift (b := raise b (2*(L+M+n)))
      (fun c => by simp only [raise]; have := init c; omega)
      (fun c => Nat.add_le_add_right (init c) _) (all _ (by omega) (by omega))
  · intro win
    exact ⟨M+n,fun H le _ => speedLift (b := raise b (M+n))
      (fun c => Nat.add_le_add_right (init c) n)
      (fun c => Nat.le_trans (Nat.add_le_add_right (init c) n) le) win⟩

/-- Even a single sufficiently tall counterexample rules out this time
    bound on every sufficiently tall board, with no parity restriction. -/
theorem noFast (init : ∀ c, b.ht c ≤ M) {J : Nat}
    (tall : M+n ≤ J) (no : ¬ WinFor t (raise b J))
    (le : M+n ≤ H) : ¬ Within n t (raise b H) :=
  fun h => no (Spend.sound (speedLift (b := raise b H)
    (fun c => Nat.le_trans (Nat.add_le_add_right (init c) n) le)
    (fun c => Nat.le_trans (Nat.add_le_add_right (init c) n) tall) h))

theorem noSpend (small : ∀ c, K c ≤ M) (init : ∀ c, b.ht c ≤ K c) {J : Nat}
    (tall : M + 4*a ≤ J) (no : ¬ WinFor t (raise b J))
    (le : M + 4*a + 4 ≤ H) : ¬ Spend K n a t (raise b H) := by
  intro win
  have lo (c) := Nat.le_trans (init c) (small c)
  exact no (Spend.sound (transport (b := raise b H) (D := 0)
    (fun c => by simp only [raise]; have := lo c; omega)
    (fun c => by simp only [raise]; have := lo c; omega)
    (fun c _ e h => (Nat.not_lt_of_ge (Nat.le_trans (init c) e) h).elim)
    (fun c => by simp only [raise]; have := small c; omega)
    (fun c => by have := small c; omega) win))

/-- Consequence of an odd-height obstruction. This module does not assume or
    import an outcome proof for odd heights. For each proposed time or cost
    bound the conclusion excludes it on *every* sufficiently tall board. -/
theorem even_lower_bounds
    (odd : ∀ j, 3 ≤ j → ¬ PairLeaf180.SW.WWin false
      (PairLeaf180.AllEven.emptyPos (2*j+1))) (H : Nat) :
    (∀ n, n ≤ H → ¬ Within n false (empty 6 H)) ∧
    (∀ M a, M + 4*a + 4 ≤ H → ∀ n,
      ¬ Spend (fun _ => M) n a false (empty 6 H)) := by
  have no : ¬ WinFor false (raise (empty 6 H) (2*(H+3)+1)) :=
    fun h => odd (H+3) (by omega) ((empty_iff _).mp h)
  constructor
  · intro n le
    exact noFast (M := 0) (b := empty 6 H) (H := H) (n := n)
      (fun _ => Nat.zero_le _) (by omega) no (by omega)
  · intro M a le n
    exact noSpend (b := empty 6 H) (K := fun _ => M)
      (fun _ => Nat.le_refl M) (fun _ => Nat.zero_le M) (by omega) no le

end C4EvenTheory.Ceiling

/-! ## StackWin -/

/-!
Two consecutive winning squares in a file give a speed bound. With g
unfilled squares below them, any reply in the file advances at least one
row. A Black move into the lower threat merely opens the upper one.
-/

namespace C4EvenTheory.StackWin
open Ceiling

variable {w : Nat} {b q : Board w} {f : Fin w} {g : Nat}

/-- Give Black the next `n` cells of *every* file for the safety test. -/
def dark (b : Board w) (n : Nat) : Board w :=
  ⟨b.h, fun c => b.ht c + n, fun c y => if y < b.ht c then b.stone c y else false⟩

/-- A winning square uses only the specified new cell and old White stones. -/
def Threat (b : Board w) (f : Fin w) (r : Nat) : Prop :=
  ∃ (cs : Fin 4 → Fin w) (off : Fin 4 → Nat) (z : Nat),
    Pattern cs off ∧ ∀ i, z + off i < b.h ∧
    ((cs i = f ∧ z + off i = r) ∨
      (z + off i < b.ht (cs i) ∧ b.stone (cs i) (z + off i) = true))

private theorem strike (low : Below b q) (shot : Threat b f (q.ht f)) :
    Four (play q f true) true := by
  obtain ⟨cs,off,z,pat,cells⟩ := shot
  refine ⟨cs,off,z,pat,fun i => ?_⟩
  obtain ⟨lim,hit⟩ := cells i
  have link := low.trans (below_play q f true)
  refine ⟨link.height ▸ lim, ?_⟩
  rcases hit with ⟨ef,er⟩ | ⟨old,mark⟩
  · simp [play,ef,er]
  · exact ⟨Nat.lt_of_lt_of_le old (link.le _), (link.agree _ _ old).symm.trans mark⟩

private theorem clear (safe : ¬ Four (dark b (g+1)) false)
    (low : Below b q) (high : ∀ c, q.ht c ≤ b.ht c + g + 1) : ¬ Four q false := by
  rintro ⟨cs,off,z,pat,cells⟩
  apply safe
  refine ⟨cs,off,z,pat,fun i => ?_⟩
  obtain ⟨lim,ht,mark⟩ := cells i
  refine ⟨low.height.symm ▸ lim, Nat.lt_of_lt_of_le ht (high _), ?_⟩
  simp only [dark]
  split
  · next old => exact (low.agree _ _ old).trans mark
  · rfl

theorem force (room : b.ht f + g + 1 < b.h)
    (safe : ¬ Four (dark b (g+1)) false)
    (lower : Threat b f (b.ht f + g)) (upper : Threat b f (b.ht f + g + 1)) :
    Within (2*g+2) false b := by
  let goal := b.ht f + g
  suffices go : ∀ n (a : Board w), Below b a → a.ht f ≤ goal → goal ≤ a.ht f + n →
      (∀ c, c ≠ f → a.ht c + n ≤ b.ht c + g) → Within (2*n+2) false a from
    go g b (Below.refl _) (Nat.le_add_right ..) (Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a low before reach files
    have ht (c) : a.ht c ≤ b.ht c + g := by
      by_cases e : c = f
      · subst c; exact before
      · have := files c e; omega
    have h := low.height
    have openF : Free a f := by unfold Free; unfold goal at before; omega
    refine within_succ.mpr ⟨clear safe low (fun c => by have := ht c; omega),
      .inr ⟨⟨f,openF⟩,fun c _ => ?_⟩⟩
    let q := play a c false
    have lq : Below b q := low.trans (below_play ..)
    have sq : ¬ Four q false := by
      refine clear safe lq fun i => ?_
      have := ht i
      simp only [q,play]
      split <;> omega
    have progress : a.ht f ≤ q.ht f ∧ q.ht f ≤ goal + 1 := by
      simp only [q,play]
      split <;> omega
    have free : Free q f := by
      change q.ht f < a.h
      unfold goal at progress
      omega
    refine within_succ.mpr ⟨sq,.inr ⟨f,free,?_⟩⟩
    by_cases hit : goal ≤ q.ht f
    · have shot : Threat b f (q.ht f) := by
        rcases (show q.ht f = goal ∨ q.ht f = goal+1 by omega) with e|e
        · rw [e]; exact lower
        · rw [e]; exact upper
      have endW := strike lq shot
      have endB := whiteClear (c := f) sq
      cases e : 2*n with
      | zero => exact ⟨endB,endW⟩
      | succ m => exact within_succ.mpr ⟨endB,.inl endW⟩
    · have pos : 0 < n := by omega
      rw [show 2*n = 2*(n-1)+2 by omega]
      have hq : (play q f true).ht f = q.ht f + 1 := ite_eq_left rfl
      refine ih (n-1) (by omega) _ (lq.trans (below_play ..)) ?_ ?_ ?_
      · rw [hq]; omega
      · rw [hq]; omega
      · intro i ne
        have := files i ne
        simp only [play,ite_eq_right ne]
        split <;> omega

/-! A nonempty-file instance from the 6×6 search. All cells used by
    the history and both goals are in the bottom four rows. -/

inductive Reached : Bool → Board w → Prop where
  | start (h : Nat) : Reached false (empty w h)
  | step {a : Board w} {x : Bool} (c : Fin w) (prev : Reached x a)
      (live : Live a) (free : Free a c) : Reached (!x) (play a c x)

private theorem extend {a : Board w} {x : Bool} (valid : ∀ i, b.ht i ≤ b.h)
    (none : ∀ v, ¬ Four b v) (c : Fin w) (prev : Below a b → Reached x a)
    (bound : Below (play a c x) b) : Reached (!x) (play a c x) := by
  have sub := (below_play ..).trans bound
  have leg : Free a c := by
    have := Nat.le_trans (bound.le c) (valid c)
    simp only [play,ite_true,← sub.height] at this; exact this
  exact .step c (prev sub)
    ⟨fun h => none _ (sub.four h),fun h => none _ (sub.four h),c,leg⟩ leg

private def turn (a : Board 6) (i j : Fin 6) := play (play a i false) j true

private theorem extendPair {b a : Board 6} (valid : ∀ i, b.ht i ≤ b.h)
    (none : ∀ v, ¬ Four b v) (i j : Fin 6) (prev : Below a b → Reached false a) :
    Below (turn a i j) b → Reached false (turn a i j) :=
  extend (x := true) valid none j (extend (x := false) valid none i prev)

/-- Zero-based history 03002222334013. The columns read BBWW, B, BWBW,
    WBWW, B, and empty, in bottom-to-top order. -/
def sample (H : Nat) : Board 6 :=
  turn (turn (turn (turn (turn (turn (turn (empty 6 H) 0 3) 0 0) 2 2) 2 2) 3 3) 4 0) 1 3

private def present (x : Bool) (c : Fin 6) (y : Nat) : Bool :=
  let d := dark (sample 4) 2
  decide (y < d.ht c) && (d.stone c y == x)

private def lineCol (j : Fin 3) (i : Fin 4) : Fin 6 := ⟨j.val+i.val, by omega⟩

/-- The overestimate has at most six occupied rows, for all actual heights.
    This bounded check discards all cells above the overestimate. -/
private theorem sample_safe (H : Nat) (x : Bool) : ¬ Four (dark (sample H) 2) x := by
  have bound : ∀ c : Fin 6, (dark (sample 4) 2).ht c ≤ 6 := by decide +kernel
  have noV : ∀ v : Bool, ∀ c : Fin 6, ∀ z : Fin 6,
      ¬ ∀ i : Fin 4, present v c (z.val+i.val) = true := by decide +kernel
  have noS : ∀ v : Bool, ∀ c : Fin 3, ∀ z : Fin 6,
      (¬ ∀ i, present v (lineCol c i) z.val = true) ∧
      (¬ ∀ i, present v (lineCol c i) (z.val+i.val) = true) ∧
      (¬ ∀ i, present v (lineCol c i) (z.val+(3-i.val)) = true) := by decide +kernel
  rintro ⟨cs,off,z,pat,cells⟩
  have small : z < 6 := Nat.lt_of_le_of_lt (Nat.le_add_right z (off 0))
    (Nat.lt_of_lt_of_le (cells 0).2.1 (bound (cs 0)))
  have ink (i) : present x (cs i) (z+off i) = true :=
    (Bool.and_eq_true ..).mpr ⟨decide_eq_true (cells i).2.1, beq_iff_eq.mpr (cells i).2.2⟩
  rcases pat with ⟨cols,dy⟩ | ⟨cols,dy⟩
  · exact noV x (cs 0) ⟨z,small⟩ fun i => by simpa only [cols i,dy i] using ink i
  · have top := cols 3
    change (cs 3).val = (cs 0).val + 3 at top
    let j : Fin 3 := ⟨(cs 0).val,by omega⟩
    have ce (i) : cs i = lineCol j i := Fin.ext (cols i)
    obtain ⟨flat,up,dn⟩ := noS x j ⟨z,small⟩
    rcases dy with d|d|d
    · exact flat fun i => by simpa only [ce i,d i,Nat.add_zero] using ink i
    · exact up fun i => by simpa only [ce i,d i] using ink i
    · exact dn fun i => by simpa only [ce i,d i] using ink i

theorem sample_result (H : Nat) (h : 4 ≤ H) :
    Reached false (sample H) ∧ Live (sample H) ∧ Within 4 false (sample H) ∧
      PairLeaf180.SW.WWin false (toSW (sample H)) := by
  have small : ∀ i : Fin 6, (sample 4).ht i ≤ 4 := by decide +kernel
  have valid : ∀ i, (sample H).ht i ≤ (sample H).h := fun i => Nat.le_trans (small i) h
  have sub : Below (sample H) (dark (sample H) 2) :=
    ⟨rfl, fun _ => Nat.le_add_right .., fun _ _ inRow => (ite_eq_left inRow).symm⟩
  have clean (x : Bool) : ¬ Four (sample H) x := fun e => sample_safe H x (sub.four e)
  have eh : (sample H).ht = (sample 4).ht := rfl
  have es : (sample H).stone = (sample 4).stone := rfl
  have fast : Within 4 false (sample H) := by
    refine force (b := sample H) (f := 1) (g := 1) (show 3 < H from h) (sample_safe H false) ?_ ?_
    · refine ⟨lineCol 0,fun i => 3-i.val,0,
        .inr ⟨fun _ => rfl,.inr (.inr fun _ => rfl)⟩, fun i => ⟨?_,?_⟩⟩
      · change 0+(3-i.val) < H; omega
      · have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
        rw [eh,es]; rcases cases4 i with rfl|rfl|rfl|rfl <;> decide +kernel
    · refine ⟨lineCol 0,fun _ => 0,3,
        .inr ⟨fun _ => rfl,.inl fun _ => rfl⟩, fun i => ⟨h,?_⟩⟩
      have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
      rw [eh,es]; rcases cases4 i with rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨?_,⟨clean _,clean _,1,show 1 < H by omega⟩,fast,
    (C4EvenTheory.win_iff _ _).mp (Spend.sound fast)⟩
  suffices hist : Below (sample H) (sample H) → Reached false (sample H) from hist (Below.refl _)
  unfold sample
  iterate 7 refine extendPair valid clean _ _ ?_
  exact fun _ => .start _

end C4EvenTheory.StackWin

/-! ## TimingLift -/

/-!
A four reaching the new part of the board lies wholly above the initial
stacks once the old height exceeds all initial lengths by four. Each new
Black stone there has White directly below, including across a payment
in the collecting file. Gravity makes that lower four strictly earlier.
This is the vertical translation argument of the odd-height development,
applied to both timing tests for a delayed White exchange.
-/

namespace C4EvenTheory
variable {w H : Nat} {b q : Board w} {m s : Fin w} {r v u : Nat}

/-- A timing test may change its seed when the board grows. The old and
    new seeds have the same occupied part below the old ceiling, and the
    same alternating completion there. Above that, only a local condition
    on adjacent colours is needed. -/
structure AirExtension (b q : Board w) : Prop where
  tall : b.h ≤ q.h
  base : 4 ≤ b.h
  grows : ∀ c, b.ht c ≤ q.ht c
  baseCells : ∀ c y, y < b.h → y < q.ht c → y < b.ht c
  ink : ∀ c y, y < b.h → (filled q).stone c y = (filled b).stone c y
  prior : ∀ c y, y < q.h → b.h ≤ y + 3 → (filled q).stone c y = false →
    (filled q).stone c (y-1) = true

/-- Extend a timing proof if the new caps introduce no cells inside the
    old board. The last attack can be in any of the four columns. -/
theorem Timing.air {k K : Fin w → Nat} (time : Timing b k)
    (a : AirExtension b q)
    (cap : ∀ c y, y < b.h → y < K c → y < k c) :
    Timing q K := by
  intro cs off z pat cells last fresh t low need
  by_cases short : ∀ i, z + off i < b.h
  · have old (i : Fin 4) : z + off i < b.h ∧ z + off i < k (cs i) ∧
        (capped b k).stone (cs i) (z + off i) = false :=
      ⟨short i, cap _ _ (short i) (cells i).2.1,
        (a.ink _ _ (short i)).symm.trans (cells i).2.2⟩
    have done := time cs off z pat old last (Nat.le_trans (a.grows _) fresh) t
      (fun c => Nat.le_trans (a.grows c) (low c))
      (fun i => (need i).imp_left (a.baseCells _ _ (short i)))
    obtain ⟨cols, dy, row, shape, marks⟩ := done
    exact ⟨cols, dy, row, shape, fun i =>
      ⟨Nat.lt_of_lt_of_le (marks i).1 a.tall, (marks i).2.1,
        (a.ink _ _ (marks i).1).trans (marks i).2.2⟩⟩
  have maxOff (i : Fin 4) : off i ≤ 3 := by
    rcases pat with ⟨_, up⟩ | ⟨_, flat | up | dn⟩
    · rw [up]; omega
    · rw [flat]; omega
    · rw [up]; omega
    · rw [dn]; omega
  have high : b.h ≤ z + 3 := Nat.le_of_not_lt fun h =>
    short fun i => Nat.lt_of_le_of_lt (Nat.add_le_add_left (maxOff i) z) h
  have pos := a.base
  refine ⟨cs, off, z-1, pat, fun i => ?_⟩
  have lim := (cells i).1
  have prior := a.prior _ _ lim (by omega) (cells i).2.2
  rw [show z-1 + off i = z + off i - 1 by omega]
  simp only [capped]
  refine ⟨by omega, ?_, prior⟩
  have h := low (cs i)
  rcases need i with old | ht
  · omega
  · split at ht <;> omega

private theorem initialPrior {L : Nat} (room : ∀ c, b.ht c + 4 ≤ L)
    (c : Fin w) (y : Nat) (high : L ≤ y + 3)
    (black : (filled b).stone c y = false) : (filled b).stone c (y-1) = true := by
  have := room c
  simp [filled, capped, show ¬ y < b.ht c by omega] at black
  simp [filled, capped, show ¬ y-1 < b.ht c by omega]
  omega

theorem airRaise (room : ∀ c, b.ht c + 4 ≤ b.h) (le : b.h ≤ H) (c : Fin w) :
    AirExtension b (raise b H) :=
  ⟨le, by have := room c; omega, fun _ => Nat.le_refl _, fun _ _ _ h => h,
    fun _ _ _ => rfl, fun i y _ => initialPrior room i y⟩

private theorem switchPrior {L : Nat} (room : ∀ c, b.ht c + 4 ≤ L) (ne : m ≠ s)
    (i : Fin w) (y : Nat) (inside : y < b.h) (high : L ≤ y + 3)
    (black : (filled (collected b m s u)).stone i y = false) :
    (filled (collected b m s u)).stone i (y-1) = true := by
  have := room i
  by_cases em : i = m
  · subst i
    have ink (j : Nat) (l : j < b.h) :
        (filled (collected b m s u)).stone m j = (filled b).stone m j := by
      simp [filled, collected, play, waiting, capped, ne, l]
    rw [ink _ inside] at black
    rw [ink _ (by omega)]
    exact initialPrior room m y high black
  by_cases es : i = s
  · subst i
    have h : ¬ y < b.ht s := by omega
    have p : ¬ y-1 < b.ht s := by omega
    simp [filled, collected, play, waiting, capped, em, h, p] at black ⊢
    split at black <;> split <;> omega
  · simp [filled, collected, play, waiting, capped, em, es,
      show ¬ y < b.ht i by omega, show ¬ y-1 < b.ht i by omega] at black ⊢
    omega

theorem airCollected (room : ∀ c, b.ht c + 4 ≤ b.h) (le : b.h ≤ H) (ne : m ≠ s) (u : Nat) :
    AirExtension (collected b m s u) (collected (raise b H) m s u) := by
  have high : ∀ c, (raise b H).ht c + 4 ≤ b.h := room
  refine ⟨le, by change 4 ≤ b.h; have := room m; omega, ?_, ?_, ?_,
    fun c y inside h => switchPrior (b := raise b H) high ne c y inside h⟩
  · intro c
    simp only [collected, play, waiting, capped, raise]
    split <;> split <;> omega
  · intro c y h i
    simp only [collected, play, waiting, capped, raise] at h i ⊢
    by_cases e : c = m
    · subst c; simpa only [ite_eq_right ne, ite_true]
    · simpa only [ite_eq_right e] using i
  · intro c y h
    change y < b.h at h
    by_cases e : c = m
    · subst c
      simp only [filled, collected, play, waiting, capped, raise, ite_true,
        ite_eq_left h, ite_eq_left (Nat.lt_of_lt_of_le h le), ne, false_and, ite_false]
      rfl
    · simp only [filled, collected, play, waiting, capped, raise, ite_eq_right e]
      rfl

theorem Target.lift (target : Target b s r) (le : b.h ≤ H) : Target (raise b H) s r := by
  intro a inc ht color
  have cut : Below b (raise a b.h) := ⟨rfl, inc.le, inc.agree⟩
  obtain ⟨cs, off, z, pat, cells⟩ := target _ cut ht color
  have amax : b.h ≤ a.h := Nat.le_trans le (Nat.le_of_eq inc.height)
  exact ⟨cs, off, z, pat, fun i => ⟨Nat.lt_of_lt_of_le (cells i).1 amax, (cells i).2⟩⟩

private theorem stopInside (b : Board w) (s : Fin w) (r : Nat) (H : Nat)
    (c : Fin w) (y : Nat) (inboard : y < b.h) (bound : y < stopAt (raise b H) s r c) :
    y < stopAt b s r c := by
  unfold stopAt at *
  split <;> simp_all

/-- Finite delayed exchanges transport through arbitrarily many even
    extensions. No new second-phase test is needed since the payment row
    never exceeds the fixed first target. -/
theorem StackPlan.lift (plan : StackPlan b m s r v)
    (room : ∀ c, b.ht c + 4 ≤ b.h) (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    StackPlan (raise b H) m s r v := by
  refine ⟨plan.distinct, fun i => Nat.le_trans (plan.valid i) le,
    fun e => plan.odd (e.trans par), fun i x y => (plan.even i x y).trans par.symm,
    ⟨plan.initial.1, Nat.lt_of_lt_of_le plan.initial.2.1 le, plan.initial.2.2.lift le⟩,
    ⟨plan.final.1, Nat.lt_of_lt_of_le plan.final.2.1 le, plan.final.2.2.lift le⟩,
    ?_, plan.before.air (airRaise room le m) (stopInside b s r H), ?_⟩
  · rintro ⟨cs, off, z, pat, cells⟩
    exact plan.clear ⟨cs, off, z, pat, fun i =>
      ⟨Nat.lt_of_lt_of_le (cells i).2.1 (plan.valid _), (cells i).2⟩⟩
  · intro u lo hi stop parity
    exact (plan.after u lo hi stop parity).air (airCollected room le plan.distinct u)
      (stopInside b s v H)

/-- Both L2A and L2B with a common M+4 cutoff. -/
theorem StackPlan.fixedHeight {M : Nat} (plan : StackPlan b m s r v)
    (adj : r + 1 = v ∨ v + 1 = r) (phase : r % 2 ≠ b.ht s % 2)
    (base : ∀ c, b.ht c ≤ M) (band : M + 4 ≤ b.h)
    (le : b.h ≤ H) (par : H % 2 = b.h % 2) :
    WinFor false (raise b H) :=
  (plan.lift (fun c => by have := base c; omega) le par).sound adj phase

end C4EvenTheory

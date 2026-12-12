/-
  OddOpeningGlue.lean
  Top-level opening glue and small-height refutations for All-Odd-Heights 6-Column Connect Four:

  1. Pure-air cone membership:
     - `airExtendPos_in_gCone`: for any `p : OddRep` with `∀ c, (p.cols c).len + 6 ≤ p.h`,
       every `airExtendPos p.pos n` lies in `GCone (p.gBoard fit)`.
     - `airExtendPos_in_cone_rep`: for any `p : OddRep` with `∀ c, (p.cols c).len + 5 ≤ p.h`,
       every `airExtendPos p.pos n` lies in `Cone p.pos`.
  2. Move-sequence opening positions (`seqPos`, `seqOddRep`, `root212`, `root222`, `root233`,
     `root244`, `root252`, `root263`) and parametric All-Odd `H ≥ 7` opening assembly theorems:
     - `bwin_empty_of_move3_roots`: single odd height `h ≥ 3` from the 6 Move-3 roots
     - `bwin_empty_all_odd_ge7`: all odd heights `2*m + 1` (`m ≥ 3`) from `airExtendPos` witnesses
     - `bwin_empty_all_odd_ge7_hybrid`: direct `OddHybridCone` assembly (C-cone `@7` for `212/233/244/252`,
       G or C `@7` for `263`, G or C `@11` for `222` + finite `222@7, 222@9`)
     - `bwin_empty_all_odd_ge7_hybrid9`: direct `OddHybridCone` assembly for pure-G or hybrid `@9`
       cones on `212/233/244/252` (+ finite `@7`), G or C `@7` on `263`, G or C `@11` on `222`
       (+ finite `222@7, 222@9`)
  3. Exact non-win base cases:
     - `not_bwin_empty_of_h_le_3` (pairing defense `(0,1), (2,3), (4,5)` — pure constructive proof!)
     - `not_bwin_empty_1 : ¬ BWin false (emptyPos 1)`
     - `not_bwin_empty_3 : ¬ BWin false (emptyPos 3)`
     - General `FiniteDefenseFile` (`RowTree` + `checkBlock` / `checkOfBlocks` + `FiniteDefenseFile.sound`)
       ready for finite non-win refutations such as `H = 5`, with a `decide +kernel` pilot.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddHybridSoundness

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

/-- Empty column axis (`top = 1`, floor at 0, air at all `r ≥ 1`). -/
def emptyAxis : Axis :=
  ⟨1, fun r => if r = 0 then .floor else .air⟩

/-- Empty 6-column board of height `h`. -/
def emptyPos (h : Nat) : Pos :=
  ⟨h, fun _ => emptyAxis⟩

private theorem emptyPos_stacks (h : Nat) : ∀ c, Stack ((emptyPos h).col c) := by
  intro c
  refine ⟨Nat.zero_lt_one, rfl, fun r h1 h2 => ?_, fun r h1 => ?_⟩
  · change r < 1 at h2; omega
  · change 1 ≤ r at h1
    cases r with
    | zero => omega
    | succ y => rfl

private theorem putAxis_stack {s : Axis} (hs : Stack s) (x : Bool) : Stack (putAxis s x) := by
  have hpos := hs.positive
  refine ⟨by change 0 < s.top + 1; omega, ?_, ?_, ?_⟩
  · change (if 0 = s.top then Cell.stone x else s.read 0) = .floor
    rw [ite_eq_right (by omega)]; exact hs.floor
  · intro r hr1 hr2
    change r < s.top + 1 at hr2
    change ∃ y, (if r = s.top then Cell.stone x else s.read r) = .stone y
    by_cases heq : r = s.top
    · rw [ite_eq_left heq]; exact ⟨x, rfl⟩
    · rw [ite_eq_right heq]; exact hs.material r hr1 (by omega)
  · intro r hr
    change s.top + 1 ≤ r at hr
    change (if r = s.top then Cell.stone x else s.read r) = .air
    rw [ite_eq_right (by omega)]
    exact hs.air r (by omega)

private theorem play_stacks {p : Pos} (hs : ∀ c, Stack (p.col c)) (c : Col) (x : Bool) :
    ∀ j, Stack ((play p c x).col j) := by
  intro j
  by_cases hj : j = c
  · subst hj; simpa only [play, ↓reduceIte] using putAxis_stack (hs j) x
  · simpa only [play, hj, ↓reduceIte] using hs j

-- ============================================================================
-- 1. Pure-Air Extension Inside `GCone` and `SW.Cone`
-- ============================================================================

/-- Pure-air extension inside `GCone`: if every column has at least 6 rows of headroom
    (`len c + 6 ≤ p.h`), then `r = p.h - 3` is a pure-air clear G-cut, so every
    `airExtendPos p.pos n` lies in `GCone (p.gBoard fit)`. -/
theorem airExtendPos_in_gCone (p : OddRep) (fit : p.GFits)
    (hRoom : ∀ c, (p.cols c).len + 6 ≤ p.h) (n : Nat) :
    ∃ d, GCone (p.gBoard fit) d ∧ gBoardToPos d = airExtendPos p.pos n := by
  let b := p.gBoard fit
  have hbLen (c : Col) : (b.cols c).length = (p.cols c).len := by
    simp [b, OddRep.gBoard, OddRep.colsList]
  have h6 : 6 ≤ p.h := by have := hRoom 0; omega
  have hClear : IsClearG b (p.h - 3) := by
    refine ⟨by change p.h - 3 ≤ p.h; omega, fun ℓ hℓ => ?_⟩
    rcases hℓ with rfl | rfl | ⟨c, rfl⟩ | ⟨c, hdef⟩
    · right; omega
    · left; change p.h - 3 + 2 < p.h; omega
    · right; have := hRoom c; rw [hbLen c]; omega
    · right; have := hRoom c; have := hdef.2.1; rw [hbLen c] at this; omega
  have hAbove : ∀ c, (b.cols c).length ≤ p.h - 3 := fun c => by
    rw [hbLen c]; have := hRoom c; omega
  obtain ⟨d, gPath, hEq⟩ := gCone_pure_air hClear hAbove n
  dsimp only [b] at hEq
  exact ⟨d, gPath, by simpa only [p.gBoard_pos fit] using hEq⟩

/-- Pure-air extension inside `OddHybridCone false` (`GCone`) under 6 rows of headroom. -/
theorem airExtendPos_in_hybridCone_G (p : OddRep) (fit : p.GFits)
    (hRoom : ∀ c, (p.cols c).len + 6 ≤ p.h) (n : Nat) :
    OddHybridCone false p.pos (airExtendPos p.pos n) := by
  obtain ⟨d, gPath, hEq⟩ := airExtendPos_in_gCone p fit hRoom n
  rw [p.gBoard_eq_posToGBoard fit] at gPath
  exact hEq ▸ OddHybridCone.global (p.gCap fit) gPath

/-- Pure-air extension inside `SW.Cone` under 5 rows of headroom (`len c + 5 ≤ p.h`). -/
theorem airExtendPos_in_cone_rep (p : OddRep)
    (hRoom : ∀ c, (p.cols c).len + 5 ≤ p.h) (n : Nat) :
    Cone p.pos (airExtendPos p.pos n) :=
  airExtendPos_in_cone p.pos p.pos_stacks
    (fun c => by change (p.cols c).len + 1 + 4 ≤ p.h; exact hRoom c) n

/-- Pure-air extension inside `OddHybridCone isC` (uniform for C-mode and G-mode when `len c + 6 ≤ p.h`). -/
theorem airExtendPos_in_hybridCone (isC : Bool) (p : OddRep)
    (hRoom : ∀ c, (p.cols c).len + 6 ≤ p.h) (n : Nat) :
    OddHybridCone isC p.pos (airExtendPos p.pos n) := by
  cases isC with
  | true =>
    exact .col (airExtendPos_in_cone_rep p (fun c => by have := hRoom c; omega) n)
  | false =>
    exact airExtendPos_in_hybridCone_G p (fun c => by have := hRoom c; omega) hRoom n

-- ============================================================================
-- 2. Move-Sequence Positions & Parametric Opening Assembly (`H ≥ 7` Odd)
-- ============================================================================

def playSeqAux (p : Pos) : Bool → List Col → Pos
  | _, [] => p
  | t, c :: cs => playSeqAux (play p c t) (!t) cs

/-- Position reached from `emptyPos h` by playing alternating moves `ms` (starting with Black). -/
def seqPos (h : Nat) (ms : List Col) : Pos :=
  playSeqAux (emptyPos h) false ms

def emptyOddRep (h : Nat) : OddRep := ⟨h, fun _ => ⟨0, 0⟩⟩

def playSeqOddRepAux (p : OddRep) : Bool → List Col → OddRep
  | _, [] => p
  | t, c :: cs => playSeqOddRepAux (playOddRep p c t) (!t) cs

/-- Packed `OddRep` reached from `emptyOddRep h` by playing alternating moves `ms` (starting with Black). -/
def seqOddRep (h : Nat) (ms : List Col) : OddRep :=
  playSeqOddRepAux (emptyOddRep h) false ms

theorem emptyOddRep_pos (h : Nat) : (emptyOddRep h).pos = emptyPos h := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y => simp [emptyOddRep, OddRep.pos, packedAxis, emptyPos, emptyAxis]

private theorem playSeqOddRepAux_pos (p : OddRep) (t : Bool) (ms : List Col) :
    (playSeqOddRepAux p t ms).pos = playSeqAux p.pos t ms := by
  induction ms generalizing p t with
  | nil => rfl
  | cons c cs ih =>
    simp only [playSeqOddRepAux, playSeqAux, ih, playOddRep_pos]

theorem seqOddRep_pos (h : Nat) (ms : List Col) : (seqOddRep h ms).pos = seqPos h ms := by
  unfold seqOddRep seqPos
  rw [playSeqOddRepAux_pos, emptyOddRep_pos]

private theorem play_airExtendPos (p : Pos) (n : Nat) (c : Col) (t : Bool) :
    play (airExtendPos p n) c t = airExtendPos (play p c t) n := rfl

private theorem playSeqAux_airExtendPos (p : Pos) (n : Nat) (t : Bool) (ms : List Col) :
    playSeqAux (airExtendPos p n) t ms = airExtendPos (playSeqAux p t ms) n := by
  induction ms generalizing p t with
  | nil => rfl
  | cons c cs ih =>
    simp only [playSeqAux, play_airExtendPos, ih]

theorem seqPos_airExtend (h n : Nat) (ms : List Col) :
    airExtendPos (seqPos h ms) n = seqPos (h + 2 * n) ms := by
  unfold seqPos
  rw [← playSeqAux_airExtendPos]
  rfl

-- The 6 canonical Move-3 roots (1-based `212`, `222`, `233`, `244`, `252`, `263`):
def root212 (h : Nat) : OddRep := seqOddRep h [1, 0, 1]
def root222 (h : Nat) : OddRep := seqOddRep h [1, 1, 1]
def root233 (h : Nat) : OddRep := seqOddRep h [1, 2, 2]
def root244 (h : Nat) : OddRep := seqOddRep h [1, 3, 3]
def root252 (h : Nat) : OddRep := seqOddRep h [1, 4, 1]
def root263 (h : Nat) : OddRep := seqOddRep h [1, 5, 2]

/-- Total number of stones on a physical position `p`. -/
private def stoneCount (p : Pos) : Nat :=
  ((p.col 0).top - 1) + ((p.col 1).top - 1) + ((p.col 2).top - 1) +
  ((p.col 3).top - 1) + ((p.col 4).top - 1) + ((p.col 5).top - 1)

private theorem stoneCount_empty (h : Nat) : stoneCount (emptyPos h) = 0 := rfl

private theorem stoneCount_play (p : Pos) (hs : ∀ c, Stack (p.col c)) (c : Col) (x : Bool) :
    stoneCount (play p c x) = stoneCount p + 1 := by
  have hpos (j : Col) : 1 ≤ (p.col j).top := (hs j).positive
  have hTop (j : Col) : ((play p c x).col j).top - 1 =
      if j = c then ((p.col j).top - 1) + 1 else (p.col j).top - 1 := by
    by_cases h : j = c
    · subst h; simp only [play, putAxis, ↓reduceIte]; have := hpos j; omega
    · simp only [play, h, ↓reduceIte]
  unfold stoneCount
  rw [hTop 0, hTop 1, hTop 2, hTop 3, hTop 4, hTop 5]
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp; omega

private theorem no_four_of_stoneCount_lt_4 {p : Pos} (hs : ∀ c, Stack (p.col c))
    (hLt : stoneCount p < 4) (x : Bool) : ¬ Four p x := by
  intro h4
  obtain ⟨w, hw⟩ := (four_window p x).mp h4
  have hIn (i : Fin 4) : w.row i + 1 < (p.col (w.col i)).top := by
    apply Nat.lt_of_not_ge
    intro hGe
    have hAir := (hs (w.col i)).air (w.row i + 1) hGe
    have hSt := (hw i).2
    rw [hAir] at hSt; cases hSt
  obtain ⟨a, y, rfl⟩ := Encoding.covers_window w
  cases a with
  | v c0 =>
    have h3 : y + 3 + 1 < (p.col c0).top := hIn 3
    unfold stoneCount at hLt
    have hcases : ∀ j : Col, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases hcases c0 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | hz c0 =>
    have h0 := hIn 0; have h1 := hIn 1; have h2 := hIn 2; have h3 := hIn 3
    unfold stoneCount at hLt
    match c0 with
    | ⟨0, _⟩ =>
      have c0' : y + 1 < (p.col 0).top := h0
      have c1' : y + 1 < (p.col 1).top := h1
      have c2' : y + 1 < (p.col 2).top := h2
      have c3' : y + 1 < (p.col 3).top := h3
      omega
    | ⟨1, _⟩ =>
      have c1' : y + 1 < (p.col 1).top := h0
      have c2' : y + 1 < (p.col 2).top := h1
      have c3' : y + 1 < (p.col 3).top := h2
      have c4' : y + 1 < (p.col 4).top := h3
      omega
    | ⟨2, _⟩ =>
      have c2' : y + 1 < (p.col 2).top := h0
      have c3' : y + 1 < (p.col 3).top := h1
      have c4' : y + 1 < (p.col 4).top := h2
      have c5' : y + 1 < (p.col 5).top := h3
      omega
  | up c0 =>
    have h0 := hIn 0; have h1 := hIn 1; have h2 := hIn 2; have h3 := hIn 3
    unfold stoneCount at hLt
    match c0 with
    | ⟨0, _⟩ =>
      have c0' : y + 1 < (p.col 0).top := h0
      have c1' : y + 2 < (p.col 1).top := h1
      have c2' : y + 3 < (p.col 2).top := h2
      have c3' : y + 4 < (p.col 3).top := h3
      omega
    | ⟨1, _⟩ =>
      have c1' : y + 1 < (p.col 1).top := h0
      have c2' : y + 2 < (p.col 2).top := h1
      have c3' : y + 3 < (p.col 3).top := h2
      have c4' : y + 4 < (p.col 4).top := h3
      omega
    | ⟨2, _⟩ =>
      have c2' : y + 1 < (p.col 2).top := h0
      have c3' : y + 2 < (p.col 3).top := h1
      have c4' : y + 3 < (p.col 4).top := h2
      have c5' : y + 4 < (p.col 5).top := h3
      omega
  | dn c0 =>
    have h0 := hIn 0; have h1 := hIn 1; have h2 := hIn 2; have h3 := hIn 3
    unfold stoneCount at hLt
    match c0 with
    | ⟨0, _⟩ =>
      have c0' : y + 4 < (p.col 0).top := h0
      have c1' : y + 3 < (p.col 1).top := h1
      have c2' : y + 2 < (p.col 2).top := h2
      have c3' : y + 1 < (p.col 3).top := h3
      omega
    | ⟨1, _⟩ =>
      have c1' : y + 4 < (p.col 1).top := h0
      have c2' : y + 3 < (p.col 2).top := h1
      have c3' : y + 2 < (p.col 3).top := h2
      have c4' : y + 1 < (p.col 4).top := h3
      omega
    | ⟨2, _⟩ =>
      have c2' : y + 4 < (p.col 2).top := h0
      have c3' : y + 3 < (p.col 3).top := h1
      have c4' : y + 2 < (p.col 4).top := h2
      have c5' : y + 1 < (p.col 5).top := h3
      omega

private theorem bwin_move2 {h : Nat} (hh : 3 ≤ h) (w r : Col)
    (hWin : BWin true (seqPos h [1, w, r])) :
    BWin false (play (play (emptyPos h) 1 false) w true) := by
  have hSt0 : ∀ c, Stack ((emptyPos h).col c) := emptyPos_stacks h
  have hSt1 := play_stacks hSt0 1 false
  have hSt2 := play_stacks hSt1 w true
  have hCnt2 : stoneCount (play (play (emptyPos h) 1 false) w true) = 2 := by
    rw [stoneCount_play _ hSt1, stoneCount_play _ hSt0, stoneCount_empty]
  have hFree : Free (play (play (emptyPos h) 1 false) w true) r := by
    change ((play (play (emptyPos h) 1 false) w true).col r).top ≤ h
    by_cases h1 : r = w
    · subst h1
      by_cases h2 : r = 1
      · subst h2; simp [play, putAxis, emptyPos, emptyAxis]; omega
      · simp [play, putAxis, emptyPos, emptyAxis, h2]; omega
    · by_cases h2 : r = 1
      · subst h2; simp [play, putAxis, emptyPos, emptyAxis, h1]; omega
      · simp [play, putAxis, emptyPos, emptyAxis, h1, h2]; omega
  have hLive : Live (play (play (emptyPos h) 1 false) w true) :=
    ⟨no_four_of_stoneCount_lt_4 hSt2 (by omega) false,
     no_four_of_stoneCount_lt_4 hSt2 (by omega) true, r, hFree⟩
  exact BWin.black hLive r hFree hWin

/-- Single-height opening glue: for any height `h ≥ 3`, winning all 6 Move-3 roots
    (`212`, `222`, `233`, `244`, `252`, `263`) implies Black's forced win from `emptyPos h`. -/
theorem bwin_empty_of_move3_roots {h : Nat} (hh : 3 ≤ h)
    (h212 : BWin true (seqPos h [1, 0, 1]))
    (h222 : BWin true (seqPos h [1, 1, 1]))
    (h233 : BWin true (seqPos h [1, 2, 2]))
    (h244 : BWin true (seqPos h [1, 3, 3]))
    (h252 : BWin true (seqPos h [1, 4, 1]))
    (h263 : BWin true (seqPos h [1, 5, 2])) :
    BWin false (emptyPos h) := by
  have hSt0 : ∀ c, Stack ((emptyPos h).col c) := emptyPos_stacks h
  have hSt1 := play_stacks hSt0 1 false
  have hCnt0 : stoneCount (emptyPos h) = 0 := stoneCount_empty h
  have hCnt1 : stoneCount (play (emptyPos h) 1 false) = 1 := by
    rw [stoneCount_play _ hSt0, stoneCount_empty]
  have hFree0 : Free (emptyPos h) 1 := by change 1 ≤ h; omega
  have hLive0 : Live (emptyPos h) :=
    ⟨no_four_of_stoneCount_lt_4 hSt0 (by omega) false,
     no_four_of_stoneCount_lt_4 hSt0 (by omega) true, 1, hFree0⟩
  have hFree1 : Free (play (emptyPos h) 1 false) 0 := by
    change ((play (emptyPos h) 1 false).col 0).top ≤ h
    simp [play, emptyPos, emptyAxis]; omega
  have hLive1 : Live (play (emptyPos h) 1 false) :=
    ⟨no_four_of_stoneCount_lt_4 hSt1 (by omega) false,
     no_four_of_stoneCount_lt_4 hSt1 (by omega) true, 0, hFree1⟩
  apply BWin.black hLive0 1 hFree0
  apply BWin.white hLive1
  intro w _
  match w with
  | ⟨0, _⟩ => exact bwin_move2 hh 0 1 h212
  | ⟨1, _⟩ => exact bwin_move2 hh 1 1 h222
  | ⟨2, _⟩ => exact bwin_move2 hh 2 2 h233
  | ⟨3, _⟩ => exact bwin_move2 hh 3 3 h244
  | ⟨4, _⟩ => exact bwin_move2 hh 4 1 h252
  | ⟨5, _⟩ => exact bwin_move2 hh 5 2 h263

/-- Parametric All-Odd `H ≥ 7` Opening Assembly (`airExtendPos` form):
    From infinite air-extended wins on `212@7`, `233@7`, `244@7`, `252@7`, `263@7`,
    plus `222@11` and finite `222@7`, `222@9`, Black forces a win on `emptyPos (2*m + 1)`
    for ALL `m ≥ 3` (all odd heights `H ≥ 7`). -/
theorem bwin_empty_all_odd_ge7
    (h212 : ∀ n, BWin true (airExtendPos (seqPos 7 [1, 0, 1]) n))
    (h233 : ∀ n, BWin true (airExtendPos (seqPos 7 [1, 2, 2]) n))
    (h244 : ∀ n, BWin true (airExtendPos (seqPos 7 [1, 3, 3]) n))
    (h252 : ∀ n, BWin true (airExtendPos (seqPos 7 [1, 4, 1]) n))
    (h263 : ∀ n, BWin true (airExtendPos (seqPos 7 [1, 5, 2]) n))
    (h222_7 : BWin true (seqPos 7 [1, 1, 1]))
    (h222_9 : BWin true (seqPos 9 [1, 1, 1]))
    (h222_11 : ∀ n, BWin true (airExtendPos (seqPos 11 [1, 1, 1]) n)) :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) := by
  intro m hm
  have hEq7 : 7 + 2 * (m - 3) = 2 * m + 1 := by omega
  have lift7 (ms : List Col) (hw : ∀ n, BWin true (airExtendPos (seqPos 7 ms) n)) :
      BWin true (seqPos (2 * m + 1) ms) := by
    have h := hw (m - 3)
    rw [seqPos_airExtend, hEq7] at h
    exact h
  have h222m : BWin true (seqPos (2 * m + 1) [1, 1, 1]) := by
    by_cases hm3 : m = 3
    · subst hm3; exact h222_7
    · by_cases hm4 : m = 4
      · subst hm4; exact h222_9
      · have hEq11 : 11 + 2 * (m - 5) = 2 * m + 1 := by omega
        have h := h222_11 (m - 5)
        rw [seqPos_airExtend, hEq11] at h
        exact h
  exact bwin_empty_of_move3_roots (by omega)
    (lift7 _ h212) h222m (lift7 _ h233) (lift7 _ h244) (lift7 _ h252) (lift7 _ h263)

/-- Direct `OddHybridCone` Opening Assembly (Version A — C-cone `@7` for `212/233/244/252`,
    either C or G cone `@7` for `263`, either C or G cone `@11` for `222` + finite `222@7, 222@9`). -/
theorem bwin_empty_all_odd_ge7_hybrid
    {isC263 isC222 : Bool}
    (h212 : ∀ r, OddHybridCone true (root212 7).pos r → BWin true r)
    (h233 : ∀ r, OddHybridCone true (root233 7).pos r → BWin true r)
    (h244 : ∀ r, OddHybridCone true (root244 7).pos r → BWin true r)
    (h252 : ∀ r, OddHybridCone true (root252 7).pos r → BWin true r)
    (h263 : ∀ r, OddHybridCone isC263 (root263 7).pos r → BWin true r)
    (h222_7 : BWin true (root222 7).pos)
    (h222_9 : BWin true (root222 9).pos)
    (h222_11 : ∀ r, OddHybridCone isC222 (root222 11).pos r → BWin true r) :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) := by
  have r212 : ∀ c, ((root212 7).cols c).len + 5 ≤ (root212 7).h := by decide
  have r233 : ∀ c, ((root233 7).cols c).len + 5 ≤ (root233 7).h := by decide
  have r244 : ∀ c, ((root244 7).cols c).len + 5 ≤ (root244 7).h := by decide
  have r252 : ∀ c, ((root252 7).cols c).len + 5 ≤ (root252 7).h := by decide
  have r263 : ∀ c, ((root263 7).cols c).len + 6 ≤ (root263 7).h := by decide
  have r222 : ∀ c, ((root222 11).cols c).len + 6 ≤ (root222 11).h := by decide
  exact bwin_empty_all_odd_ge7
    (fun n => by rw [← seqOddRep_pos]; exact h212 _ (.col (airExtendPos_in_cone_rep (root212 7) r212 n)))
    (fun n => by rw [← seqOddRep_pos]; exact h233 _ (.col (airExtendPos_in_cone_rep (root233 7) r233 n)))
    (fun n => by rw [← seqOddRep_pos]; exact h244 _ (.col (airExtendPos_in_cone_rep (root244 7) r244 n)))
    (fun n => by rw [← seqOddRep_pos]; exact h252 _ (.col (airExtendPos_in_cone_rep (root252 7) r252 n)))
    (fun n => by rw [← seqOddRep_pos]; exact h263 _ (airExtendPos_in_hybridCone isC263 (root263 7) r263 n))
    (by rw [← seqOddRep_pos]; exact h222_7)
    (by rw [← seqOddRep_pos]; exact h222_9)
    (fun n => by rw [← seqOddRep_pos]; exact h222_11 _ (airExtendPos_in_hybridCone isC222 (root222 11) r222 n))

/-- Direct `OddHybridCone` Opening Assembly (Version B — supports pure-G or hybrid `@9` cones
    for `212/233/244/252` paired with finite `@7` proofs, plus G/C `@7` for `263`, plus G/C `@9`
    or `@11` for `222` + finite `222@7, 222@9`). -/
theorem bwin_empty_all_odd_ge7_hybrid9
    {isC212 isC233 isC244 isC252 isC263 isC222 : Bool}
    (h212_7 : BWin true (root212 7).pos)
    (h212_9 : ∀ r, OddHybridCone isC212 (root212 9).pos r → BWin true r)
    (h233_7 : BWin true (root233 7).pos)
    (h233_9 : ∀ r, OddHybridCone isC233 (root233 9).pos r → BWin true r)
    (h244_7 : BWin true (root244 7).pos)
    (h244_9 : ∀ r, OddHybridCone isC244 (root244 9).pos r → BWin true r)
    (h252_7 : BWin true (root252 7).pos)
    (h252_9 : ∀ r, OddHybridCone isC252 (root252 9).pos r → BWin true r)
    (h263_7 : ∀ r, OddHybridCone isC263 (root263 7).pos r → BWin true r)
    (h222_7 : BWin true (root222 7).pos)
    (h222_9 : BWin true (root222 9).pos)
    (h222_11 : ∀ r, OddHybridCone isC222 (root222 11).pos r → BWin true r) :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) := by
  have r212 : ∀ c, ((root212 9).cols c).len + 6 ≤ (root212 9).h := by decide
  have r233 : ∀ c, ((root233 9).cols c).len + 6 ≤ (root233 9).h := by decide
  have r244 : ∀ c, ((root244 9).cols c).len + 6 ≤ (root244 9).h := by decide
  have r252 : ∀ c, ((root252 9).cols c).len + 6 ≤ (root252 9).h := by decide
  have r263 : ∀ c, ((root263 7).cols c).len + 6 ≤ (root263 7).h := by decide
  have r222 : ∀ c, ((root222 11).cols c).len + 6 ≤ (root222 11).h := by decide
  have combine79 (ms : List Col) (isC : Bool)
      (h7 : BWin true (seqOddRep 7 ms).pos)
      (h9 : ∀ r, OddHybridCone isC (seqOddRep 9 ms).pos r → BWin true r)
      (hRoom : ∀ c, ((seqOddRep 9 ms).cols c).len + 6 ≤ (seqOddRep 9 ms).h) :
      ∀ n, BWin true (airExtendPos (seqPos 7 ms) n) := by
    intro n
    cases n with
    | zero =>
      rw [← seqOddRep_pos]
      exact h7
    | succ k =>
      have hEq : airExtendPos (seqPos 7 ms) (k + 1) = airExtendPos (seqOddRep 9 ms).pos k := by
        rw [seqPos_airExtend, seqOddRep_pos, seqPos_airExtend]
        congr 1; omega
      rw [hEq]
      exact h9 _ (airExtendPos_in_hybridCone isC (seqOddRep 9 ms) hRoom k)
  exact bwin_empty_all_odd_ge7
    (combine79 [1, 0, 1] isC212 h212_7 h212_9 r212)
    (combine79 [1, 2, 2] isC233 h233_7 h233_9 r233)
    (combine79 [1, 3, 3] isC244 h244_7 h244_9 r244)
    (combine79 [1, 4, 1] isC252 h252_7 h252_9 r252)
    (fun n => by rw [← seqOddRep_pos]; exact h263_7 _ (airExtendPos_in_hybridCone isC263 (root263 7) r263 n))
    (by rw [← seqOddRep_pos]; exact h222_7)
    (by rw [← seqOddRep_pos]; exact h222_9)
    (fun n => by rw [← seqOddRep_pos]; exact h222_11 _ (airExtendPos_in_hybridCone isC222 (root222 11) r222 n))

/-- Direct `OddHybridCone` Opening Assembly (Version C — takes `bwin_empty_7 : BWin false (emptyPos 7)`
    directly for `H = 7`, plus `@9` hybrid/G/C cones for `212/233/244/252/263`, finite `222@9`,
    and `@11` hybrid/G/C cone for `222`). -/
theorem bwin_empty_all_odd_ge7_from_h7
    {isC212 isC233 isC244 isC252 isC263 isC222 : Bool}
    (hEmpty7 : BWin false (emptyPos 7))
    (h212_9 : ∀ r, OddHybridCone isC212 (root212 9).pos r → BWin true r)
    (h233_9 : ∀ r, OddHybridCone isC233 (root233 9).pos r → BWin true r)
    (h244_9 : ∀ r, OddHybridCone isC244 (root244 9).pos r → BWin true r)
    (h252_9 : ∀ r, OddHybridCone isC252 (root252 9).pos r → BWin true r)
    (h263_9 : ∀ r, OddHybridCone isC263 (root263 9).pos r → BWin true r)
    (h222_9 : BWin true (root222 9).pos)
    (h222_11 : ∀ r, OddHybridCone isC222 (root222 11).pos r → BWin true r) :
    ∀ m : Nat, 3 ≤ m → BWin false (emptyPos (2 * m + 1)) := by
  have r212 : ∀ c, ((root212 9).cols c).len + 6 ≤ (root212 9).h := by decide
  have r233 : ∀ c, ((root233 9).cols c).len + 6 ≤ (root233 9).h := by decide
  have r244 : ∀ c, ((root244 9).cols c).len + 6 ≤ (root244 9).h := by decide
  have r252 : ∀ c, ((root252 9).cols c).len + 6 ≤ (root252 9).h := by decide
  have r263 : ∀ c, ((root263 9).cols c).len + 6 ≤ (root263 9).h := by decide
  have r222 : ∀ c, ((root222 11).cols c).len + 6 ≤ (root222 11).h := by decide
  intro m hm
  by_cases hm3 : m = 3
  · subst hm3; exact hEmpty7
  · have hm4 : 4 ≤ m := by omega
    have hEq9 : 9 + 2 * (m - 4) = 2 * m + 1 := by omega
    have lift9 (ms : List Col) (isC : Bool)
        (h9 : ∀ r, OddHybridCone isC (seqOddRep 9 ms).pos r → BWin true r)
        (hRoom : ∀ c, ((seqOddRep 9 ms).cols c).len + 6 ≤ (seqOddRep 9 ms).h) :
        BWin true (seqPos (2 * m + 1) ms) := by
      have h := h9 _ (airExtendPos_in_hybridCone isC (seqOddRep 9 ms) hRoom (m - 4))
      rw [seqOddRep_pos, seqPos_airExtend, hEq9] at h
      exact h
    have h222m : BWin true (seqPos (2 * m + 1) [1, 1, 1]) := by
      by_cases h4 : m = 4
      · subst h4; rw [← seqOddRep_pos]; exact h222_9
      · have hEq11 : 11 + 2 * (m - 5) = 2 * m + 1 := by omega
        have h := h222_11 _ (airExtendPos_in_hybridCone isC222 (root222 11) r222 (m - 5))
        rw [root222, seqOddRep_pos, seqPos_airExtend, hEq11] at h
        exact h
    exact bwin_empty_of_move3_roots (by omega)
      (lift9 [1, 0, 1] isC212 h212_9 r212)
      h222m
      (lift9 [1, 2, 2] isC233 h233_9 r233)
      (lift9 [1, 3, 3] isC244 h244_9 r244)
      (lift9 [1, 4, 1] isC252 h252_9 r252)
      (lift9 [1, 5, 2] isC263 h263_9 r263)

-- ============================================================================
-- 3. Exact Non-Win Base Cases: `H = 1` and `H = 3` (Constructive Pairing Defense)
-- ============================================================================

/-- Column pairing `(0, 1), (2, 3), (4, 5)` for White's non-loss defense on `H ≤ 3`. -/
private def pairCol : Col → Col
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4

private theorem pairCol_invol (c : Col) : pairCol (pairCol c) = c := by
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

private theorem pairCol_ne : ∀ c : Col, pairCol c ≠ c := by decide

/-- White pairing invariant on height `h ≤ 3`:
    - Equal column heights inside each pair `(0,1), (2,3), (4,5)`
    - Every filled row `y` in the central pair `{2, 3}` contains at least one White stone. -/
private structure SmallHeightInv (p : Pos) : Prop where
  hLe3 : p.h ≤ 3
  stacks : ∀ c, Stack (p.col c)
  eqTop : ∀ c, (p.col c).top = (p.col (pairCol c)).top
  centerWhite : ∀ y, 1 ≤ y → y < (p.col 2).top →
    (p.col 2).read y = .stone true ∨ (p.col 3).read y = .stone true

/-- On `p.h ≤ 3`, every 4-in-a-row is horizontal and therefore uses BOTH col 2 and col 3 at the same row. -/
private theorem four_uses_col2_col3 {p : Pos} (hh : p.h ≤ 3) {x : Bool} (h4 : Four p x) :
    ∃ y, 1 ≤ y ∧ y ≤ p.h ∧ (p.col 2).read y = .stone x ∧ (p.col 3).read y = .stone x := by
  obtain ⟨w, hw⟩ := (four_window p x).mp h4
  obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
  cases a with
  | v c0 =>
    have h3 := (hw 3).1
    simp only [Encoding.win_row] at h3; dsimp only [Line.dy] at h3; omega
  | up c0 =>
    have h3 := (hw 3).1
    simp only [Encoding.win_row] at h3; dsimp only [Line.dy] at h3; omega
  | dn c0 =>
    have h0 := (hw 0).1
    simp only [Encoding.win_row] at h0; dsimp only [Line.dy] at h0; omega
  | hz c0 =>
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    simp only [Encoding.win_col, Encoding.win_row] at h0 h1 h2 h3
    dsimp only [Line.col, Line.dy] at h0 h1 h2 h3
    simp only [Nat.add_zero] at h0 h1 h2 h3
    match c0 with
    | ⟨0, _⟩ => exact ⟨baseY + 1, by omega, by omega, h2.2, h3.2⟩
    | ⟨1, _⟩ => exact ⟨baseY + 1, by omega, by omega, h1.2, h2.2⟩
    | ⟨2, _⟩ => exact ⟨baseY + 1, by omega, by omega, h0.2, h1.2⟩

private theorem no_black_four_of_inv {p : Pos} (inv : SmallHeightInv p) : ¬ Four p false := by
  intro h4
  obtain ⟨y, hy1, _, h2, h3⟩ := four_uses_col2_col3 inv.hLe3 h4
  have hLt : y < (p.col 2).top := by
    apply Nat.lt_of_not_ge
    intro hGe
    have hAir := (inv.stacks 2).air y hGe
    rw [hAir] at h2; cases h2
  rcases inv.centerWhite y hy1 hLt with hw2 | hw3
  · rw [hw2] at h2; cases h2
  · rw [hw3] at h3; cases h3

private theorem no_black_four_after_black_move {p : Pos} (inv : SmallHeightInv p) (c : Col) :
    ¬ Four (play p c false) false := by
  intro h4
  obtain ⟨y, hy1, _, h2, h3⟩ := four_uses_col2_col3 (p := play p c false) inv.hLe3 h4
  have hEq23 : (p.col 2).top = (p.col 3).top := inv.eqTop 2
  by_cases hLt : y < (p.col 2).top
  · have hRead2 : ((play p c false).col 2).read y = (p.col 2).read y := by
      by_cases hc2 : (2 : Col) = c
      · subst hc2; simp [play, putAxis, show y ≠ (p.col 2).top by omega]
      · simp [play, hc2]
    have hRead3 : ((play p c false).col 3).read y = (p.col 3).read y := by
      by_cases hc3 : (3 : Col) = c
      · subst hc3; simp [play, putAxis, show y ≠ (p.col 3).top by omega]
      · simp [play, hc3]
    rw [hRead2] at h2; rw [hRead3] at h3
    rcases inv.centerWhite y hy1 hLt with hw2 | hw3
    · rw [hw2] at h2; cases h2
    · rw [hw3] at h3; cases h3
  · by_cases hc2 : (2 : Col) = c
    · have hc3 : (3 : Col) ≠ c := by rw [← hc2]; decide
      have hRead3 : ((play p c false).col 3).read y = (p.col 3).read y := by simp [play, hc3]
      rw [hRead3, (inv.stacks 3).air y (by omega)] at h3; cases h3
    · have hRead2 : ((play p c false).col 2).read y = (p.col 2).read y := by simp [play, hc2]
      rw [hRead2, (inv.stacks 2).air y (by omega)] at h2; cases h2

private theorem smallHeightInv_step {p : Pos} (inv : SmallHeightInv p) (c : Col) :
    SmallHeightInv (play (play p c false) (pairCol c) true) := by
  have hSt1 := play_stacks inv.stacks c false
  have hSt2 := play_stacks hSt1 (pairCol c) true
  have hNe : pairCol c ≠ c := pairCol_ne c
  have hTopAfter (j : Col) : ((play (play p c false) (pairCol c) true).col j).top =
      if j = pairCol c ∨ j = c then (p.col j).top + 1 else (p.col j).top := by
    by_cases h1 : j = pairCol c
    · subst h1; simp [play, putAxis, hNe]
    · by_cases h2 : j = c
      · subst h2; simp [play, putAxis, h1]
      · simp [play, h1, h2]
  refine ⟨inv.hLe3, hSt2, ?_, ?_⟩
  · intro j
    rw [hTopAfter j, hTopAfter (pairCol j), inv.eqTop j]
    have hIff : (pairCol j = pairCol c ∨ pairCol j = c) ↔ (j = pairCol c ∨ j = c) := by
      constructor
      · rintro (h | h)
        · right; simpa only [pairCol_invol] using congrArg pairCol h
        · left; simpa only [pairCol_invol] using congrArg pairCol h
      · rintro (h | h)
        · right; simpa only [pairCol_invol] using congrArg pairCol h
        · left; simpa only [pairCol_invol] using congrArg pairCol h
    by_cases h : j = pairCol c ∨ j = c
    · rw [ite_eq_left h, ite_eq_left (hIff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hIff.mp h'))]
  · intro y hy1 hyLt
    rw [hTopAfter 2] at hyLt
    have hEq23 : (p.col 2).top = (p.col 3).top := inv.eqTop 2
    by_cases hyOld : y < (p.col 2).top
    · have hReadOld (j : Col) (hyj : y < (p.col j).top) :
          ((play (play p c false) (pairCol c) true).col j).read y = (p.col j).read y := by
        by_cases h1 : j = pairCol c
        · subst h1
          simp [play, putAxis, hNe, show y ≠ (p.col (pairCol c)).top by omega]
        · by_cases h2 : j = c
          · subst h2
            simp [play, putAxis, h1, show y ≠ (p.col j).top by omega]
          · simp [play, h1, h2]
      rw [hReadOld 2 hyOld, hReadOld 3 (by omega)]
      exact inv.centerWhite y hy1 hyOld
    · have hC23 : (2 : Col) = pairCol c ∨ (2 : Col) = c := by
        by_cases h : (2 : Col) = pairCol c ∨ (2 : Col) = c
        · exact h
        · rw [ite_eq_right h] at hyLt; omega
      rw [ite_eq_left hC23] at hyLt
      have hyTop : y = (p.col 2).top := by omega
      rcases hC23 with hPc | hC
      · left
        rw [hyTop]
        simp [play, putAxis, ← hPc, hPc ▸ hNe]
      · right
        have hPc3 : pairCol c = 3 := by rw [← hC]; rfl
        rw [hyTop, hEq23]
        simp [play, putAxis, hPc3, show (3 : Col) ≠ c by rw [← hC]; decide]

private theorem not_bwin_of_smallHeightInv (k : Nat) :
    ∀ p : Pos, holes p = k → SmallHeightInv p → ¬ BWin false p := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hk inv hWin
    cases hWin with
    | terminal black _ => exact no_black_four_of_inv inv black
    | black _ c free child =>
      cases child with
      | terminal black' _ => exact no_black_four_after_black_move inv c black'
      | white _ reply =>
        have hFreeW : Free (play p c false) (pairCol c) := by
          change ((play p c false).col (pairCol c)).top ≤ p.h
          simp only [play, pairCol_ne c, ↓reduceIte]
          rw [← inv.eqTop c]
          exact free
        have hNextWin := reply (pairCol c) hFreeW
        have hInv' := smallHeightInv_step inv c
        have hDec1 := holes_play free false
        have hDec2 := holes_play hFreeW true
        exact ih _ (by omega) _ rfl hInv' hNextWin

/-- Constructive proof that Black has NO forced win on `emptyPos h` for any `h ≤ 3`. -/
theorem not_bwin_empty_of_h_le_3 {h : Nat} (hh : h ≤ 3) : ¬ BWin false (emptyPos h) := by
  apply not_bwin_of_smallHeightInv (holes (emptyPos h)) (emptyPos h) rfl
  exact ⟨hh, emptyPos_stacks h, fun _ => rfl, fun y hy1 hyLt => by
    change y < 1 at hyLt; omega⟩

theorem not_bwin_empty_1 : ¬ BWin false (emptyPos 1) :=
  not_bwin_empty_of_h_le_3 (by omega)

theorem not_bwin_empty_3 : ¬ BWin false (emptyPos 3) :=
  not_bwin_empty_of_h_le_3 (by omega)

-- ============================================================================
-- 4. Generalized Pairing Defense Leaf (`genPairDefenseCheck`) &
--    General Finite White-Defense Verifier (`FiniteDefenseFile`, reusable for `H = 5`)
-- ============================================================================

def oddRepBlackMask (p : OddRep) (c : Col) : Nat :=
  (p.cols c).black &&& lowBits (p.cols c).len

def oddRepWhiteMask (p : OddRep) (c : Col) : Nat :=
  lowBits (p.cols c).len ^^^ oddRepBlackMask p c

def addBit (m : Col → Nat) (c : Col) (y : Nat) : Col → Nat :=
  fun j => if j == c then m j ||| 2 ^ y else m j

theorem oddRepBlackMask_bit (p : OddRep) (c : Col) (y : Nat) :
    (oddRepBlackMask p c).testBit y = true ↔
      y < (p.cols c).len ∧ (p.pos.col c).read (y + 1) = .stone false := by
  simp only [oddRepBlackMask, lowBits, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, OddRep.pos_col, packedAxis_succ]
  by_cases hy : y < (p.cols c).len
  · rw [ite_eq_left hy]
    cases (p.cols c).black.testBit y <;> simp [hy]
  · rw [ite_eq_right hy]; simp [hy]

theorem oddRepWhiteMask_bit (p : OddRep) (c : Col) (y : Nat) :
    (oddRepWhiteMask p c).testBit y = true ↔
      y < (p.cols c).len ∧ (p.pos.col c).read (y + 1) = .stone true := by
  simp only [oddRepWhiteMask, oddRepBlackMask, lowBits, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, OddRep.pos_col, packedAxis_succ]
  by_cases hy : y < (p.cols c).len
  · rw [ite_eq_left hy]
    cases (p.cols c).black.testBit y <;> simp [hy]
  · rw [ite_eq_right hy]; simp [hy]

theorem addBit_bit (m : Col → Nat) (c : Col) (y : Nat) (j : Col) (r : Nat) :
    (addBit m c y j).testBit r = true ↔ (m j).testBit r = true ∨ (j = c ∧ r = y) := by
  unfold addBit
  by_cases hj : j = c
  · subst hj
    simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, true_and]
    exact ⟨fun h => h.elim Or.inl (fun e => Or.inr e.symm),
      fun h => h.elim Or.inl (fun e => Or.inr e.symm)⟩
  · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte, hj, false_and, or_false]

private theorem white_four_of_maskFour_add {p : OddRep} {c : Col} {y : Nat} {q : Pos}
    (hFit : ∀ j, (p.cols j).len ≤ p.h) (hy : y < p.h)
    (hM : maskFour (addBit (oddRepWhiteMask p) c y) = true)
    (hqh : q.h = p.h)
    (hSub : ∀ j r, r < (p.cols j).len → (p.pos.col j).read (r + 1) = .stone true →
      (q.col j).read (r + 1) = .stone true)
    (hNew : (q.col c).read (y + 1) = .stone true) :
    Four q true := by
  rw [four_window]
  rw [maskFour_spec, hasFour_window] at hM
  obtain ⟨w, hw⟩ := hM
  refine ⟨w, fun i => ?_⟩
  rcases (addBit_bit _ _ _ _ _).mp (hw i) with hOld | ⟨hc, hr⟩
  · obtain ⟨hlt, hst⟩ := (oddRepWhiteMask_bit p (w.col i) (w.row i)).mp hOld
    exact ⟨by rw [hqh]; exact Nat.lt_of_lt_of_le hlt (hFit _), hSub _ _ hlt hst⟩
  · rw [hc, hr]
    exact ⟨hqh ▸ hy, hNew⟩

/-- Generalized column-pair group `(a, b, k)`: bottom `k` empty cells of `a` and `b`
    are cross-paired `(a, len a + d) ↔ (b, len b + d)` (`0 ≤ d < k`), and all empty
    cells above `len c + k` (or `len c` if unpaired) are vertically paired up to static
    White cap `wcap c`. -/
def countInGroups : List (Col × Col × Nat) → Col → Nat
  | [], _ => 0
  | (a, b, _) :: rest, c =>
    (if a == c then 1 else 0) + (if b == c then 1 else 0) + countInGroups rest c

def crossKOf : List (Col × Col × Nat) → Col → Nat
  | [], _ => 0
  | (a, b, k) :: rest, c =>
    if a == c || b == c then k else crossKOf rest c

def partnerInGroups : List (Col × Col × Nat) → Col → Option Col
  | [], _ => none
  | (a, b, _) :: rest, c =>
    if a == c then some b
    else if b == c then some a
    else partnerInGroups rest c

def stepGroup : List (Col × Col × Nat) → Col → List (Col × Col × Nat)
  | [], _ => []
  | (a, b, k) :: rest, c =>
    if a == c || b == c then
      if k ≤ 1 then rest else (a, b, k - 1) :: rest
    else
      (a, b, k) :: stepGroup rest c

def defStartG (p : OddRep) (groups : List (Col × Col × Nat)) (c : Col) : Nat :=
  (p.cols c).len + crossKOf groups c

def findWCapAux (H : Nat) (wMask : Col → Nat) (c : Col) : Nat → Nat → Nat
  | _, 0 => H
  | r, fuel + 1 =>
    if r < H then
      if maskFour (addBit wMask c r) then r
      else findWCapAux H wMask c (r + 2) fuel
    else H

def evenBits : Nat → Nat
  | 0 => 0
  | n + 1 => if n % 2 == 0 then evenBits n ||| 2 ^ n else evenBits n

def oddBits : Nat → Nat
  | 0 => 0
  | n + 1 => if n % 2 == 1 then oddBits n ||| 2 ^ n else oddBits n

theorem evenBits_bit (n y : Nat) :
    (evenBits n).testBit y = decide (y < n ∧ y % 2 = 0) := by
  induction n with
  | zero => simp [evenBits]
  | succ n ih =>
    unfold evenBits
    by_cases hp : n % 2 = 0
    · simp only [hp, beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hy : y = n
      · subst hy; simp [hp]
      · have hne : n ≠ y := Ne.symm hy
        have hlt : y < n + 1 ↔ y < n := by omega
        simp [hne, hlt]
    · have hpf : (n % 2 == 0) = false := beq_eq_false_iff_ne.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hy : y = n
      · subst hy; simp [hp]
      · have hlt : y < n + 1 ↔ y < n := by omega
        simp [hlt]

theorem oddBits_bit (n y : Nat) :
    (oddBits n).testBit y = decide (y < n ∧ y % 2 = 1) := by
  induction n with
  | zero => simp [oddBits]
  | succ n ih =>
    unfold oddBits
    by_cases hp : n % 2 = 1
    · simp only [hp, beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hy : y = n
      · subst hy; simp [hp]
      · have hne : n ≠ y := Ne.symm hy
        have hlt : y < n + 1 ↔ y < n := by omega
        simp [hne, hlt]
    · have hpf : (n % 2 == 1) = false := beq_eq_false_iff_ne.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hy : y = n
      · subst hy; simp [hp]
      · have hlt : y < n + 1 ↔ y < n := by omega
        simp [hlt]

def lineMaskP (m : Col → Nat) (a : Line) : Nat :=
  (m (a.col 0) >>> a.dy 0) &&& (m (a.col 1) >>> a.dy 1) &&&
  (m (a.col 2) >>> a.dy 2) &&& (m (a.col 3) >>> a.dy 3)

theorem lineMaskP_bit (m : Col → Nat) (a : Line) (baseY : Nat) :
    (lineMaskP m a).testBit baseY = (Encoding.fins 4).xs.all fun i => (m (a.col i)).testBit (baseY + a.dy i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [lineMaskP, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
    List.all_eq_true, Nat.add_comm _ baseY]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i _
    match i with
    | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
  · intro h
    exact ⟨⟨⟨h 0 ((Encoding.fins 4).mem 0), h 1 ((Encoding.fins 4).mem 1)⟩,
      h 2 ((Encoding.fins 4).mem 2)⟩, h 3 ((Encoding.fins 4).mem 3)⟩

theorem six_eta {α : Type} (f : Col → α) :
    six (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
  funext c
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

theorem testBit_zero_of_eq_zero (n : Nat) (h : n = 0) (y : Nat) : n.testBit y = false := by
  subst h; simp

def defWCapCol (p : OddRep) (w0 : Col → Nat) (groups : List (Col × Col × Nat)) (c : Col) : Nat :=
  findWCapAux p.h w0 c (defStartG p groups c + 1) p.h

def defWCapG (p : OddRep) (groups : List (Col × Col × Nat)) (c : Col) : Nat :=
  defWCapCol p (oddRepWhiteMask p) groups c

def defForbiddenMask (p : OddRep) (w0 : Col → Nat) (evM oddM : Nat)
    (groups : List (Col × Col × Nat)) (caps : Col → Nat) (c : Col) : Nat :=
  let st := defStartG p groups c
  let vTop := bandBits (st + 1) p.h &&& (if st % 2 == 0 then oddM else evM)
  w0 c ||| bandBits (caps c) p.h ||| vTop

def defAllowCol (p : OddRep) (w0 : Col → Nat) (evM oddM full : Nat)
    (groups : List (Col × Col × Nat)) (caps : Col → Nat) (c : Col) : Nat :=
  full ^^^ (defForbiddenMask p w0 evM oddM groups caps c &&& full)

def windowHitsGroup (p : OddRep) (a : Line) (baseY : Nat) (g : Col × Col × Nat) : Bool :=
  let (ca, cb, k) := g
  let la := (p.cols ca).len
  let lb := (p.cols cb).len
  (Encoding.fins 4).xs.any fun i =>
    let ri := baseY + a.dy i
    (a.col i == ca) && decide (la ≤ ri ∧ ri < la + k) &&
    (Encoding.fins 4).xs.any fun j =>
      let rj := baseY + a.dy j
      (a.col j == cb) && decide (lb ≤ rj ∧ rj - lb = ri - la)

/-- Decidable Generalized Shifted-Pair + Vertical-Pair + Static White Cap Defense Checker
    (memoized via `six` + fast `maskFour allow` short-circuit for ultra-fast kernel checks!). -/
def genPairDefenseCheck (p : OddRep) (groups : List (Col × Col × Nat)) : Bool :=
  allCols (fun c => Nat.ble (p.cols c).len p.h) &&
  groups.all (fun g =>
    g.1 != g.2.1 && Nat.ble 1 g.2.2 &&
    Nat.ble ((p.cols g.1).len + g.2.2) p.h &&
    Nat.ble ((p.cols g.2.1).len + g.2.2) p.h) &&
  allCols (fun c => Nat.ble (countInGroups groups c) 1 &&
    ((p.h - defStartG p groups c) % 2 == 0)) &&
  let w0 := six (oddRepWhiteMask p 0) (oddRepWhiteMask p 1) (oddRepWhiteMask p 2)
                (oddRepWhiteMask p 3) (oddRepWhiteMask p 4) (oddRepWhiteMask p 5)
  let evM := evenBits p.h
  let oddM := oddBits p.h
  let full := lowBits p.h
  let caps := six (defWCapCol p w0 groups 0) (defWCapCol p w0 groups 1) (defWCapCol p w0 groups 2)
                  (defWCapCol p w0 groups 3) (defWCapCol p w0 groups 4) (defWCapCol p w0 groups 5)
  let allow := six (defAllowCol p w0 evM oddM full groups caps 0)
                   (defAllowCol p w0 evM oddM full groups caps 1)
                   (defAllowCol p w0 evM oddM full groups caps 2)
                   (defAllowCol p w0 evM oddM full groups caps 3)
                   (defAllowCol p w0 evM oddM full groups caps 4)
                   (defAllowCol p w0 evM oddM full groups caps 5)
  if !maskFour allow then true
  else
    Encoding.lines.xs.all fun a =>
      let lm := lineMaskP allow a
      if lm == 0 then true
      else
        (List.range p.h).all fun baseY =>
          if lm.testBit baseY then
            groups.any (windowHitsGroup p a baseY)
          else true

private theorem findWCapAux_spec (H : Nat) (wMask : Col → Nat) (c : Col) (st : Nat) :
    ∀ fuel r, st + 1 ≤ r → (r - st) % 2 = 1 →
      let cap := findWCapAux H wMask c r fuel
      cap = H ∨ (st + 1 ≤ cap ∧ cap < H ∧ (cap - st) % 2 = 1 ∧ maskFour (addBit wMask c cap) = true) := by
  intro fuel
  induction fuel with
  | zero => intro r _ _; exact Or.inl rfl
  | succ fuel ih =>
    intro r hge hpar
    unfold findWCapAux
    by_cases hlt : r < H
    · rw [ite_eq_left hlt]
      by_cases hm : maskFour (addBit wMask c r) = true
      · rw [ite_eq_left hm]
        exact Or.inr ⟨hge, hlt, hpar, hm⟩
      · rw [ite_eq_right hm]
        exact ih (r + 2) (by omega) (by omega)
    · rw [ite_eq_right hlt]; exact Or.inl rfl

private theorem mem_countInGroups_pos {groups : List (Col × Col × Nat)}
    {g : Col × Col × Nat} (hg : g ∈ groups) {x : Col} (hx : x = g.1 ∨ x = g.2.1) :
    1 ≤ countInGroups groups x := by
  induction groups with
  | nil => cases hg
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    simp only [countInGroups]
    rcases List.mem_cons.mp hg with rfl | hR
    · rcases hx with rfl | rfl <;> (simp; omega)
    · have := ih hR; omega

private theorem crossKOf_zero_of_count_zero {groups : List (Col × Col × Nat)} {c : Col}
    (h0 : countInGroups groups c = 0) : crossKOf groups c = 0 := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b, k⟩
    simp only [countInGroups] at h0
    have ha : (a == c) = false := by cases h : (a == c) <;> simp [h] at h0 ⊢
    have hb : (b == c) = false := by cases h : (b == c) <;> simp [h] at h0 ⊢
    simp only [crossKOf, ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (by simp [ha, hb] at h0; omega)

private theorem crossKOf_of_mem {groups : List (Col × Col × Nat)}
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {g : Col × Col × Nat} (hg : g ∈ groups) {x : Col} (hx : x = g.1 ∨ x = g.2.1) :
    crossKOf groups x = g.2.2 := by
  induction groups with
  | nil => cases hg
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    rcases List.mem_cons.mp hg with rfl | hR
    · rcases hx with rfl | rfl <;> simp [crossKOf]
    · have hPosR := mem_countInGroups_pos hR hx
      have hxLe := hCnt x
      simp only [countInGroups] at hxLe
      have hna : ya ≠ x := fun e => by subst e; simp at hxLe; omega
      have hnb : yb ≠ x := fun e => by subst e; simp at hxLe; omega
      simp only [crossKOf, beq_eq_false_iff_ne.mpr hna, beq_eq_false_iff_ne.mpr hnb,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j => by have := hCnt j; simp only [countInGroups] at this; omega) hR

private theorem exists_group_of_count_pos {groups : List (Col × Col × Nat)} {x : Col}
    (hPos : 1 ≤ countInGroups groups x) :
    ∃ g ∈ groups, x = g.1 ∨ x = g.2.1 := by
  induction groups with
  | nil => simp [countInGroups] at hPos
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    by_cases hx : x = ya ∨ x = yb
    · exact ⟨(ya, yb, yk), List.mem_cons_self, hx⟩
    · have hna : ya ≠ x := fun e => hx (Or.inl e.symm)
      have hnb : yb ≠ x := fun e => hx (Or.inr e.symm)
      simp only [countInGroups, beq_eq_false_iff_ne.mpr hna, beq_eq_false_iff_ne.mpr hnb,
        Bool.false_eq_true, ↓reduceIte] at hPos
      obtain ⟨g, hg, hxg⟩ := ih (by omega)
      exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩

private theorem unique_group_of_mem {groups : List (Col × Col × Nat)}
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {g1 g2 : Col × Col × Nat} (h1 : g1 ∈ groups) (h2 : g2 ∈ groups)
    {x : Col} (hx1 : x = g1.1 ∨ x = g1.2.1) (hx2 : x = g2.1 ∨ x = g2.2.1) :
    g1 = g2 := by
  induction groups with
  | nil => cases h1
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    have hCntR : ∀ j, countInGroups ys j ≤ 1 := fun j => by
      have := hCnt j; simp only [countInGroups] at this; omega
    rcases List.mem_cons.mp h1 with rfl | h1R
    · rcases List.mem_cons.mp h2 with rfl | h2R
      · rfl
      · have hPosR := mem_countInGroups_pos h2R hx2
        have hTot := hCnt x
        simp only [countInGroups] at hTot
        rcases hx1 with rfl | rfl <;> simp at hTot <;> omega
    · rcases List.mem_cons.mp h2 with rfl | h2R
      · have hPosR := mem_countInGroups_pos h1R hx1
        have hTot := hCnt x
        simp only [countInGroups] at hTot
        rcases hx2 with rfl | rfl <;> simp at hTot <;> omega
      · exact ih hCntR h1R h2R

private theorem group_step_props {groups : List (Col × Col × Nat)}
    (hNe : ∀ g ∈ groups, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2)
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {c : Col} (hc1 : countInGroups groups c = 1) :
    ∃ d : Col, d ≠ c ∧
      countInGroups groups d = 1 ∧
      crossKOf groups c = crossKOf groups d ∧ 1 ≤ crossKOf groups c ∧
      (∀ g ∈ stepGroup groups c, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2) ∧
      (∀ j, countInGroups (stepGroup groups c) j ≤ 1) ∧
      (∀ j, crossKOf (stepGroup groups c) j =
        if j = c ∨ j = d then crossKOf groups j - 1 else crossKOf groups j) ∧
      (∀ g ∈ stepGroup groups c, ∃ g0 ∈ groups,
        g.1 = g0.1 ∧ g.2.1 = g0.2.1 ∧
        if (g.1 = c ∧ g.2.1 = d) ∨ (g.1 = d ∧ g.2.1 = c) then
          g.2.2 + 1 = g0.2.2
        else
          g.1 ≠ c ∧ g.1 ≠ d ∧ g.2.1 ≠ c ∧ g.2.1 ≠ d ∧ g.2.2 = g0.2.2) ∧
      (∀ a b k m, (a, b, k) ∈ groups → m < k →
        ((a = c ∧ b = d ∨ a = d ∧ b = c) ∧ m = 0) ∨
        ∃ k', (a, b, k') ∈ stepGroup groups c ∧
          if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 ≤ m ∧ m - 1 < k'
          else a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ m < k') := by
  induction groups with
  | nil => simp [countInGroups] at hc1
  | cons g rest ih =>
    rcases g with ⟨ga, gb, gk⟩
    have hgab : ga ≠ gb := (hNe (ga, gb, gk) (by simp)).1
    have hgk : 1 ≤ gk := (hNe (ga, gb, gk) (by simp)).2
    have hNeR : ∀ x ∈ rest, x.1 ≠ x.2.1 ∧ 1 ≤ x.2.2 := fun x hx => hNe x (by simp [hx])
    have hCntR : ∀ j, countInGroups rest j ≤ 1 := fun j => by
      have := hCnt j; simp only [countInGroups] at this; omega
    have hGaR : countInGroups rest ga = 0 := by
      have := hCnt ga; simp only [countInGroups, beq_self_eq_true, ↓reduceIte] at this; omega
    have hGbR : countInGroups rest gb = 0 := by
      have := hCnt gb; simp only [countInGroups, beq_self_eq_true, ↓reduceIte] at this; omega
    by_cases hHere : ga = c ∨ gb = c
    · let d := if ga = c then gb else ga
      have hPairEq : (ga = c ∧ gb = d) ∨ (ga = d ∧ gb = c) := by
        dsimp only [d]
        rcases hHere with rfl | rfl
        · left; simp
        · right; simp [hgab]
      have hdc : d ≠ c := by
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hgab.symm
        · rw [← h1, ← h2]; exact hgab
      have hSet : ∀ j, (j = c ∨ j = d) ↔ (j = ga ∨ j = gb) := by
        intro j
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm
      have hOrTrue : ((ga == c) || (gb == c)) = true := by
        rcases hHere with rfl | rfl <;> simp
      have hCntD : countInGroups ((ga, gb, gk) :: rest) d = 1 := by
        rcases hPairEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [← h2]; simp [countInGroups, hgab, hGbR]
        · rw [← h1]; simp [countInGroups, Ne.symm hgab, hGaR]
      have hCrossCD : crossKOf ((ga, gb, gk) :: rest) c = crossKOf ((ga, gb, gk) :: rest) d := by
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; simp [crossKOf]
        · rw [← h1, ← h2]; simp [crossKOf]
      have hCrossC : crossKOf ((ga, gb, gk) :: rest) c = gk := by
        simp [crossKOf, hOrTrue]
      have hStepEq : stepGroup ((ga, gb, gk) :: rest) c =
          if gk ≤ 1 then rest else (ga, gb, gk - 1) :: rest := by
        simp [stepGroup, hOrTrue]
      have hRestDisj : ∀ x ∈ rest, x.1 ≠ c ∧ x.1 ≠ d ∧ x.2.1 ≠ c ∧ x.2.1 ≠ d := by
        intro x hx
        have hNot (u : Col) (hu : u = x.1 ∨ u = x.2.1) : u ≠ c ∧ u ≠ d := by
          have hPos := mem_countInGroups_pos hx hu
          have hContra (hcd : u = c ∨ u = d) : False := by
            have h0 : countInGroups rest u = 0 := by
              rcases (hSet u).mp hcd with rfl | rfl
              · exact hGaR
              · exact hGbR
            omega
          exact ⟨fun e => hContra (Or.inl e), fun e => hContra (Or.inr e)⟩
        have h1 := hNot x.1 (Or.inl rfl)
        have h2 := hNot x.2.1 (Or.inr rfl)
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      refine ⟨d, hdc, hCntD, hCrossCD, by rw [hCrossC]; exact hgk, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hStepEq] at hx
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1] at hx; exact hNeR x hx
        · rw [ite_eq_right hk1] at hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ⟨hgab, by dsimp only; omega⟩
          · exact hNeR x hxR
      · intro j
        rw [hStepEq]
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1]; exact hCntR j
        · rw [ite_eq_right hk1]; simpa only [countInGroups] using hCnt j
      · intro j
        rw [hStepEq]
        by_cases hj : j = ga ∨ j = gb
        · have hj' : j = c ∨ j = d := (hSet j).mpr hj
          rw [ite_eq_left hj']
          have hjOr : ((ga == j) || (gb == j)) = true := by rcases hj with rfl | rfl <;> simp
          have hjR : crossKOf rest j = 0 := crossKOf_zero_of_count_zero (by
            rcases hj with rfl | rfl; exact hGaR; exact hGbR)
          simp only [crossKOf, hjOr, ↓reduceIte]
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1, hjR]; omega
          · rw [ite_eq_right hk1]; simp [crossKOf, hjOr]
        · have hj' : ¬ (j = c ∨ j = d) := fun h => hj ((hSet j).mp h)
          rw [ite_eq_right hj']
          have hjOr : ((ga == j) || (gb == j)) = false := by
            have h1 : ga ≠ j := fun e => hj (Or.inl e.symm)
            have h2 : gb ≠ j := fun e => hj (Or.inr e.symm)
            simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1]; simp [crossKOf, hjOr]
          · rw [ite_eq_right hk1]; simp [crossKOf, hjOr]
      · intro x hx
        rw [hStepEq] at hx
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1] at hx
          have hd := hRestDisj x hx
          have hNotP : ¬ ((x.1 = c ∧ x.2.1 = d) ∨ (x.1 = d ∧ x.2.1 = c)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
          exact ⟨x, List.mem_cons_of_mem _ hx, rfl, rfl, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, rfl⟩⟩
        · rw [ite_eq_right hk1] at hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ⟨(ga, gb, gk), List.mem_cons_self, rfl, rfl, by rw [ite_eq_left hPairEq]; dsimp only; omega⟩
          · have hd := hRestDisj x hxR
            have hNotP : ¬ ((x.1 = c ∧ x.2.1 = d) ∨ (x.1 = d ∧ x.2.1 = c)) := by
              rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
            exact ⟨x, List.mem_cons_of_mem _ hxR, rfl, rfl, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, rfl⟩⟩
      · intro a b k m hMem hm
        rw [hStepEq]
        rcases List.mem_cons.mp hMem with hEq | hMemR
        · injection hEq with e1 e2; injection e2 with e2a e2b; subst e1 e2a e2b
          by_cases hm0 : m = 0
          · exact Or.inl ⟨hPairEq, hm0⟩
          · right
            have hkgt : ¬ (k ≤ 1) := by omega
            rw [ite_eq_right hkgt]
            exact ⟨k - 1, List.mem_cons_self, by rw [ite_eq_left hPairEq]; omega⟩
        · right
          have hd := hRestDisj (a, b, k) hMemR
          have hNotP : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
          refine ⟨k, ?_, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hm⟩⟩
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1]; exact hMemR
          · rw [ite_eq_right hk1]; exact List.mem_cons_of_mem _ hMemR
    · have hca : ga ≠ c := fun e => hHere (Or.inl e)
      have hcb : gb ≠ c := fun e => hHere (Or.inr e)
      have hOrF : ((ga == c) || (gb == c)) = false := by
        simp [beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb]
      have hcR : countInGroups rest c = 1 := by
        simp only [countInGroups, beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb,
          Bool.false_eq_true, ↓reduceIte] at hc1
        omega
      obtain ⟨d, hdc, hCntDR, hCrossCDR, hCrossCpos, hNeS, hCntS, hCrossS, hSubS, hMemS⟩ :=
        ih hNeR hCntR hcR
      have hda : ga ≠ d := fun e => by subst e; omega
      have hdb : gb ≠ d := fun e => by subst e; omega
      have hOrDF : ((ga == d) || (gb == d)) = false := by
        simp [beq_eq_false_iff_ne.mpr hda, beq_eq_false_iff_ne.mpr hdb]
      have hNotPHead : ¬ ((ga = c ∧ gb = d) ∨ (ga = d ∧ gb = c)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hca h1; exact hda h1
      refine ⟨d, hdc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [countInGroups, beq_eq_false_iff_ne.mpr hda, beq_eq_false_iff_ne.mpr hdb,
          Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [crossKOf, hOrF, hOrDF, Bool.false_eq_true, ↓reduceIte]; exact hCrossCDR
      · simp only [crossKOf, hOrF, Bool.false_eq_true, ↓reduceIte]; exact hCrossCpos
      · intro x hx
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact ⟨hgab, hgk⟩
        · exact hNeS x hxR
      · intro j
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte, countInGroups]
        by_cases hj : j = ga ∨ j = gb
        · have hjR0 : countInGroups rest j = 0 := by rcases hj with rfl | rfl; exact hGaR; exact hGbR
          have hStepZero : countInGroups (stepGroup rest c) j = 0 := by
            by_cases hPos : 1 ≤ countInGroups (stepGroup rest c) j
            · obtain ⟨y, hy, hyj⟩ := exists_group_of_count_pos hPos
              obtain ⟨g0, hg0, e1, e2, _⟩ := hSubS y hy
              have hMemJ : j = g0.1 ∨ j = g0.2.1 := by
                rcases hyj with h1 | h2
                · exact Or.inl (h1.trans e1)
                · exact Or.inr (h2.trans e2)
              have := mem_countInGroups_pos hg0 hMemJ
              omega
            · omega
          rw [hStepZero]
          rcases hj with rfl | rfl <;> simp [hgab, Ne.symm hgab]
        · have h1 : ga ≠ j := fun e => hj (Or.inl e.symm)
          have h2 : gb ≠ j := fun e => hj (Or.inr e.symm)
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
            Bool.false_eq_true, ↓reduceIte]
          have := hCntS j; omega
      · intro j
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte, crossKOf]
        by_cases hj : (ga == j) || (gb == j)
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hjNotCD : ¬ (j = c ∨ j = d) := by
            rcases Bool.or_eq_true_iff.mp hj with h1 | h2
            · have := beq_iff_eq.mp h1; subst this; rintro (rfl | rfl); exact hca rfl; exact hda rfl
            · have := beq_iff_eq.mp h2; subst this; rintro (rfl | rfl); exact hcb rfl; exact hdb rfl
          rw [ite_eq_right hjNotCD]
        · rw [ite_eq_right hj, ite_eq_right hj]; exact hCrossS j
      · intro x hx
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact ⟨(ga, gb, gk), List.mem_cons_self, rfl, rfl,
            by rw [ite_eq_right hNotPHead]; exact ⟨hca, hda, hcb, hdb, rfl⟩⟩
        · obtain ⟨g0, hg0, h1, h2, h3⟩ := hSubS x hxR
          exact ⟨g0, List.mem_cons_of_mem _ hg0, h1, h2, h3⟩
      · intro a b k m hMem hm
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hMem with hEq | hMemR
        · injection hEq with e1 e2; injection e2 with e2a e2b; subst e1 e2a e2b
          right; exact ⟨k, List.mem_cons_self,
            by rw [ite_eq_right hNotPHead]; exact ⟨hca, hda, hcb, hdb, hm⟩⟩
        · rcases hMemS a b k m hMemR hm with hZero | ⟨k', hk', hCond⟩
          · exact Or.inl hZero
          · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hCond⟩

/-- Inductive invariant for Generalized Pairing Defense (`genPairDefenseCheck`). -/
private structure GenPairInv (p : OddRep) (groups : List (Col × Col × Nat)) (caps : Col → Nat) : Prop where
  fit : ∀ c, (p.cols c).len ≤ p.h
  gValid : ∀ g ∈ groups, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2 ∧
    (p.cols g.1).len + g.2.2 ≤ p.h ∧ (p.cols g.2.1).len + g.2.2 ≤ p.h
  cntLe : ∀ c, countInGroups groups c ≤ 1
  evenRem : ∀ c, (p.h - defStartG p groups c) % 2 = 0
  capOk : ∀ c, caps c = p.h ∨
    (defStartG p groups c + 1 ≤ caps c ∧ caps c < p.h ∧
     (caps c - defStartG p groups c) % 2 = 1 ∧
     maskFour (addBit (oddRepWhiteMask p) c (caps c)) = true)
  killed : ∀ w : Window4, (∀ i, w.row i < p.h) →
    (∃ i, ((w.row i < (p.cols (w.col i)).len ∧ (p.pos.col (w.col i)).read (w.row i + 1) = .stone true) ∨
      caps (w.col i) ≤ w.row i ∨
      (defStartG p groups (w.col i) + 1 ≤ w.row i ∧ (w.row i - defStartG p groups (w.col i)) % 2 = 1))) ∨
    (∃ a b k d, (a, b, k) ∈ groups ∧ d < k ∧
      (∃ i, w.col i = a ∧ w.row i = (p.cols a).len + d) ∧
      (∃ j, w.col j = b ∧ w.row j = (p.cols b).len + d))

private theorem genPairInv_no_black_four {p : OddRep} {groups : List (Col × Col × Nat)}
    {caps : Col → Nat} (inv : GenPairInv p groups caps) : ¬ Four p.pos false := by
  intro h4
  obtain ⟨w, hw⟩ := (four_window p.pos false).mp h4
  have hRowLt (i : Fin 4) : w.row i < (p.cols (w.col i)).len := by
    have hst := (hw i).2
    simp only [OddRep.pos_col, packedAxis_succ] at hst
    split at hst
    · assumption
    · cases hst
  rcases inv.killed w (fun i => (hw i).1) with ⟨i, hForb⟩ | ⟨a, b, k, d, _, _, ⟨i, hc, hr⟩, _⟩
  · have hlt := hRowLt i
    have hst := (hw i).2
    rcases hForb with ⟨_, hW⟩ | hCap | ⟨hVert, _⟩
    · rw [hW] at hst; cases hst
    · rcases inv.capOk (w.col i) with hEq | ⟨hGe, _, _, _⟩
      · have := (hw i).1; change w.row i < p.h at this; omega
      · unfold defStartG at hGe; omega
    · unfold defStartG at hVert; omega
  · have hlt := hRowLt i; rw [hc, hr] at hlt; omega

private theorem genPairInv_no_black_four_after_move {p : OddRep} {groups : List (Col × Col × Nat)}
    {caps : Col → Nat} (inv : GenPairInv p groups caps) (c : Col) (hFree : Free p.pos c) :
    ¬ Four (play p.pos c false) false := by
  intro h4
  have hFreeLen : (p.cols c).len < p.h := by
    have := (oddFreeP_iff p c).mpr hFree; simp [oddFreeP, Nat.ble_eq] at this; omega
  obtain ⟨w, hw⟩ := (four_window _ false).mp h4
  have hCell (i : Fin 4) :
      (w.row i < (p.cols (w.col i)).len ∧ (p.pos.col (w.col i)).read (w.row i + 1) = .stone false) ∨
      (w.col i = c ∧ w.row i = (p.cols c).len) := by
    have hst := (hw i).2
    by_cases hci : w.col i = c
    · rw [hci] at hst ⊢
      simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top] at hst
      by_cases htop : w.row i = (p.cols c).len
      · right; exact ⟨rfl, htop⟩
      · left
        have hne : w.row i + 1 ≠ (p.cols c).len + 1 := by omega
        simp only [hne, ↓reduceIte, packedAxis_succ] at hst
        split at hst
        · rename_i hlt; exact ⟨hlt, by simp [OddRep.pos_col, packedAxis_succ, hlt, hst]⟩
        · cases hst
    · left
      simp only [play, hci, ↓reduceIte, OddRep.pos_col, packedAxis_succ] at hst
      split at hst
      · rename_i hlt; exact ⟨hlt, by simp [OddRep.pos_col, packedAxis_succ, hlt, hst]⟩
      · cases hst
  rcases inv.killed w (fun i => (hw i).1) with ⟨i, hForb⟩ | ⟨a, b, k, d, hMem, _, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
  · rcases hCell i with ⟨hlt, hB⟩ | ⟨hci, hri⟩
    · rcases hForb with ⟨_, hW⟩ | hCap | ⟨hVert, _⟩
      · rw [hW] at hB; cases hB
      · rcases inv.capOk (w.col i) with hEq | ⟨hGe, _, _, _⟩
        · have := (hw i).1; change w.row i < p.h at this; omega
        · unfold defStartG at hGe; omega
      · unfold defStartG at hVert; omega
    · rw [hci, hri] at hForb
      rcases hForb with ⟨hlt, _⟩ | hCap | ⟨hVert, _⟩
      · omega
      · rcases inv.capOk c with hEq | ⟨hGe, _, _, _⟩
        · omega
        · unfold defStartG at hGe; omega
      · unfold defStartG at hVert; omega
  · have hab : a ≠ b := (inv.gValid _ hMem).1
    rcases hCell i with ⟨hlt, _⟩ | ⟨hiC, _⟩
    · rw [hci, hri] at hlt; omega
    · rcases hCell j with ⟨hlt, _⟩ | ⟨hjC, _⟩
      · rw [hcj, hrj] at hlt; omega
      · rw [hci] at hiC; rw [hcj] at hjC; exact hab (hiC.trans hjC.symm)

private theorem playOddRep_len (p : OddRep) (c : Col) (x : Bool) (j : Col) :
    ((playOddRep p c x).cols j).len = if j = c then (p.cols j).len + 1 else (p.cols j).len := by
  have hpos := congrArg (fun q => (q.col j).top) (playOddRep_pos p c x)
  by_cases hj : j = c
  · subst hj
    simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top] at hpos ⊢
    omega
  · simp only [play, hj, ↓reduceIte, OddRep.pos_col, packedAxis_top] at hpos ⊢
    omega

private theorem playOddRep_white_mono (p : OddRep) (c : Col) (x : Bool)
    (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
    (hW : (p.pos.col j).read (r + 1) = .stone true) :
    ((playOddRep p c x).pos.col j).read (r + 1) = .stone true := by
  rw [← playOddRep_pos]
  by_cases hj : j = c
  · subst hj
    have hne : r + 1 ≠ (p.cols j).len + 1 := by omega
    simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top, hne]
    exact hW
  · simp only [play, hj, ↓reduceIte]; exact hW

private theorem maskFour_mono {m1 m2 : Col → Nat}
    (hSub : ∀ j r, (m1 j).testBit r = true → (m2 j).testBit r = true)
    (h1 : maskFour m1 = true) : maskFour m2 = true := by
  rw [maskFour_spec, hasFour_window] at h1 ⊢
  obtain ⟨w, hw⟩ := h1
  exact ⟨w, fun i => hSub _ _ (hw i)⟩

private theorem not_bwin_of_genPairInv (k : Nat) :
    ∀ p groups caps, holes p.pos = k → GenPairInv p groups caps → ¬ BWin false p.pos := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p groups caps hk inv hWin
    cases hWin with
    | terminal h4 _ => exact genPairInv_no_black_four inv h4
    | black _ c hFree hChild =>
      have hFreeLen : (p.cols c).len < p.h := by
        have := (oddFreeP_iff p c).mpr hFree; simp [oddFreeP, Nat.ble_eq] at this; omega
      have hNoB1 := genPairInv_no_black_four_after_move inv c hFree
      cases hChild with
      | terminal h4' _ => exact hNoB1 h4'
      | white _ reply =>
        let p1 := playOddRep p c false
        have hp1Pos : p1.pos = play p.pos c false := (playOddRep_pos p c false).symm
        have hp1H : p1.h = p.h := rfl
        have hp1Len (j : Col) : (p1.cols j).len = if j = c then (p.cols j).len + 1 else (p.cols j).len :=
          playOddRep_len p c false j
        by_cases hc0 : countInGroups groups c = 0
        · -- Case A: `c` is unpaired -> White replies directly above in column `c`!
          have hCrossC : crossKOf groups c = 0 := crossKOf_zero_of_count_zero hc0
          have hStC : defStartG p groups c = (p.cols c).len := by simp [defStartG, hCrossC]
          have hEvenC : (p.h - (p.cols c).len) % 2 = 0 := by
            have := inv.evenRem c; rwa [hStC] at this
          have hLen2Le : (p.cols c).len + 2 ≤ p.h := by omega
          have hFreeW : Free (play p.pos c false) c := by
            rw [← hp1Pos]; apply (oddFreeP_iff p1 c).mp
            simp only [oddFreeP, hp1Len c, hp1H, ↓reduceIte, Nat.ble_eq]; omega
          have hChild2 : BWin false (play (play p.pos c false) c true) := reply c hFreeW
          let p2 := playOddRep p1 c true
          have hp2Pos : p2.pos = play (play p.pos c false) c true := by
            rw [← playOddRep_pos, hp1Pos]
          have hp2H : p2.h = p.h := rfl
          rw [← hp2Pos] at hChild2
          have hp2Len (j : Col) : (p2.cols j).len = if j = c then (p.cols j).len + 2 else (p.cols j).len := by
            rw [playOddRep_len p1 c true j, hp1Len j]
            by_cases hj : j = c
            · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
            · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
          have hWMono (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
              (hW : (p.pos.col j).read (r + 1) = .stone true) :
              (p2.pos.col j).read (r + 1) = .stone true :=
            playOddRep_white_mono p1 c true j r (by rw [hp1Len j]; split <;> omega)
              (playOddRep_white_mono p c false j r hlt hW)
          have hNewW : (p2.pos.col c).read ((p.cols c).len + 1 + 1) = .stone true := by
            rw [hp2Pos]; simp [play, putAxis, OddRep.pos_col, packedAxis_top]
          by_cases hHitCap : (p.cols c).len + 1 = caps c
          · rcases inv.capOk c with hCapH | ⟨_, hCapLt, _, hCapM⟩
            · omega
            · have hW4 : Four p2.pos true :=
                white_four_of_maskFour_add inv.fit (by omega) (hHitCap ▸ hCapM) rfl hWMono hNewW
              exact bwin_not_of_white_four hW4 hChild2
          · have hNotInG : ∀ g ∈ groups, g.1 ≠ c ∧ g.2.1 ≠ c := by
              intro g hg
              exact ⟨fun e => by have := mem_countInGroups_pos hg (Or.inl e.symm); omega,
                fun e => by have := mem_countInGroups_pos hg (Or.inr e.symm); omega⟩
            have hInv2 : GenPairInv p2 groups caps := by
              refine ⟨?_, ?_, inv.cntLe, ?_, ?_, ?_⟩
              · intro j; rw [hp2Len j, hp2H]; split
                · rename_i hj; subst hj; exact hLen2Le
                · exact inv.fit j
              · intro g hg
                obtain ⟨h1, h2, h3, h4⟩ := inv.gValid g hg
                obtain ⟨hn1, hn2⟩ := hNotInG g hg
                exact ⟨h1, h2, by rw [hp2Len g.1, hp2H, ite_eq_right hn1]; exact h3,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_right hn2]; exact h4⟩
              · intro j
                have hSt2 : defStartG p2 groups j = if j = c then defStartG p groups j + 2 else defStartG p groups j := by
                  simp only [defStartG, hp2Len j]; split <;> omega
                rw [hSt2, hp2H]; split
                · rename_i hj; subst hj; rw [hStC]; omega
                · exact inv.evenRem j
              · intro j
                have hWSub : ∀ col r, (oddRepWhiteMask p col).testBit r = true →
                    (oddRepWhiteMask p2 col).testBit r = true := by
                  intro col r hr
                  obtain ⟨hlt, hw⟩ := (oddRepWhiteMask_bit p col r).mp hr
                  exact (oddRepWhiteMask_bit p2 col r).mpr
                    ⟨by rw [hp2Len col]; split <;> omega, hWMono col r hlt hw⟩
                rw [hp2H]
                rcases inv.capOk j with hEq | ⟨hGe, hLt, hPar, hM⟩
                · exact Or.inl hEq
                · right
                  have hM2 : maskFour (addBit (oddRepWhiteMask p2) j (caps j)) = true :=
                    maskFour_mono (fun col r hr => by
                      rcases (addBit_bit _ _ _ _ _).mp hr with h1 | h2
                      · exact (addBit_bit _ _ _ _ _).mpr (Or.inl (hWSub col r h1))
                      · exact (addBit_bit _ _ _ _ _).mpr (Or.inr h2)) hM
                  by_cases hj : j = c
                  · subst hj
                    have hSt2 : defStartG p2 groups j = (p.cols j).len + 2 := by
                      simp [defStartG, hp2Len j, hCrossC]
                    rw [hStC] at hGe hPar
                    rw [hSt2]
                    exact ⟨by omega, hLt, by omega, hM2⟩
                  · have hSt2 : defStartG p2 groups j = defStartG p groups j := by
                      simp [defStartG, hp2Len j, hj]
                    rw [hSt2]; exact ⟨hGe, hLt, hPar, hM2⟩
              · intro w hw
                rcases inv.killed w hw with ⟨i, hForb⟩ | ⟨a, b, gk, d, hMem, hdk, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
                · left; refine ⟨i, ?_⟩
                  rcases hForb with ⟨hlt, hW⟩ | hCap | ⟨hVert, hPar⟩
                  · left; exact ⟨by rw [hp2Len _]; split <;> omega, hWMono _ _ hlt hW⟩
                  · right; left; exact hCap
                  · by_cases hci : w.col i = c
                    · rw [hci] at hVert hPar ⊢
                      rw [hStC] at hVert hPar
                      by_cases hEq1 : w.row i = (p.cols c).len + 1
                      · left; exact ⟨by rw [hp2Len c]; simp; omega, hEq1 ▸ hNewW⟩
                      · right; right
                        have hSt2 : defStartG p2 groups c = (p.cols c).len + 2 := by
                          simp [defStartG, hp2Len c, hCrossC]
                        rw [hSt2]; omega
                    · right; right
                      have hSt2 : defStartG p2 groups (w.col i) = defStartG p groups (w.col i) := by
                        simp [defStartG, hp2Len _, hci]
                      rw [hSt2]; exact ⟨hVert, hPar⟩
                · right
                  obtain ⟨hn1, hn2⟩ := hNotInG (a, b, gk) hMem
                  exact ⟨a, b, gk, d, hMem, hdk,
                    ⟨i, hci, by rw [hp2Len a, ite_eq_right hn1]; exact hri⟩,
                    ⟨j, hcj, by rw [hp2Len b, ite_eq_right hn2]; exact hrj⟩⟩
            have hDec1 := holes_play hFree false
            have hDec2 := holes_play hFreeW true
            exact ih _ (by rw [hp2Pos]; omega) p2 groups caps rfl hInv2 hChild2
        · -- Case B: `c` is in a unique cross-pair group with partner `d` -> White replies in `d`!
          have hc1 : countInGroups groups c = 1 := by have := inv.cntLe c; omega
          obtain ⟨d, hdc, hCntD, hCrossCD, hCrossCpos, hNeS, hCntS, hCrossS, hSubS, hMemS⟩ :=
            group_step_props (fun g hg => ⟨(inv.gValid g hg).1, (inv.gValid g hg).2.1⟩) inv.cntLe hc1
          have hdFit : (p.cols d).len + crossKOf groups d ≤ p.h := by
            obtain ⟨g, hg, hdG⟩ := exists_group_of_count_pos (by omega : 1 ≤ countInGroups groups d)
            rw [crossKOf_of_mem inv.cntLe hg hdG]
            rcases hdG with rfl | rfl
            · exact (inv.gValid g hg).2.2.1
            · exact (inv.gValid g hg).2.2.2
          have hFreeW : Free (play p.pos c false) d := by
            rw [← hp1Pos]; apply (oddFreeP_iff p1 d).mp
            simp only [oddFreeP, hp1Len d, hp1H, ite_eq_right hdc, Nat.ble_eq]; omega
          have hChild2 : BWin false (play (play p.pos c false) d true) := reply d hFreeW
          let p2 := playOddRep p1 d true
          let groups2 := stepGroup groups c
          have hp2Pos : p2.pos = play (play p.pos c false) d true := by
            rw [← playOddRep_pos, hp1Pos]
          have hp2H : p2.h = p.h := rfl
          rw [← hp2Pos] at hChild2
          have hp2Len (j : Col) : (p2.cols j).len =
              if j = c ∨ j = d then (p.cols j).len + 1 else (p.cols j).len := by
            rw [playOddRep_len p1 d true j, hp1Len j]
            by_cases hjd : j = d
            · rw [ite_eq_left hjd, ite_eq_right (by rwa [hjd]), ite_eq_left (Or.inr hjd)]
            · rw [ite_eq_right hjd]
              by_cases hjc : j = c
              · rw [ite_eq_left hjc, ite_eq_left (Or.inl hjc)]
              · rw [ite_eq_right hjc, ite_eq_right (by rintro (h | h); exact hjc h; exact hjd h)]
          have hStEq (j : Col) : defStartG p2 groups2 j = defStartG p groups j := by
            unfold defStartG
            rw [hp2Len j, hCrossS j]
            by_cases h : j = c ∨ j = d
            · rw [ite_eq_left h, ite_eq_left h]
              rcases h with rfl | rfl <;> omega
            · rw [ite_eq_right h, ite_eq_right h]
          have hWMono (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
              (hW : (p.pos.col j).read (r + 1) = .stone true) :
              (p2.pos.col j).read (r + 1) = .stone true :=
            playOddRep_white_mono p1 d true j r (by rw [hp1Len j]; split <;> omega)
              (playOddRep_white_mono p c false j r hlt hW)
          have hNewW : (p2.pos.col d).read ((p.cols d).len + 1) = .stone true := by
            rw [hp2Pos]
            simp [play, hdc, putAxis, OddRep.pos_col, packedAxis_top]
          have hInv2 : GenPairInv p2 groups2 caps := by
            refine ⟨?_, ?_, hCntS, ?_, ?_, ?_⟩
            · intro j; rw [hp2Len j, hp2H]; split
              · rename_i h; rcases h with rfl | rfl <;> omega
              · exact inv.fit j
            · intro g hg
              obtain ⟨hNeG, hGe1⟩ := hNeS g hg
              obtain ⟨g0, hg0, h1, h2, h3⟩ := hSubS g hg
              obtain ⟨_, _, hFit1, hFit2⟩ := inv.gValid g0 hg0
              by_cases hPair : (g.1 = c ∧ g.2.1 = d) ∨ (g.1 = d ∧ g.2.1 = c)
              · rw [ite_eq_left hPair] at h3
                have h1In : g.1 = c ∨ g.1 = d := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                have h2In : g.2.1 = c ∨ g.2.1 = d := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
                exact ⟨hNeG, hGe1,
                  by rw [hp2Len g.1, hp2H, ite_eq_left h1In, h1]; omega,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_left h2In, h2]; omega⟩
              · rw [ite_eq_right hPair] at h3
                obtain ⟨h1c, h1d, h2c, h2d, hkEq⟩ := h3
                have h1Not : ¬ (g.1 = c ∨ g.1 = d) := by rintro (h | h); exact h1c h; exact h1d h
                have h2Not : ¬ (g.2.1 = c ∨ g.2.1 = d) := by rintro (h | h); exact h2c h; exact h2d h
                exact ⟨hNeG, hGe1,
                  by rw [hp2Len g.1, hp2H, ite_eq_right h1Not, h1, hkEq]; exact hFit1,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_right h2Not, h2, hkEq]; exact hFit2⟩
            · intro j; rw [hStEq j, hp2H]; exact inv.evenRem j
            · intro j
              rw [hStEq j, hp2H]
              have hWSub : ∀ col r, (oddRepWhiteMask p col).testBit r = true →
                  (oddRepWhiteMask p2 col).testBit r = true := by
                intro col r hr
                obtain ⟨hlt, hw⟩ := (oddRepWhiteMask_bit p col r).mp hr
                exact (oddRepWhiteMask_bit p2 col r).mpr
                  ⟨by rw [hp2Len col]; split <;> omega, hWMono col r hlt hw⟩
              rcases inv.capOk j with hEq | ⟨hGe, hLt, hPar, hM⟩
              · exact Or.inl hEq
              · exact Or.inr ⟨hGe, hLt, hPar, maskFour_mono (fun col r hr => by
                  rcases (addBit_bit _ _ _ _ _).mp hr with h1 | h2
                  · exact (addBit_bit _ _ _ _ _).mpr (Or.inl (hWSub col r h1))
                  · exact (addBit_bit _ _ _ _ _).mpr (Or.inr h2)) hM⟩
            · intro w hw
              rcases inv.killed w hw with ⟨i, hForb⟩ | ⟨a, b, gk, m, hMem, hmk, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
              · left; refine ⟨i, ?_⟩
                rcases hForb with ⟨hlt, hW⟩ | hCap | hVert
                · left; exact ⟨by rw [hp2Len _]; split <;> omega, hWMono _ _ hlt hW⟩
                · right; left; exact hCap
                · right; right; rw [hStEq _]; exact hVert
              · rcases hMemS a b gk m hMem hmk with ⟨hPair, rfl⟩ | ⟨k', hMem', hCond⟩
                · left
                  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨j, Or.inl ⟨by rw [hcj, hp2Len b, ite_eq_left (Or.inr rfl)]; omega,
                      by rw [hcj, hrj, Nat.add_zero]; exact hNewW⟩⟩
                  · exact ⟨i, Or.inl ⟨by rw [hci, hp2Len a, ite_eq_left (Or.inr rfl)]; omega,
                      by rw [hci, hri, Nat.add_zero]; exact hNewW⟩⟩
                · right
                  by_cases hPair : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
                  · rw [ite_eq_left hPair] at hCond
                    have haCD : a = c ∨ a = d := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                    have hbCD : b = c ∨ b = d := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
                    exact ⟨a, b, k', m - 1, hMem', hCond.2,
                      ⟨i, hci, by rw [hp2Len a, ite_eq_left haCD]; omega⟩,
                      ⟨j, hcj, by rw [hp2Len b, ite_eq_left hbCD]; omega⟩⟩
                  · rw [ite_eq_right hPair] at hCond
                    obtain ⟨hac, had, hbc, hbd, hmk'⟩ := hCond
                    have haNot : ¬ (a = c ∨ a = d) := by rintro (h | h); exact hac h; exact had h
                    have hbNot : ¬ (b = c ∨ b = d) := by rintro (h | h); exact hbc h; exact hbd h
                    exact ⟨a, b, k', m, hMem', hmk',
                      ⟨i, hci, by rw [hp2Len a, ite_eq_right haNot]; exact hri⟩,
                      ⟨j, hcj, by rw [hp2Len b, ite_eq_right hbNot]; exact hrj⟩⟩
          have hDec1 := holes_play hFree false
          have hDec2 := holes_play hFreeW true
          exact ih _ (by rw [hp2Pos]; omega) p2 groups2 caps rfl hInv2 hChild2

/-- Exact Soundness of `genPairDefenseCheck`: if the decidable checker returns `true`,
    Black has NO forced win at `p.pos` (`¬ BWin false p.pos`). -/
theorem genPairDefenseCheck_sound {p : OddRep} {groups : List (Col × Col × Nat)}
    (hok : genPairDefenseCheck p groups = true) : ¬ BWin false p.pos := by
  unfold genPairDefenseCheck at hok
  simp only [six_eta] at hok
  simp only [Bool.and_eq_true, allCols_iff, List.all_eq_true, Nat.ble_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨hFit, hGValid⟩, hCntEven⟩, hWinAll⟩ := hok
  let caps := defWCapCol p (oddRepWhiteMask p) groups
  let forb := defForbiddenMask p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h) groups caps
  let allow := defAllowCol p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h) (lowBits p.h) groups caps
  apply not_bwin_of_genPairInv (holes p.pos) p groups caps rfl
  refine ⟨hFit, ?_, fun c => (hCntEven c).1, fun c => (hCntEven c).2, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hGValid g hg
    exact ⟨bne_iff_ne.mp h1, h2, h3, h4⟩
  · intro c
    exact findWCapAux_spec p.h (oddRepWhiteMask p) c (defStartG p groups c) p.h
      (defStartG p groups c + 1) (Nat.le_refl _) (by omega)
  · intro w hw
    by_cases hForbEx : ∃ i : Fin 4, (forb (w.col i)).testBit (w.row i) = true
    · left
      obtain ⟨i, hi⟩ := hForbEx
      refine ⟨i, ?_⟩
      simp only [forb, defForbiddenMask, Nat.testBit_or, Nat.testBit_and, bandBits_bit,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with (hW | ⟨hCap, _⟩) | ⟨⟨hSt, _⟩, hPar⟩
      · exact Or.inl ((oddRepWhiteMask_bit p (w.col i) (w.row i)).mp hW)
      · exact Or.inr (Or.inl hCap)
      · right; right
        by_cases hEv : defStartG p groups (w.col i) % 2 = 0
        · simp only [hEv, beq_self_eq_true, ↓reduceIte, oddBits_bit, decide_eq_true_eq] at hPar
          exact ⟨hSt, by omega⟩
        · have hEvF : (defStartG p groups (w.col i) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hEv
          simp only [hEvF, Bool.false_eq_true, ↓reduceIte, evenBits_bit, decide_eq_true_eq] at hPar
          exact ⟨hSt, by omega⟩
    · -- No cell of `w` is in `forb`, so every cell of `w` is in `allow`!
      have hAllowAll : ∀ i : Fin 4, (allow (w.col i)).testBit (w.row i) = true := by
        intro i
        have hNotF : (forb (w.col i)).testBit (w.row i) = false :=
          Bool.eq_false_iff.mpr fun h => hForbEx ⟨i, h⟩
        simp only [allow, defAllowCol, lowBits, Nat.testBit_xor, Nat.testBit_and,
          Nat.testBit_two_pow_sub_one, hw i, decide_true]
        change (true ^^ ((forb (w.col i)).testBit (w.row i) && true)) = true
        rw [hNotF]; rfl
      have hMAllow : maskFour allow = true := by
        rw [maskFour_spec, hasFour_window]; exact ⟨w, hAllowAll⟩
      have hWinCheck : (Encoding.lines.xs.all fun a =>
          let lm := lineMaskP allow a
          if lm = 0 then true
          else (List.range p.h).all fun baseY =>
            if lm.testBit baseY then groups.any (windowHitsGroup p a baseY) else true) = true := by
        change (if (!maskFour allow) = true then true else _) = true at hWinAll
        simp only [hMAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWinAll
        exact hWinAll
      obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
      have hBaseLt : baseY < p.h := by
        obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have := hw i0
        simpa only [Encoding.win_row, hi0, Nat.add_zero] using this
      have hLM : (lineMaskP allow a).testBit baseY = true := by
        rw [lineMaskP_bit, List.all_eq_true]
        intro i _
        simpa only [Encoding.win_col, Encoding.win_row] using hAllowAll i
      have hLMNe : lineMaskP allow a ≠ 0 := by
        intro h0; rw [testBit_zero_of_eq_zero _ h0] at hLM; cases hLM
      have hA := (List.all_eq_true.mp hWinCheck) a (Encoding.lines.mem a)
      dsimp only at hA
      rw [ite_eq_right hLMNe] at hA
      have hHit := (List.all_eq_true.mp hA) baseY (List.mem_range.mpr hBaseLt)
      rw [ite_eq_left hLM] at hHit
      right
      obtain ⟨⟨ca, cb, gk⟩, hMem, hHitG⟩ := List.any_eq_true.mp hHit
      unfold windowHitsGroup at hHitG
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hHitG
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hi
      obtain ⟨⟨hci, hri1, hri2⟩, j, _, hcj, hrj1, hrjEq⟩ := hi
      let d := baseY + a.dy i - (p.cols ca).len
      refine ⟨ca, cb, gk, d, hMem, by omega,
        ⟨i, by simpa only [Encoding.win_col] using hci,
          by simp only [Encoding.win_row]; omega⟩,
        ⟨j, by simpa only [Encoding.win_col] using hcj,
          by simp only [Encoding.win_row]; omega⟩⟩

/-- Edge in a finite fixed-height White-defense graph (for refuting `BWin`). -/
structure DefenseEdge where
  move : Col
  dst : Nat
  mirrored : Bool := false

/-- Compact 2-ply BTM reply: for Black move `bMove`, White replies `wMove` and either
    wins immediately (`whiteFour`), draws (`draw`), hits `genPairDefense`, or jumps to a BTM node! -/
inductive DefenseReply2 where
  | whiteFour (bMove wMove : Col)
  | draw (bMove wMove : Col)
  | genPairDefense (bMove wMove : Col) (groups : List (Col × Col × Nat))
  | step (bMove wMove : Col) (dst : Nat) (mirrored : Bool)

def DefenseReply2.bMove : DefenseReply2 → Col
  | .whiteFour b _ => b
  | .draw b _ => b
  | .genPairDefense b _ _ => b
  | .step b _ _ _ => b

inductive DefensePayload where
  | whiteFour
  | draw
  | genPairDefense (groups : List (Col × Col × Nat))
  | whiteMove (move : Col) (dst : Nat) (mirrored : Bool)
  | blackAll (edges : List DefenseEdge)
  | blackAll2 (replies : List DefenseReply2)

structure DefenseNode where
  rep : OddRep
  whiteTurn : Bool
  payload : DefensePayload

structure FiniteDefenseFile where
  n : Nat
  nodes : RowTree DefenseNode n

def FiniteDefenseFile.checkEdge (f : FiniteDefenseFile) (n : DefenseNode)
    (c : Col) (dst : Nat) (mir : Bool) : Bool :=
  (f.nodes.lookup dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) &&
    sameOddRepP (playOddRep n.rep c n.whiteTurn) (orientOddRep d.rep mir)

def FiniteDefenseFile.checkReply2 (f : FiniteDefenseFile) (rep : OddRep) : DefenseReply2 → Bool
  | .whiteFour b w =>
    let q1 := playOddRep rep b false
    !oddRepFour q1 false && oddFreeP q1 w && oddRepFour (playOddRep q1 w true) true
  | .draw b w =>
    let q1 := playOddRep rep b false
    let q2 := playOddRep q1 w true
    !oddRepFour q1 false && oddFreeP q1 w && !oddRepFour q2 false && !oddAnyFreeP q2
  | .genPairDefense b w groups =>
    let q1 := playOddRep rep b false
    let q2 := playOddRep q1 w true
    !oddRepFour q1 false && oddFreeP q1 w && genPairDefenseCheck q2 groups
  | .step b w dst mir =>
    let q1 := playOddRep rep b false
    let q2 := playOddRep q1 w true
    !oddRepFour q1 false && oddFreeP q1 w &&
    (f.nodes.lookup dst).any fun d =>
      !d.whiteTurn && sameOddRepP q2 (orientOddRep d.rep mir)

def FiniteDefenseFile.checkPayload (f : FiniteDefenseFile) (n : DefenseNode) : DefensePayload → Bool
  | .whiteFour =>
    oddRepFour n.rep true
  | .draw =>
    !oddRepFour n.rep false && !oddAnyFreeP n.rep
  | .genPairDefense groups =>
    !n.whiteTurn && genPairDefenseCheck n.rep groups
  | .whiteMove c dst mir =>
    n.whiteTurn && !oddRepFour n.rep false && oddFreeP n.rep c && f.checkEdge n c dst mir
  | .blackAll edges =>
    !n.whiteTurn && !oddRepFour n.rep false &&
    allCols fun c =>
      if oddFreeP n.rep c then
        edges.any fun e => (e.move == c) && f.checkEdge n c e.dst e.mirrored
      else true
  | .blackAll2 replies =>
    !n.whiteTurn && !oddRepFour n.rep false &&
    allCols fun c =>
      if oddFreeP n.rep c then
        replies.any fun r => (r.bMove == c) && f.checkReply2 n.rep r
      else true

def FiniteDefenseFile.checkNode (f : FiniteDefenseFile) (n : DefenseNode) : Bool :=
  f.checkPayload n n.payload

def FiniteDefenseFile.checkRow (f : FiniteDefenseFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNode

def FiniteDefenseFile.checkBlock (f : FiniteDefenseFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def FiniteDefenseFile.check (f : FiniteDefenseFile) : Bool :=
  f.checkBlock 0 f.n

def FiniteDefenseFile.BlocksOK (f : FiniteDefenseFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlock first count = true ∧ f.BlocksOK (first + count) rest

theorem FiniteDefenseFile.block_checked {f : FiniteDefenseFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first + count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo, hi⟩)

theorem FiniteDefenseFile.checkOfBlocks {f : FiniteDefenseFile} (lengths : List Nat)
    (total : f.n ≤ lengths.sum) (parts : f.BlocksOK 0 lengths) :
    f.check = true := by
  have rows {first ns} (blocks : f.BlocksOK first ns) {i} (lo : first ≤ i) (hi : i < first + ns.sum) :
      f.checkRow i = true := by
    induction ns generalizing first with
    | nil => simp at hi; omega
    | cons m ms ih =>
      by_cases here : i < first + m
      · exact block_checked _ _ blocks.1 lo here
      · simp only [List.sum_cons] at hi
        exact ih blocks.2 (by omega) (by omega)
  apply List.all_eq_true.mpr
  intro i mem
  have limits := List.mem_range'_1.mp mem
  exact rows parts (by omega) (by omega)

private theorem FiniteDefenseFile.row_pass {f : FiniteDefenseFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) : f.checkNode n = true := by
  have hi := RowTree.lookup_lt row
  have h := block_checked 0 f.n ok (i := i) (Nat.zero_le i) (by omega)
  simpa only [checkRow, row, Option.any_some] using h

private theorem oriented_holes_def (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let f (c : Col) := p.h + 1 - (p.col c).top
    change f 5 + f 4 + f 3 + f 2 + f 1 + f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    omega

private theorem oriented_bwin_def (t : Bool) (p : Pos) (mir : Bool) :
    BWin t (oriented p mir) ↔ BWin t p := by
  cases mir
  · exact Iff.rfl
  · exact mirror_bwin t p

/-- Main Finite White-Defense Soundness Theorem (reusable for `H = 1, 3, 5` refutations):
    Every node `n` in a checked `FiniteDefenseFile` certifies `¬ BWin n.whiteTurn n.rep.pos`. -/
theorem FiniteDefenseFile.sound {f : FiniteDefenseFile} (ok : f.check = true) :
    ∀ {i : Nat} {n : DefenseNode}, f.nodes.lookup i = some n → ¬ BWin n.whiteTurn n.rep.pos := by
  suffices aux : ∀ k i n, f.nodes.lookup i = some n → holes n.rep.pos = k →
      ¬ BWin n.whiteTurn n.rep.pos from
    fun {i} {n} row => aux _ i n row rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i n row hk hWin
    have payload : f.checkPayload n n.payload = true := row_pass ok row
    cases kind : n.payload with
    | whiteFour =>
      simp only [kind, checkPayload] at payload
      exact bwin_not_of_white_four ((oddRepFour_spec _ _).mp payload) hWin
    | draw =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨hNoB, hNoFree⟩ := payload
      apply bwin_not_full_no_black_four _ _ hWin
      · intro h4; have := (oddRepFour_spec _ _).mpr h4; rw [this] at hNoB; cases hNoB
      · intro c hc; have := (oddAnyFreeP_iff _).mpr ⟨c, hc⟩; rw [this] at hNoFree; cases hNoFree
    | genPairDefense groups =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨hTurn, hCheck⟩ := payload
      rw [hTurn] at hWin
      exact genPairDefenseCheck_sound hCheck hWin
    | whiteMove c dst mir =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨hTurn, hNoB⟩, hFree⟩, hEdge⟩ := payload
      obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
      obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
      rw [hTurn] at hWin
      cases hWin with
      | terminal black _ =>
        have := (oddRepFour_spec _ _).mpr black; rw [this] at hNoB; cases hNoB
      | white _ reply =>
        have hFreePos : Free n.rep.pos c := (oddFreeP_iff _ _).mp hFree
        have hChildWin : BWin false (play n.rep.pos c true) := reply c hFreePos
        have hPlayEq : play n.rep.pos c true = oriented d.rep.pos mir := by
          rw [playOddRep_pos, ← hTurn]
          exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep mir)
        rw [hPlayEq] at hChildWin
        have hDstWin : BWin d.whiteTurn d.rep.pos := by
          have hT : d.whiteTurn = false := by
            have := beq_iff_eq.mp hDTurn; rw [hTurn] at this; exact this
          rw [hT]
          exact (oriented_bwin_def false d.rep.pos mir).mp hChildWin
        have hDec := holes_play hFreePos true
        have hSmall : holes d.rep.pos < k := by
          rw [← oriented_holes_def d.rep.pos mir, ← hPlayEq]; omega
        exact ih _ hSmall dst d hDst rfl hDstWin
    | blackAll edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at payload
      obtain ⟨⟨hTurn, hNoB⟩, hAll⟩ := payload
      rw [hTurn] at hWin
      cases hWin with
      | terminal black _ =>
        have := (oddRepFour_spec _ _).mpr black; rw [this] at hNoB; cases hNoB
      | black _ c hFreePos hChildWin =>
        have hFreeB : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr hFreePos
        have hcOk := hAll c
        simp only [hFreeB, ↓reduceIte] at hcOk
        obtain ⟨e, _, hEM⟩ := List.any_eq_true.mp hcOk
        obtain ⟨_, hEdge⟩ := Bool.and_eq_true_iff.mp hEM
        obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
        obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
        have hPlayEq : play n.rep.pos c false = oriented d.rep.pos e.mirrored := by
          rw [playOddRep_pos, ← hTurn]
          exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep e.mirrored)
        rw [hPlayEq] at hChildWin
        have hDstWin : BWin d.whiteTurn d.rep.pos := by
          have hT : d.whiteTurn = true := by
            have := beq_iff_eq.mp hDTurn; rw [hTurn] at this; exact this
          rw [hT]
          exact (oriented_bwin_def true d.rep.pos e.mirrored).mp hChildWin
        have hDec := holes_play hFreePos false
        have hSmall : holes d.rep.pos < k := by
          rw [← oriented_holes_def d.rep.pos e.mirrored, ← hPlayEq]; omega
        exact ih _ hSmall e.dst d hDst rfl hDstWin
    | blackAll2 replies =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true', allCols_iff] at payload
      obtain ⟨⟨hTurn, hNoB⟩, hAll⟩ := payload
      rw [hTurn] at hWin
      cases hWin with
      | terminal black _ =>
        have := (oddRepFour_spec _ _).mpr black; rw [this] at hNoB; cases hNoB
      | black _ c hFreePos hChildWin =>
        have hFreeB : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr hFreePos
        have hcOk := hAll c
        simp only [hFreeB, ↓reduceIte] at hcOk
        obtain ⟨r, _, hRM⟩ := List.any_eq_true.mp hcOk
        obtain ⟨hBmv, hRep⟩ := Bool.and_eq_true_iff.mp hRM
        have hBmvEq : r.bMove = c := beq_iff_eq.mp hBmv
        cases r with
        | whiteFour b w =>
          dsimp only [DefenseReply2.bMove] at hBmvEq; subst hBmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoB1, hFreeW⟩, hW4⟩ := hRep
          cases hChildWin with
          | terminal black1 _ =>
            rw [playOddRep_pos] at black1
            have := (oddRepFour_spec _ _).mpr black1; rw [this] at hNoB1; cases hNoB1
          | white _ wReply =>
            have hFreeWPos : Free (play n.rep.pos b false) w := by
              rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeW
            have hW4Pos : Four (play (play n.rep.pos b false) w true) true := by
              rw [playOddRep_pos, playOddRep_pos]; exact (oddRepFour_spec _ _).mp hW4
            exact bwin_not_of_white_four hW4Pos (wReply w hFreeWPos)
        | draw b w =>
          dsimp only [DefenseReply2.bMove] at hBmvEq; subst hBmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨⟨hNoB1, hFreeW⟩, hNoB2⟩, hNoFree2⟩ := hRep
          cases hChildWin with
          | terminal black1 _ =>
            rw [playOddRep_pos] at black1
            have := (oddRepFour_spec _ _).mpr black1; rw [this] at hNoB1; cases hNoB1
          | white _ wReply =>
            have hFreeWPos : Free (play n.rep.pos b false) w := by
              rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeW
            have hWin2 := wReply w hFreeWPos
            rw [playOddRep_pos, playOddRep_pos] at hWin2
            apply bwin_not_full_no_black_four _ _ hWin2
            · intro h4; have := (oddRepFour_spec _ _).mpr h4; rw [this] at hNoB2; cases hNoB2
            · intro j hj; have := (oddAnyFreeP_iff _).mpr ⟨j, hj⟩; rw [this] at hNoFree2; cases hNoFree2
        | genPairDefense b w groups =>
          dsimp only [DefenseReply2.bMove] at hBmvEq; subst hBmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoB1, hFreeW⟩, hGP⟩ := hRep
          cases hChildWin with
          | terminal black1 _ =>
            rw [playOddRep_pos] at black1
            have := (oddRepFour_spec _ _).mpr black1; rw [this] at hNoB1; cases hNoB1
          | white _ wReply =>
            have hFreeWPos : Free (play n.rep.pos b false) w := by
              rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeW
            have hWin2 := wReply w hFreeWPos
            rw [playOddRep_pos, playOddRep_pos] at hWin2
            exact genPairDefenseCheck_sound hGP hWin2
        | step b w dst mir =>
          dsimp only [DefenseReply2.bMove] at hBmvEq; subst hBmvEq
          simp only [checkReply2, Bool.and_eq_true, Bool.not_eq_true'] at hRep
          obtain ⟨⟨hNoB1, hFreeW⟩, hEdge⟩ := hRep
          obtain ⟨d, hDst, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
          obtain ⟨hDTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
          have hDTurnF : d.whiteTurn = false := by cases h : d.whiteTurn <;> simp [h] at hDTurn ⊢
          cases hChildWin with
          | terminal black1 _ =>
            rw [playOddRep_pos] at black1
            have := (oddRepFour_spec _ _).mpr black1; rw [this] at hNoB1; cases hNoB1
          | white _ wReply =>
            have hFreeWPos : Free (play n.rep.pos b false) w := by
              rw [playOddRep_pos]; exact (oddFreeP_iff _ _).mp hFreeW
            have hWin2 : BWin false (play (play n.rep.pos b false) w true) := wReply w hFreeWPos
            have hPlayEq : play (play n.rep.pos b false) w true = oriented d.rep.pos mir := by
              rw [playOddRep_pos, playOddRep_pos]
              exact (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos d.rep mir)
            rw [hPlayEq] at hWin2
            have hDstWin : BWin d.whiteTurn d.rep.pos := by
              rw [hDTurnF]; exact (oriented_bwin_def false d.rep.pos mir).mp hWin2
            have hDec1 := holes_play hFreePos false
            have hDec2 := holes_play hFreeWPos true
            have hSmall : holes d.rep.pos < k := by
              rw [← oriented_holes_def d.rep.pos mir, ← hPlayEq]; omega
            exact ih _ hSmall dst d hDst rfl hDstWin

-- Small `decide +kernel` sanity pilots for `FiniteDefenseFile` (1-ply + `genPairDefense` + `blackAll2`)
namespace DefensePilot

-- Height 1 with cols 0,1,2,3,4 filled (`W, B, W, B, W`) and col 5 empty: Black's only move draws!
private def nearDraw1 : OddRep :=
  ⟨1, six ⟨1, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def draw1 : OddRep :=
  ⟨1, six ⟨1, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩⟩

private def defFile : FiniteDefenseFile :=
  ⟨2,
    .fork
      (.single ⟨nearDraw1, false, .blackAll [⟨5, 1, false⟩]⟩)
      (.single ⟨draw1, true, .draw⟩)⟩

private theorem defFile_checked : defFile.check = true := by decide +kernel

theorem pilot_not_bwin : ¬ BWin false nearDraw1.pos :=
  defFile.sound defFile_checked (i := 0) rfl

-- Height 3 empty board certified in 1 node by `genPairDefense [(0, 1, 3), (2, 3, 3), (4, 5, 3)]`!
private def defFileGenPair : FiniteDefenseFile :=
  ⟨1, .single ⟨emptyOddRep 3, false, .genPairDefense [(0, 1, 3), (2, 3, 3), (4, 5, 3)]⟩⟩

private theorem defFileGenPair_checked : defFileGenPair.check = true := by decide +kernel

theorem pilot_genPair_empty3 : ¬ BWin false (emptyPos 3) := by
  rw [← emptyOddRep_pos 3]
  exact defFileGenPair.sound defFileGenPair_checked (i := 0) rfl

end DefensePilot

end C4W6OddWin

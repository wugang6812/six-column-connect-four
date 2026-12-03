import GapTransport
import MoveTransferBPrime
import GlobalStretch
import TheoremSWComplete
import SpecSanity

namespace PairLeaf180.AllEven

open SW

/-- Bottom-up SW colours. Index zero in the list is physical row one. -/
def colAxis (xs : List Bool) : SW.Axis :=
  ⟨xs.length + 1, fun r => match r with
    | 0 => .floor
    | y + 1 => if hy : y < xs.length then .stone (xs[y]'hy) else .air⟩

theorem colAxis_stack (xs : List Bool) : Stack (colAxis xs) := by
  refine ⟨Nat.zero_lt_succ _, rfl, ?_, ?_⟩
  · intro r pos below
    cases r with
    | zero => omega
    | succ y =>
      change y + 1 < xs.length + 1 at below
      exact ⟨xs[y]'(by omega), dite_eq_left (by omega)⟩
  · intro r above
    change xs.length + 1 ≤ r at above
    cases r with
    | zero => omega
    | succ y => exact dite_eq_right (by omega)

private theorem colAxis_nil : colAxis [] = emptyAxis := by
  refine Axis.ext rfl (funext fun r => ?_)
  cases r <;> simp [colAxis, emptyAxis]

theorem put_colAxis (xs : List Bool) (x : Bool) :
    putAxis (colAxis xs) x = colAxis (xs ++ [x]) := by
  refine Axis.ext (by simp [putAxis, colAxis]) (funext fun r => ?_)
  cases r with
  | zero => simp [putAxis, colAxis]
  | succ y =>
    by_cases before : y < xs.length
    · have ne : y ≠ xs.length := by omega
      simp [putAxis, colAxis, before, ne, Nat.lt_succ_of_lt before, List.getElem_append_left]
    · by_cases eq : y = xs.length
      · subst y
        simp [putAxis, colAxis, List.getElem_append_right]
      · have after : ¬ y < xs.length + 1 := by omega
        simp [putAxis, colAxis, before, eq, after]

/-- The stones in column `c` after Black plays `b` and White replies in `w`. -/
def openingCols (b w c : Col) : List Bool :=
  (if c = b then [false] else []) ++ (if c = w then [true] else [])

def openingPos (h : Nat) (b w : Col) : Pos :=
  ⟨h, fun c => colAxis (openingCols b w c)⟩

def root14 (h : Nat) : SW.Pos := openingPos h 0 3
def root22 (h : Nat) : SW.Pos := openingPos h 1 1
def root34 (h : Nat) : SW.Pos := openingPos h 2 3

theorem play_opening (h : Nat) (b w : Col) :
    play (play (emptyPos h) b false) w true = openingPos h b w := by
  refine Pos.ext rfl (funext fun c => ?_)
  dsimp only [play, emptyPos, openingPos, openingCols]
  (repeat' split) <;> first | contradiction | simp [← colAxis_nil, put_colAxis]

private theorem first_no_four (h : Nat) (b : Col) (x : Bool) :
    ¬ Four (play (emptyPos h) b false) x := by
  rintro ⟨cs, off, base, pat, pos, cells⟩
  have atStone (i : Slot) : cs i = b ∧ base + off i = 1 := by
    have stone := (cells i).2
    have positive : base + off i ≠ 0 := by omega
    by_cases col : cs i = b <;> by_cases row : base + off i = 1 <;>
      simp only [play, emptyPos, putAxis, emptyAxis, col, row, positive, ↓reduceIte] at stone ⊢ <;>
      first | trivial | contradiction
  obtain ⟨c₀, _⟩ := atStone 0
  obtain ⟨c₃, r₃⟩ := atStone 3
  rcases pat with ⟨_, dy⟩ | ⟨cols, _⟩
  · rw [dy 3] at r₃
    change base + 3 = 1 at r₃
    omega
  · have step := cols 3
    rw [c₀, c₃] at step
    change b.val = b.val + 3 at step
    omega

private theorem winning_reply {h : Nat} (hh : 2 ≤ h) (b w : Col)
    (win : WWin false (openingPos h b w)) : WWin true (play (emptyPos h) b false) := by
  have free : Free (play (emptyPos h) b false) w := by
    by_cases eq : w = b <;> simp [Free, play, emptyPos, emptyAxis, putAxis, eq] <;> omega
  have live : Live (play (emptyPos h) b false) :=
    ⟨first_no_four h b false, first_no_four h b true, w, free⟩
  exact .white live w free ((play_opening h b w) ▸ win)

/-- Reflection supplies the other three first moves. The same-column reply needs two rows. -/
theorem opening_all_even_of_roots {h : Nat} (hh : 8 ≤ h) (_even : h % 2 = 0)
    (roots : WWin false (root14 h) ∧ WWin false (root22 h) ∧ WWin false (root34 h)) :
    SW.WWin false (emptyPos h) := by
  obtain ⟨r14, r22, r34⟩ := roots
  have room : 2 ≤ h := by omega
  have w0 := winning_reply room 0 3 r14
  have w1 := winning_reply room 1 1 r22
  have w2 := winning_reply room 2 3 r34
  have reflect {b : Col} (win : WWin true (play (emptyPos h) b false)) :
      WWin true (play (emptyPos h) (Complete.mirrorCol b) false) := by
    have fixed : Complete.mirrorPos (emptyPos h) = emptyPos h := rfl
    simpa only [Complete.mirror_play, fixed] using (Complete.mirror_wwin true _).mpr win
  apply WWin.black (emptyPos_live (by omega))
  intro c _
  have choices : ∀ j : Col, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases choices c with rfl | rfl | rfl | rfl | rfl | rfl
  · exact w0
  · exact w1
  · exact w2
  · exact reflect w2
  · exact reflect w1
  · exact reflect w0

/-- Raise the ceiling by two rows per pair, keeping every column fixed. -/
def airExtendPos (p : Pos) (pairs : Nat) : Pos := ⟨p.h + 2 * pairs, p.col⟩

theorem air_band {h : Nat} {s : Axis} (hs : Stack s) (room : s.top + 4 ≤ h) :
    Band h s (s.top + 1) (h + 1) := by
  have pos := hs.positive
  refine ⟨⟨?_, .inl rfl, by omega, ?_⟩, by omega, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩
  · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
    rw [hs.air (s.top + 1) (by omega)]
    exact Ne.symm (not_air_below hs (by omega))
  · intro y lo hi mark
    rcases mark with ceiling | ceiling | ⟨_, _, different⟩
    · omega
    · omega
    · exact different ((hs.air y (by omega)).trans (hs.air (y - 2) (by omega)).symm)

private theorem air_step (p : Pos) (stacks : ∀ c, Stack (p.col c))
    (room : ∀ c, (p.col c).top + 4 ≤ p.h) : Cone p (airExtendPos p 1) := by
  let lower : Rank := fun c => (p.col c).top + 1
  have bounds : Bounds p lower (fun _ => p.h + 1) := by
    refine ⟨fun c => air_band (stacks c) (room c), ?_⟩
    intro i j near
    have space := room i
    unfold lower need
    split <;> omega
  have eq : stretch p lower = airExtendPos p 1 :=
    Pos.ext rfl (funext fun c => air_cut_eq (stacks c).air)
  rw [← eq]
  exact .step lower ⟨_, bounds⟩ (.base _)

/-- Four rows of clearance above each landing row suffice for any number of pure-air cuts. -/
theorem airExtendPos_in_cone (p : Pos) (stacks : ∀ c, Stack (p.col c))
    (room : ∀ c, (p.col c).top + 4 ≤ p.h) (pairs : Nat) : Cone p (airExtendPos p pairs) := by
  induction pairs with
  | zero => exact .base p
  | succ n ih =>
    apply cone_trans ih
    exact air_step (airExtendPos p n) stacks (fun c => Nat.le_add_right_of_le (room c))

private theorem opening_length (b w c : Col) :
    (openingCols b w c).length ≤ (if b = w then 2 else 1) := by
  by_cases cb : c = b <;> by_cases cw : c = w <;> by_cases bw : b = w <;>
    simp_all [openingCols]

private theorem opening_in_cone8 (b w : Col) (m : Nat) (hm : 4 ≤ m) :
    Cone (openingPos 8 b w) (openingPos (2 * m) b w) := by
  have room (c : Col) : ((openingPos 8 b w).col c).top + 4 ≤ 8 := by
    change (openingCols b w c).length + 1 + 4 ≤ 8
    have len := opening_length b w c
    split at len <;> omega
  have path := airExtendPos_in_cone (openingPos 8 b w)
    (fun c => colAxis_stack (openingCols b w c)) room (m - 4)
  have height : 8 + 2 * (m - 4) = 2 * m := by omega
  simpa only [airExtendPos, openingPos, height] using path

theorem root14_in_cone8 (m : Nat) (hm : 4 ≤ m) : SW.Cone (root14 8) (root14 (2 * m)) :=
  opening_in_cone8 0 3 m hm

theorem root22_in_cone8 (m : Nat) (hm : 4 ≤ m) : SW.Cone (root22 8) (root22 (2 * m)) :=
  opening_in_cone8 1 1 m hm

theorem root34_in_cone8 (m : Nat) (hm : 4 ≤ m) : SW.Cone (root34 8) (root34 (2 * m)) :=
  opening_in_cone8 2 3 m hm

/-- GBoard stores Black as true. SW stores White as true. -/
def gBoardToPos (b : GBoard) : Pos :=
  ⟨b.h, fun c => colAxis ((b.cols c).map Bool.not)⟩

def posToGBoard (p : Pos) (cap : ∀ c, (p.col c).top ≤ p.h + 1) : GBoard where
  h := p.h
  cols c := List.ofFn fun i : Fin ((Complete.posToBoard6 p).ht c) =>
    (Complete.posToBoard6 p).stoneB c i.val
  hLe c := by
    simp only [List.length_ofFn, Complete.posToBoard6]
    have := cap c
    omega

theorem gBoardToPos_cap (b : GBoard) : ∀ c, ((gBoardToPos b).col c).top ≤ (gBoardToPos b).h + 1 := by
  intro c
  simpa [gBoardToPos, colAxis] using b.hLe c

theorem posToGBoard_gBoardToPos (b : GBoard) :
    posToGBoard (gBoardToPos b) (gBoardToPos_cap b) = b := by
  refine GBoard.ext_cols rfl fun c => List.ext_getElem ?_ ?_
  · simp [posToGBoard, Complete.posToBoard6, gBoardToPos, colAxis]
  · intro i _ hi
    simp [posToGBoard, Complete.posToBoard6, gBoardToPos, colAxis, hi, List.getElem_ofFn]

theorem gBoardToPos_posToGBoard (p : Pos) (cap : ∀ c, (p.col c).top ≤ p.h + 1)
    (stacks : ∀ c, Stack (p.col c)) : gBoardToPos (posToGBoard p cap) = p := by
  refine Eq.trans ?_ (Complete.board6ToPos_posToBoard6 p stacks)
  refine Pos.ext rfl (funext fun c => Axis.ext ?_ (funext fun r => ?_))
  · change (((posToGBoard p cap).cols c).map Bool.not).length + 1 =
      (Complete.posToBoard6 p).ht c + 1
    simp [posToGBoard]
  · cases r with
    | zero => rfl
    | succ y =>
      change (colAxis (((posToGBoard p cap).cols c).map Bool.not)).read (y + 1) =
        if y < (Complete.posToBoard6 p).ht c then .stone (!(Complete.posToBoard6 p).stoneB c y) else .air
      simp only [colAxis, posToGBoard, List.length_map, List.length_ofFn, List.getElem_map, List.getElem_ofFn]
      split <;> rfl

/-- A global clear cut above every stone adds exactly one pair of air rows. -/
theorem gBoardToPos_pure_air_stretch (b : GBoard) (r : Nat) (clear : IsClearG b r)
    (above : ∀ c, (b.cols c).length ≤ r) :
    gBoardToPos (stretchBoardG b r clear) = airExtendPos (gBoardToPos b) 1 := by
  refine Pos.ext rfl (funext fun c => ?_)
  change colAxis ((stretchColG r (b.cols c)).map Bool.not) = colAxis ((b.cols c).map Bool.not)
  simp [stretchColG, Nat.not_lt.mpr (above c)]

def openingG (h : Nat) (b w : Col) (fits : (if b = w then 2 else 1) ≤ h) : GBoard where
  h := h
  cols c := (openingCols b w c).map Bool.not
  hLe c := by simpa only [List.length_map] using Nat.le_trans (opening_length b w c) fits

def root14G (h : Nat) (fits : 1 ≤ h) : GBoard := openingG h 0 3 fits
def root22G (h : Nat) (fits : 2 ≤ h) : GBoard := openingG h 1 1 fits
def root34G (h : Nat) (fits : 1 ≤ h) : GBoard := openingG h 2 3 fits

private theorem opening_conversion (h : Nat) (b w : Col) (fits : (if b = w then 2 else 1) ≤ h) :
    gBoardToPos (openingG h b w fits) = openingPos h b w ∧
    ∀ cap, posToGBoard (openingPos h b w) cap = openingG h b w fits := by
  have eq : gBoardToPos (openingG h b w fits) = openingPos h b w := by
    refine Pos.ext rfl (funext fun c => ?_)
    change colAxis (((openingCols b w c).map Bool.not).map Bool.not) = colAxis (openingCols b w c)
    simp [List.map_map, Function.comp_def]
  refine ⟨eq, ?_⟩
  rw [← eq]
  exact fun _ => posToGBoard_gBoardToPos _

theorem root14_conversion (h : Nat) (fits : 1 ≤ h) :
    gBoardToPos (root14G h fits) = root14 h ∧ ∀ cap, posToGBoard (root14 h) cap = root14G h fits :=
  opening_conversion h 0 3 fits

theorem root22_conversion (h : Nat) (fits : 2 ≤ h) :
    gBoardToPos (root22G h fits) = root22 h ∧ ∀ cap, posToGBoard (root22 h) cap = root22G h fits :=
  opening_conversion h 1 1 fits

theorem root34_conversion (h : Nat) (fits : 1 ≤ h) :
    gBoardToPos (root34G h fits) = root34 h ∧ ∀ cap, posToGBoard (root34 h) cap = root34G h fits :=
  opening_conversion h 2 3 fits

#print axioms opening_all_even_of_roots
#print axioms root14_in_cone8
#print axioms root22_in_cone8
#print axioms root34_in_cone8

end PairLeaf180.AllEven

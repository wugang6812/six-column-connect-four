import GapTransport
import MoveTransferBPrime
import TheoremSWComplete

namespace PairLeaf180.AllEven

open SW

def emptyAxis : SW.Axis := ⟨1, fun y => if y = 0 then .floor else .air⟩

def emptyPos (h : Nat) : SW.Pos := ⟨h, fun _ => emptyAxis⟩

theorem emptyAxis_stack : SW.Stack emptyAxis := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro y pos below
    change y < 1 at below
    omega
  · intro y above
    change 1 ≤ y at above
    exact ite_eq_right (by omega)

theorem emptyPos_stacks (h : Nat) : ∀ c, SW.Stack ((emptyPos h).col c) :=
  fun _ => emptyAxis_stack

theorem emptyPos_no_four (h : Nat) (x : Bool) : ¬ Four (emptyPos h) x := by
  rintro ⟨cs, off, base, _, pos, cells⟩
  have stone := (cells 0).2
  have row : base + off 0 ≠ 0 := by omega
  simp only [emptyPos, emptyAxis, ite_eq_right row] at stone
  cases stone

theorem emptyPos_live {h : Nat} (hh : 1 ≤ h) : SW.Live (emptyPos h) :=
  ⟨emptyPos_no_four h false, emptyPos_no_four h true, 0, hh⟩

theorem wwin_terminal_of_four {p : Pos} {t : Bool} :
    Four p true → ¬ Four p false → WWin t p :=
  WWin.terminal

theorem wwin_not_of_black_four {p : Pos} {t : Bool} (black : Four p false) :
    ¬ WWin t p := by
  intro win
  cases win with
  | terminal _ safe => exact safe black
  | black live _ => exact live.1 black
  | white live _ _ _ => exact live.1 black

theorem wwin_not_full_no_white_four {p : Pos} {t : Bool}
    (noWhite : ¬ Four p true) (full : ∀ c, ¬ Free p c) : ¬ WWin t p := by
  have noMove (live : Live p) : False := by
    obtain ⟨c, free⟩ := live.2.2
    exact full c free
  intro win
  cases win with
  | terminal white _ => exact noWhite white
  | black live _ => exact noMove live
  | white live _ _ _ => exact noMove live

theorem putAxis_stack {s : Axis} (hs : Stack s) (x : Bool) :
    Stack (putAxis s x) := by
  have pos := hs.positive
  refine ⟨Nat.zero_lt_succ _, ?_, ?_, above_put hs.air x⟩
  · simpa [putAxis, show 0 ≠ s.top by omega] using hs.floor
  · intro y positive below
    change y < s.top + 1 at below
    by_cases eq : y = s.top
    · exact ⟨x, ite_eq_left eq⟩
    · simpa [putAxis, eq] using hs.material y positive (by omega)

theorem play_preserves_stack {p : Pos} (stacks : ∀ j, Stack (p.col j))
    (c : Col) (x : Bool) : ∀ j, Stack ((play p c x).col j) := by
  intro j
  by_cases eq : j = c
  · simpa [play, eq] using putAxis_stack (stacks c) x
  · simpa [play, eq] using stacks j

theorem play_preserves_cap {p : Pos} {c : Col} (free : Free p c)
    (cap : ∀ j, (p.col j).top ≤ p.h + 1) (x : Bool) :
    ∀ j, ((play p c x).col j).top ≤ (play p c x).h + 1 := by
  intro j
  by_cases eq : j = c
  · simpa [play, putAxis, eq] using Nat.succ_le_succ free
  · simpa [play, eq] using cap j

end PairLeaf180.AllEven

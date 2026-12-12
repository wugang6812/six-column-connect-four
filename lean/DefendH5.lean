/-
  DefendH5.lean
  Machine-checked proof of `¬ BWin false (emptyPos 5)` (6x5 Connect Four is NOT a
  First-Player win), verified via a 10937-node 2-ply `FiniteDefenseFile` with
  generalized pairing defense leaves across 16 parallel `decide +kernel` blocks.
-/
import DefendH5Data
import DefendH5Blocks.B00
import DefendH5Blocks.B01
import DefendH5Blocks.B02
import DefendH5Blocks.B03
import DefendH5Blocks.B04
import DefendH5Blocks.B05
import DefendH5Blocks.B06
import DefendH5Blocks.B07
import DefendH5Blocks.B08
import DefendH5Blocks.B09
import DefendH5Blocks.B10
import DefendH5Blocks.B11
import DefendH5Blocks.B12
import DefendH5Blocks.B13
import DefendH5Blocks.B14
import DefendH5Blocks.B15

namespace C4W6OddWin
open C4W6OddWin.DefendH5Data
open C4W6OddWin.DefendH5Blocks

private theorem defendH5_blocks_ok :
    defendH5File.BlocksOK 0 [684, 684, 684, 684, 684, 684, 684, 684, 684, 683, 683, 683, 683, 683, 683, 683] :=
  ⟨B00_ok, ⟨B01_ok, ⟨B02_ok, ⟨B03_ok, ⟨B04_ok, ⟨B05_ok, ⟨B06_ok, ⟨B07_ok, ⟨B08_ok, ⟨B09_ok, ⟨B10_ok, ⟨B11_ok, ⟨B12_ok, ⟨B13_ok, ⟨B14_ok, ⟨B15_ok, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem defendH5_checked : defendH5File.check = true :=
  defendH5File.checkOfBlocks [684, 684, 684, 684, 684, 684, 684, 684, 684, 683, 683, 683, 683, 683, 683, 683] (by decide) defendH5_blocks_ok

private theorem defendH5_root_ok :
    (defendH5File.nodes.lookup 0).any (fun n0 => !n0.whiteTurn && sameOddRepP (emptyOddRep 5) n0.rep) = true := by
  decide +kernel

/-- Exact 6x5 First-Player Non-Win Theorem: Black has NO forced win on `emptyPos 5`. -/
theorem not_bwin_empty_5 : ¬ BWin false (emptyPos 5) := by
  obtain ⟨n0, hLook, hBoth⟩ := (Option.any_eq_true _ _).mp defendH5_root_ok
  obtain ⟨hTurnB, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
  have hTurn : n0.whiteTurn = false := by cases h : n0.whiteTurn <;> simp [h] at hTurnB ⊢
  have hEq : emptyPos 5 = n0.rep.pos := by
    rw [← emptyOddRep_pos 5]; exact sameOddRepP_iff.mp hSame
  rw [hEq]
  exact hTurn ▸ defendH5File.sound defendH5_checked hLook

end C4W6OddWin

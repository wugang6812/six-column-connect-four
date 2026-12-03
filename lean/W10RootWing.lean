import W10RootExtData
import W10C4.Main
namespace PairLeaf180.AllEven.W10RootBindings
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
open PairLeaf180.AllEven.W10RootExtData
theorem c4Win (a : ConeWin Parent10.low) (b : ConeWin Parent10.pivot) : GlobalWin true c4 := by
  intro fit d path
  apply W10C4.win a b
  rw [show W10C4.board = c4 by decide +kernel]
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
#print axioms c4Win
end PairLeaf180.AllEven.W10RootBindings

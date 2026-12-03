import W14Pivot.E.J1At0
import W14Pivot.AllX
import W14Pivot.N.J1At0
import W14Pivot.W.J1At0

namespace Pivot12Sealed
open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven PairLeaf180.W5
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async true
abbrev pivot12 : Pos := Parent10.pivot.pos
theorem pivot12_win : ∀ q, Cone pivot12 q → SW.WWin false q :=
  W13.Pivot.assemble (extJoin PairLeaf180.W14.Pivot.E.join1At0 PairLeaf180.W14.Pivot.allX) PairLeaf180.W14.Pivot.N.join1At0 PairLeaf180.W14.Pivot.W.join1At0
#print axioms pivot12_win
end Pivot12Sealed

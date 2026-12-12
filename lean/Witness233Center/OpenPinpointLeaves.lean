import Witness233Core.CenterSplitPly

namespace C4W6OddWin.Witness233Center

open PairLeaf180 PairLeaf180.SW

/-- Single remaining open leaf of the entire all-odd-height theorem (`Exit1`, `Exit2`, `Exit4`, `Exit6`, and `Exit5 -> B6` `cl/W1/W4/W5(E56B)/W6(E56D)` all closed!). -/
structure PinpointLeaves : Prop where
  exit5Reply562 : CenterSplitPly.OpenWin false (Shadow.packedColsList (six ⟨0, 0⟩ ⟨2, 1⟩ ⟨8, 170⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩))

end C4W6OddWin.Witness233Center

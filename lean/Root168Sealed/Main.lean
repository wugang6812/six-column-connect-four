import W12RootDonors
import W5NewSW.BO0.Main
import W5Generated.M4.Main
import W5Generated.W1Branch.Main
import W5Generated.W8Branch.Main
import W5Generated.W12L1Win.Main
namespace Root168Sealed
open PairLeaf180 PairLeaf180.SW PairLeaf180.AllEven PairLeaf180.W5
open PairLeaf180.W5.Generated
abbrev root168 := Parent10.low.pos
theorem root168_win : ∀ q, Cone root168 q → SW.WWin false q :=
  W12RootDonors.rootOfDonors W5NewSW.BO0.win.checked W12L1Win.win M4.win W1Branch.win W8Branch.win
#print axioms root168_win
end Root168Sealed

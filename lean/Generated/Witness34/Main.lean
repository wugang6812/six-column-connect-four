import Witness34Conditional.Main
import Root168Sealed.Main
import Pivot12Sealed.Main

namespace PairLeaf180.AllEven.Generated.Witness34

theorem win (m : Nat) (hm : 4 ≤ m) : SW.WWin false (root34 (2 * m)) :=
  Witness34Conditional.win Root168Sealed.root168_win Pivot12Sealed.pivot12_win m hm

#print axioms win

end PairLeaf180.AllEven.Generated.Witness34

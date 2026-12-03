import W10Root.Proof
import W10RootBindings
import W5Assembly
import W10OpeningBody
namespace PairLeaf180.AllEven.Witness34Conditional
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
theorem win (a : ConeWin Parent10.low) (b : ConeWin Parent10.pivot) (m : Nat) (hm : 4 ≤ m) : WWin false (root34 (2*m)) :=
  W10OpeningBody.win_of_check W10Root.tables W10Root.checked (PairLeaf180.AllEven.W10RootBindings.sound a b) m hm
theorem characterization (a : ConeWin Parent10.low) (b : ConeWin Parent10.pivot) : (¬ WWin false (emptyPos 2)) ∧ (∀ m : Nat, 2 ≤ m → WWin false (emptyPos (2*m))) :=
  AllEven.W5.characterizationOfRoot34 (win a b)
#print axioms win
#print axioms characterization
end PairLeaf180.AllEven.Witness34Conditional

import W10RootExtData
import PureAirCerts
namespace PairLeaf180.AllEven.W10RootBindings
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
open PairLeaf180.AllEven.W10RootExtData
theorem pure3 : GlobalWin false er3 := changeBoard (p := provedPureAirExtCerts[0].2) (provedPureAirExtCerts_sound 0 _ (by rfl)) (by decide +kernel)
#print axioms pure3
end PairLeaf180.AllEven.W10RootBindings

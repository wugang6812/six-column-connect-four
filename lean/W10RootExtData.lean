import W5Parent10
import HybridSoundness
namespace PairLeaf180.AllEven.W10RootExtData
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
abbrev GlobalWin (side : Bool) (p : Rep) := ∀ fit : p.Fits, ∀ d, GCone (p.gBoard fit) d → WWin side (gBoardToPos d)
theorem changeBoard {w p q} (win : GlobalWin w p) (eq : p = q) : GlobalWin w q := eq ▸ win
def er0 : Rep := ⟨8,(six ⟨0,0⟩ ⟨0,0⟩ ⟨2,2⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
abbrev c4 := er0
def er1 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,1⟩ ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er2 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er3 : Rep := ⟨8,(six ⟨1,1⟩ ⟨0,0⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er4 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨3,3⟩ ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er5 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨3,3⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er6 : Rep := ⟨10,(six ⟨0,0⟩ ⟨2,1⟩ ⟨4,11⟩ ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er7 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨5,11⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er8 : Rep := ⟨10,(six ⟨1,1⟩ ⟨2,1⟩ ⟨4,3⟩ ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er9 : Rep := ⟨10,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨5,11⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er10 : Rep := ⟨12,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨5,11⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er11 : Rep := ⟨8,(six ⟨2,1⟩ ⟨0,0⟩ ⟨5,11⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er12 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨7,43⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er13 : Rep := ⟨10,(six ⟨2,1⟩ ⟨0,0⟩ ⟨5,11⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er14 : Rep := ⟨10,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨7,43⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er15 : Rep := ⟨12,(six ⟨2,1⟩ ⟨0,0⟩ ⟨5,11⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er16 : Rep := ⟨12,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨7,43⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er17 : Rep := ⟨8,(six ⟨0,0⟩ ⟨2,1⟩ ⟨1,0⟩ ⟨8,171⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er18 : Rep := ⟨8,(six ⟨2,1⟩ ⟨0,0⟩ ⟨7,43⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er19 : Rep := ⟨10,(six ⟨0,0⟩ ⟨4,5⟩ ⟨1,0⟩ ⟨9,171⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er20 : Rep := ⟨10,(six ⟨2,1⟩ ⟨0,0⟩ ⟨7,43⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er21 : Rep := ⟨12,(six ⟨2,1⟩ ⟨0,0⟩ ⟨7,43⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er22 : Rep := ⟨8,(six ⟨2,1⟩ ⟨0,0⟩ ⟨8,171⟩ ⟨1,0⟩ ⟨2,1⟩ ⟨0,0⟩)⟩
def er23 : Rep := ⟨10,(six ⟨0,0⟩ ⟨4,5⟩ ⟨1,0⟩ ⟨10,683⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er24 : Rep := ⟨10,(six ⟨2,1⟩ ⟨0,0⟩ ⟨9,171⟩ ⟨1,0⟩ ⟨4,5⟩ ⟨0,0⟩)⟩
def er25 : Rep := ⟨12,(six ⟨0,0⟩ ⟨6,21⟩ ⟨1,0⟩ ⟨11,683⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er26 : Rep := ⟨12,(six ⟨2,1⟩ ⟨0,0⟩ ⟨9,171⟩ ⟨1,0⟩ ⟨4,5⟩ ⟨0,0⟩)⟩
def er27 : Rep := ⟨10,(six ⟨2,1⟩ ⟨0,0⟩ ⟨10,683⟩ ⟨1,0⟩ ⟨4,5⟩ ⟨0,0⟩)⟩
def er28 : Rep := ⟨12,(six ⟨2,1⟩ ⟨0,0⟩ ⟨11,683⟩ ⟨1,0⟩ ⟨6,21⟩ ⟨0,0⟩)⟩
def er29 : Rep := ⟨10,(six ⟨2,1⟩ ⟨0,0⟩ ⟨7,43⟩ ⟨1,0⟩ ⟨4,5⟩ ⟨0,0⟩)⟩
def er30 : Rep := ⟨8,(six ⟨0,0⟩ ⟨4,5⟩ ⟨1,0⟩ ⟨7,43⟩ ⟨0,0⟩ ⟨0,0⟩)⟩
def er31 : Rep := ⟨8,(six ⟨2,1⟩ ⟨0,0⟩ ⟨7,43⟩ ⟨1,0⟩ ⟨4,5⟩ ⟨0,0⟩)⟩
def er32 : Rep := ⟨8,(six ⟨8,213⟩ ⟨2,1⟩ ⟨8,43⟩ ⟨2,0⟩ ⟨6,21⟩ ⟨0,0⟩)⟩
def er33 : Rep := ⟨10,(six ⟨10,853⟩ ⟨4,5⟩ ⟨10,171⟩ ⟨2,0⟩ ⟨8,85⟩ ⟨0,0⟩)⟩
def externals : Array (Bool × Rep) := #[(true,er0),(false,er1),(false,er2),(false,er3),(false,er4),(false,er5),(true,er6),(false,er7),(false,er8),(false,er9),(false,er10),(false,er11),(false,er12),(false,er13),(false,er14),(false,er15),(false,er16),(true,er17),(false,er18),(false,er19),(false,er20),(false,er21),(true,er22),(true,er23),(false,er24),(false,er25),(false,er26),(true,er27),(false,er28),(false,er29),(false,er30),(false,er31),(false,er32),(false,er33)]
end PairLeaf180.AllEven.W10RootExtData

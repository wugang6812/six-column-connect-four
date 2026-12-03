import Generated.Witness14.Proof
import Generated.Witness14.Link0
import Generated.SWTables.root8_14_claude_ROOT_b6.Main
namespace PairLeaf180.AllEven.Generated.Witness14
open PairLeaf180.AllEven
open PairLeaf180.AllEven.FastHybridWitness
set_option maxRecDepth 48000
set_option maxHeartbeats 0
noncomputable def tables : Array TableFile := #[PairLeaf180.AllEven.Generated.SWTables.root8_14_claude_ROOT_b6.win.file]
theorem bound : Bound views tables := by
  apply boundOf (by rfl)
  intro ⟨i,hi⟩
  change i < 1 at hi
  match i,hi with
  | 0,_ => exact binding0
  | k+1, h => omega
theorem tables_checked : (file tables).tablesChecked=true := by
  apply IndexedHybridFile.tablesChecked_of
  intro ⟨i,hi⟩
  change i < 1 at hi
  match i,hi with
  | 0,_ => exact PairLeaf180.AllEven.Generated.SWTables.root8_14_claude_ROOT_b6.win.checked
  | k+1, h => omega
theorem checked : (file tables).check=true := assembled tables bound tables_checked
theorem win (m : Nat) (hm : 4 ≤ m) : SW.WWin false (root14 (2*m)) := win_of_check tables checked m hm
#print axioms checked
#print axioms win
end PairLeaf180.AllEven.Generated.Witness14

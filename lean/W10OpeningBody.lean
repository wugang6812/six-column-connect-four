import W10Root.Data
import OpeningGlue
namespace PairLeaf180.AllEven.W10OpeningBody
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
open PairLeaf180.AllEven.W10Root
noncomputable abbrev rootNode := (nodes.lookup 0).get (by decide +kernel)
theorem win_of_check (ts : Array TableFile) (ok : (file ts).check = true) (inputs : ExtCertsSound PairLeaf180.AllEven.W10RootExtData.externals) (m : Nat) (hm : 4 ≤ m) : WWin false (root34 (2*m)) := by
  have row : (file ts).nodes.lookup 0=some rootNode := rfl
  have mode : rootNode.isC=false := rfl
  have turn : rootNode.whiteTurn=false := rfl
  have fit := IndexedHybridFile.nodeFits ok row mode
  have board : rootNode.rep.gBoard fit = root34G 8 (by decide) := by
    apply gBoardToPos_inj
    rw [Rep.gBoard_pos,(root34_conversion 8 (by decide)).1]
    refine SW.Pos.ext rfl (funext fun c => ?_)
    have cases6 : ∀ k : SW.Col, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide
    rcases cases6 c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact SW.Axis.ext rfl (funext fun r => by rcases r with _ | _ | _ | _ <;> rfl)
  have clear : IsClearG (rootNode.rep.gBoard fit) 5 := by
    rw [board]; exact of_decide_eq_true (by decide +kernel : isClearGBool (root34G 8 (by decide)) 5=true)
  have above : ∀ c : SW.Col, ((rootNode.rep.gBoard fit).cols c).length ≤ 5 := by
    rw [board]; decide
  obtain ⟨d,path,eq⟩ := gCone_pure_air clear above (m-4)
  have won := IndexedHybridFile.sound ok inputs row mode d path
  have pos : gBoardToPos d=root34 (2*m) := by
    rw [eq,board,(root34_conversion 8 (by decide)).1]
    exact SW.Pos.ext (by change 8+2*(m-4)=2*m; omega) rfl
  rw [turn,pos] at won; exact won

#print axioms win_of_check
end PairLeaf180.AllEven.W10OpeningBody

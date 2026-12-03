import W5Generated.M23.Data
import PackedBindings
namespace PairLeaf180.W5.W12M24Rows
open SW AllEven MidCut MidCut.Check Generated
abbrev rt := rootOf M23.book 3501
def board : Rep := ⟨12,six ⟨2,3⟩ ⟨0,0⟩ ⟨8,42⟩ ⟨2,1⟩ ⟨8,85⟩ ⟨0,0⟩⟩
theorem boardEq : wordsPos M23.book.H rt.words = board.pos :=
  samePosB_spec (wordsPos_stack _ _) (Complete.board6ToPos_stacks _ _) (by decide +kernel)
theorem ofChecked (ok : M23.mode.accept M23.book.cert = true) : ConeWin board := by
  intro q path
  rw [← boardEq] at path
  exact cert_cone_win2 (k := M23.book.cert) (J := 5) (by decide) ok
    (rootMem M23.book 3501 (by decide)) (by decide) (by decide +kernel) q path
#print axioms boardEq
#print axioms ofChecked
end PairLeaf180.W5.W12M24Rows

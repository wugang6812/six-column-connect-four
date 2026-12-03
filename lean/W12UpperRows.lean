import W12UpperGeometry
import PackedBindings
import W5Generated.Common.Data
namespace PairLeaf180.W5.W12UpperRows
open AllEven SW MidCut MidCut.Check Generated UpperGeometry

theorem rows : ∀ n, n≤3 → Common.book.cert.BN (low n) (lowCuts n) := by
  intro n small
  match n with
  | 0 => exact ⟨rootOf Common.book 8158, rootMem Common.book 8158 (by decide), rfl, rfl, rfl⟩
  | 1 => exact ⟨rootOf Common.book 8159, rootMem Common.book 8159 (by decide), rfl, rfl, rfl⟩
  | 2 => exact ⟨rootOf Common.book 8160, rootMem Common.book 8160 (by decide), rfl, rfl, rfl⟩
  | 3 => exact ⟨rootOf Common.book 8161, rootMem Common.book 8161 (by decide), rfl, rfl, rfl⟩
  | _+4 => omega

def board : Rep := ⟨16,six ⟨2,3⟩ ⟨0,0⟩ ⟨14,8874⟩ ⟨2,1⟩ ⟨6,21⟩ ⟨0,0⟩⟩
theorem boardEq : high = board.pos :=
  samePosB_spec (wordsPos_stack 16 highWords) (Complete.board6ToPos_stacks _ _) (by decide +kernel)
theorem ofChecked (ok : Common.mode.accept Common.book.cert = true) : ConeWin board := by
  intro q path
  rw [← boardEq] at path
  exact coneWin (k := Common.book.cert) (J := 6) (by decide) ok rows q path
#print axioms rows
#print axioms boardEq
#print axioms ofChecked
end PairLeaf180.W5.W12UpperRows

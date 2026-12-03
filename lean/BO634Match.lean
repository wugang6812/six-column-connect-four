import BO634Ladder
import MidCutCheckIO

namespace PairLeaf180.MidCut.BO634
open SW Check

def ladderB (p : Pos) (H n : Nat) : Bool :=
  decide (H % 2 = 0 ∧ 14 ≤ H ∧ n % 2 = 0 ∧ 8 ≤ n ∧ n + 2 ≤ H) &&
  samePosB p (board H n)

theorem ladderB_sound {p : Pos} (stack : ∀ c, Stack (p.col c)) {H n : Nat}
    (ok : ladderB p H n = true) : WWin false p := by
  simp only [ladderB, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨he,hh,ne,hn,cap⟩,same⟩ := ok
  have equal := samePosB_spec stack (fun _ => prefixAxis_stack _ _) same
  rw [equal]
  exact ladder he hh ne hn cap

def recordB (line : String) : Bool := Id.run do
  let "LADDER" :: h :: n :: cols := line.splitOn " " | return false
  let some H := h.toNat? | return false
  let some len := n.toNat? | return false
  let some w := cols.mapM parseWord | return false
  return w.length == 6 && ladderB (wordsPos H (colFun w [])) H len

#print axioms ladderB_sound
end PairLeaf180.MidCut.BO634

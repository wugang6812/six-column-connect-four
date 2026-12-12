/-
  Witness233Final.lean
  Lean 4 closure of `h2333` (`2333@9`) and Move-3 root `233@9` across ALL odd heights `H = 9 + 2j`.
  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/
import Witness233Exits
import Witness233Core
import Witness233Side
import Witness233Prefix
import Witness233Center

namespace C4W6OddWin
open PairLeaf180 PairLeaf180.SW Bundle Side233 CenterRoof233

theorem centerSidePolicies (hp : Witness233Center.PinpointLeaves) : ∀ c : Col, c ≠ 2 →
    BlackRoof (Shadow.drop after.colsList c true) openFlags spineCap := by
  intro c hc
  match c with
  | ⟨0, _⟩ => exact Witness233Center.Exit1.exitProof
  | ⟨1, _⟩ => exact Witness233Center.Exit2.exitProof
  | ⟨2, _⟩ => exact absurd rfl hc
  | ⟨3, _⟩ => exact Witness233Center.Exit4.exitProof
  | ⟨4, _⟩ => exact Witness233Center.Exit5.exitProof hp
  | ⟨5, _⟩ => exact Witness233Center.Exit6.exitProof

theorem centerCone23333333 (hp : Witness233Center.PinpointLeaves) : cone [1, 2, 2, 2, 2, 2, 2, 2] := by
  intro p hpos
  cases hpos with
  | @global _ d cap path =>
    rw [← before.gBoard_eq_posToGBoard (by decide)] at path
    exact rootG_of_six (centerSidePolicies hp) Witness233Center.Top.topProof d path

theorem bwin_2333_9_all_odd (hp : Witness233Center.PinpointLeaves) :
    ∀ j : Nat, BWin false (airExtendPos (seqOddRep 9 [1, 2, 2, 2]).pos j) :=
  Prefix233W9.of_side_cones
    Witness233Prefix.prefixExits
    Witness233Side.sideCones.1
    (fun j => centerCone23333333 hp _ (airExtendPos_in_hybridCone_G _ (by decide) (by decide) j))
    Witness233Side.sideCones.2

theorem bwin_233_9_all_odd (hp : Witness233Center.PinpointLeaves) :
    ∀ j : Nat, BWin true (airExtendPos (root233 9).pos j) :=
  bwin_233_9_of_2333 (bwin_2333_9_all_odd hp)

end C4W6OddWin

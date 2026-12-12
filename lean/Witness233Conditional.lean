/-
  Witness233Conditional.lean
  Conditional Lean 4 reduction of `h2333` (`2333@9`, all odd `H >= 9`) and `root233@9`,
  unconditionally integrating:
    - All `Witness233Core` center-tower theory modules (`CenterRoof233`, closed/open/mixed/flip
      roof shadow & replay, `CenterSplitPly`, `CenterSplitExit`, `CenterTwoFlipSplit`,
      `CenterSplitOpen12`),
    - ALL of `Witness233Side.sideCones` (`Air22`, `Air25`, `Air55`, `Arc51`, `Arc2A`, `Arc23`,
      `Arc5A`, `Arc53`, `Later6` — BOTH side G-cones 100% unconditionally proved!),
    - ALL of `Witness233Prefix.prefixExits` (14/14 prefix exits across `H = 9`, `H = 11`,
      and `H >= 11/13` 100% unconditionally proved!),
    - `Witness233Center.Exit4.exitProof` (`c = 3`, col 4 open side exit) and
      `Witness233Center.Top.topProof` (top closed roof policy).

  Reduces the entire `233@9` root cleanly to ONLY `OpenFourCenterExits` — the 4 remaining
  open center-tower side exits (`c ∈ {0, 1, 4, 5}`, i.e. 1-based columns 1, 2, 5, 6)!

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/
import Witness233Core
import Witness233Side
import Witness233Prefix
import Witness233Center

namespace C4W6OddWin.Witness233Conditional
open PairLeaf180 PairLeaf180.SW Bundle Side233 CenterRoof233 Witness233Side Witness233Prefix

/-- The 6 center-tower roof policies needed to close `cone [1,2,2,2,2,2,2,2]`. -/
structure CenterPolicies : Prop where
  sides : ∀ c : Col, c ≠ 2 →
    BlackRoof (Shadow.drop after.colsList c true) openFlags spineCap
  top : BlackRoof after.colsList fullFlags spineCap

/-- The ONLY 4 remaining open center-tower side exits (`c ∈ {0, 1, 4, 5}`, i.e. 1-based columns
    1, 2, 5, 6); `c = 3` (`Witness233Center.Exit4.exitProof`) and `top`
    (`Witness233Center.Top.topProof`) are already unconditionally kernel-verified! -/
structure OpenFourCenterExits : Prop where
  exit1 : BlackRoof (Shadow.drop after.colsList 0 true) openFlags spineCap
  exit2 : BlackRoof (Shadow.drop after.colsList 1 true) openFlags spineCap
  exit5 : BlackRoof (Shadow.drop after.colsList 4 true) openFlags spineCap
  exit6 : BlackRoof (Shadow.drop after.colsList 5 true) openFlags spineCap

/-- Assemble all 6 `CenterPolicies` from the 4 remaining open side exits plus the already-proved
    `Witness233Center.Exit4.exitProof` and `Witness233Center.Top.topProof`. -/
theorem centerPolicies_of_four_exits (h : OpenFourCenterExits) : CenterPolicies where
  sides c hc := by
    match c with
    | ⟨0, _⟩ => exact h.exit1
    | ⟨1, _⟩ => exact h.exit2
    | ⟨2, _⟩ => exact absurd rfl hc
    | ⟨3, _⟩ => exact Witness233Center.Exit4.exitProof
    | ⟨4, _⟩ => exact h.exit5
    | ⟨5, _⟩ => exact h.exit6
  top := Witness233Center.Top.topProof

/-- Closing the 6 center roof policies yields the full material G-cone at `23333333@13`. -/
theorem center_cone (policies : CenterPolicies) : cone [1,2,2,2,2,2,2,2] := by
  intro p hp
  cases hp with
  | @global _ d cap path =>
    rw [← before.gBoard_eq_posToGBoard (by decide)] at path
    exact rootG_of_six policies.sides policies.top d path

/-- Conditional closure of `h2333` (`∀ j, BWin false (airExtendPos (seqOddRep 9 [1,2,2,2]).pos j)`)
    from `CenterPolicies` alone (with ALL of `Witness233Prefix` and `Witness233Side` discharged!). -/
theorem bwin_2333_of_center (policies : CenterPolicies) :
    ∀ j : Nat, BWin false (airExtendPos (seqOddRep 9 [1,2,2,2]).pos j) := by
  obtain ⟨left, right⟩ := Witness233Side.sideCones
  exact Prefix233W9.of_side_cones Witness233Prefix.prefixExits left
    (fun j => center_cone policies _ (airExtendPos_in_hybridCone_G _ (by decide) (by decide) j))
    right

/-- Conditional closure of `h2333` from ONLY the 4 remaining open center-tower side exits! -/
theorem bwin_2333_of_four_exits (h : OpenFourCenterExits) :
    ∀ j : Nat, BWin false (airExtendPos (seqOddRep 9 [1,2,2,2]).pos j) :=
  bwin_2333_of_center (centerPolicies_of_four_exits h)

/-- Conditional closure of the full Move-3 root `233@9` from `CenterPolicies` alone. -/
theorem bwin_233_of_center (policies : CenterPolicies) :
    ∀ j : Nat, BWin true (airExtendPos (root233 9).pos j) :=
  bwin_233_9_of_2333 (bwin_2333_of_center policies)

/-- Conditional closure of the full Move-3 root `233@9` from ONLY the 4 remaining open
    center-tower side exits (`c ∈ {0, 1, 4, 5}`)! -/
theorem bwin_233_of_four_exits (h : OpenFourCenterExits) :
    ∀ j : Nat, BWin true (airExtendPos (root233 9).pos j) :=
  bwin_233_9_of_2333 (bwin_2333_of_four_exits h)

end C4W6OddWin.Witness233Conditional

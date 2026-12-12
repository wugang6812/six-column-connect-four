/-
  Witness233Center/Pinpoint/FamilyBProd/Assembly82.lean
  End-to-end verified Lean 4 assembly of ALL 82/97 currently kernel-verified Family B
  representatives (L1 15/15, L2 15/15, L3 15/15, L6 11/15, T1 10/15, T2a 8/11, T2b 8/11)
  directly into `Witness233Center.PinpointLeaves` and `C4W6AllOddWin.c4w6_all_odd_win_iff`,
  leaving ONLY the exact 15 open `RootRepWin` obligations (`L6`×4, `T1`×5, `T2a`×3, `T2b`×3).
  Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import C4W6AllOddWin
import Witness233Core.FamilyBU
import Witness233Center.Pinpoint.E56FamilyBShell
import Witness233Center.Pinpoint.FamilyBProd.MicroLeaves123
import Witness233Center.Pinpoint.FamilyBProd.L6_t12_AllH15
import Witness233Center.Pinpoint.FamilyBProd.L6_H15_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.L6_t14_AllH17
import Witness233Center.Pinpoint.FamilyBProd.L6_H17_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.L6_H19_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.L6_H21_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_t12_AllH15
import Witness233Center.Pinpoint.FamilyBProd.T1_H15_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_H17_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_H19_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_H17_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_H19_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.T1_H21_t16_F0
import Witness233Center.Pinpoint.FamilyBProd.T2a_t12_AllH15
import Witness233Center.Pinpoint.FamilyBProd.T2a_H15_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T2a_H17_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T2a_H19_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T2a_H21_t14_F4000
import Witness233Center.Pinpoint.FamilyBProd.T2b_t12_AllH15
import Witness233Center.Pinpoint.FamilyBProd.T2b_H15_t14_F0
import Witness233Center.Pinpoint.FamilyBProd.T2b_t14_AllH17

namespace C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd.Assembly82

open PairLeaf180 PairLeaf180.SW C4W6OddWin Shadow
open C4W6OddWin.CenterSplitFloor15 C4W6OddWin.BoundaryGapRoots
open C4W6OddWin.FamilyBNearGlue C4W6OddWin.FamilyBU
open C4W6OddWin.Witness233Center.Pinpoint.E56FamilyBShell
open C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd
open C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd.LeafBases
open C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd.MicroLeaves123

theorem pinpointLeaves_of_15_reps
    (hL6_16_23  : RootRepWin 12 L6_cols  23 16 (1 <<< 16))
    (hL6_18_21  : RootRepWin 12 L6_cols  21 18 (1 <<< 12))
    (hL6_18_23  : RootRepWin 12 L6_cols  23 18 (1 <<< 12))
    (hL6_18_25  : RootRepWin 12 L6_cols  25 18 ((1 <<< 12) ||| (1 <<< 18)))
    (hT1_14_21  : RootRepWin 12 T1_cols  21 14 (1 <<< 14))
    (hT1_16_23  : RootRepWin 12 T1_cols  23 16 (1 <<< 16))
    (hT1_18_21  : RootRepWin 12 T1_cols  21 18 (1 <<< 12))
    (hT1_18_23  : RootRepWin 12 T1_cols  23 18 (1 <<< 12))
    (hT1_18_25  : RootRepWin 12 T1_cols  25 18 ((1 <<< 12) ||| (1 <<< 18)))
    (hT2a_16_19 : RootRepWin 10 T2a_cols 19 16 (1 <<< 10))
    (hT2a_16_21 : RootRepWin 10 T2a_cols 21 16 (1 <<< 10))
    (hT2a_16_23 : RootRepWin 10 T2a_cols 23 16 ((1 <<< 10) ||| (1 <<< 16)))
    (hT2b_16_19 : RootRepWin 10 T2b_cols 19 16 (1 <<< 10))
    (hT2b_16_21 : RootRepWin 10 T2b_cols 21 16 (1 <<< 10))
    (hT2b_16_23 : RootRepWin 10 T2b_cols 23 16 ((1 <<< 10) ||| (1 <<< 16))) :
    Witness233Center.PinpointLeaves := by
  refine ⟨reply562_of_peeled_7_microleaves microLeaf_L1 microLeaf_L2 microLeaf_L3 ?_ ?_ ?_ ?_⟩
  · exact openWin12Floor15_of_15_reps L6_col2 L6_flanks
      L6_t12_AllH15.win_H15_t12_F0 L6_t12_AllH15.win_H17_t12_F0 L6_t12_AllH15.win_H19_t12_topAir
      L6_H15_t14_F0.win L6_t14_AllH17.win_H17_t14_F0 L6_t14_AllH17.win_H19_t14_F0 L6_t14_AllH17.win_H21_t14_topAir
      L6_H17_t16_F0.win L6_H19_t16_F0.win L6_H21_t16_F0.win hL6_16_23
      l6_r18_19 hL6_18_21 hL6_18_23 hL6_18_25
  · exact openWin12Floor15_of_15_reps T1_col2 T1_flanks
      T1_t12_AllH15.win_H15_t12_F0 T1_t12_AllH15.win_H17_t12_F0 T1_t12_AllH15.win_H19_t12_topAir
      T1_H15_t14_F0.win T1_H17_t14_F0.win T1_H19_t14_F0.win hT1_14_21
      T1_H17_t16_F0.win T1_H19_t16_F0.win T1_H21_t16_F0.win hT1_16_23
      t1_r18_19 hT1_18_21 hT1_18_23 hT1_18_25
  · exact openWin12Floor15_of_11_reps T2a_col2 T2a_flanks
      T2a_t12_AllH15.win_H15_t12_F0 T2a_t12_AllH15.win_H17_t12_F0 T2a_t12_AllH15.win_H19_t12_topAir
      T2a_H15_t14_F0.win T2a_H17_t14_F0.win T2a_H19_t14_F0.win T2a_H21_t14_F4000.win
      t2a_r16_17 hT2a_16_19 hT2a_16_21 hT2a_16_23
  · exact openWin12Floor15_of_11_reps T2b_col2 T2b_flanks
      T2b_t12_AllH15.win_H15_t12_F0 T2b_t12_AllH15.win_H17_t12_F0 T2b_t12_AllH15.win_H19_t12_topAir
      T2b_H15_t14_F0.win T2b_t14_AllH17.win_H17_t14_F0 T2b_t14_AllH17.win_H19_t14_F0 T2b_t14_AllH17.win_H21_t14_topAir
      t2b_r16_17 hT2b_16_19 hT2b_16_21 hT2b_16_23

theorem c4w6_all_odd_win_iff_of_15_reps
    (hL6_16_23  : RootRepWin 12 L6_cols  23 16 (1 <<< 16))
    (hL6_18_21  : RootRepWin 12 L6_cols  21 18 (1 <<< 12))
    (hL6_18_23  : RootRepWin 12 L6_cols  23 18 (1 <<< 12))
    (hL6_18_25  : RootRepWin 12 L6_cols  25 18 ((1 <<< 12) ||| (1 <<< 18)))
    (hT1_14_21  : RootRepWin 12 T1_cols  21 14 (1 <<< 14))
    (hT1_16_23  : RootRepWin 12 T1_cols  23 16 (1 <<< 16))
    (hT1_18_21  : RootRepWin 12 T1_cols  21 18 (1 <<< 12))
    (hT1_18_23  : RootRepWin 12 T1_cols  23 18 (1 <<< 12))
    (hT1_18_25  : RootRepWin 12 T1_cols  25 18 ((1 <<< 12) ||| (1 <<< 18)))
    (hT2a_16_19 : RootRepWin 10 T2a_cols 19 16 (1 <<< 10))
    (hT2a_16_21 : RootRepWin 10 T2a_cols 21 16 (1 <<< 10))
    (hT2a_16_23 : RootRepWin 10 T2a_cols 23 16 ((1 <<< 10) ||| (1 <<< 16)))
    (hT2b_16_19 : RootRepWin 10 T2b_cols 19 16 (1 <<< 10))
    (hT2b_16_21 : RootRepWin 10 T2b_cols 21 16 (1 <<< 10))
    (hT2b_16_23 : RootRepWin 10 T2b_cols 23 16 ((1 <<< 10) ||| (1 <<< 16))) :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m :=
  c4w6_all_odd_win_iff (pinpointLeaves_of_15_reps
    hL6_16_23 hL6_18_21 hL6_18_23 hL6_18_25
    hT1_14_21 hT1_16_23 hT1_18_21 hT1_18_23 hT1_18_25
    hT2a_16_19 hT2a_16_21 hT2a_16_23
    hT2b_16_19 hT2b_16_21 hT2b_16_23)

#print axioms c4w6_all_odd_win_iff_of_15_reps

end C4W6OddWin.Witness233Center.Pinpoint.FamilyBProd.Assembly82

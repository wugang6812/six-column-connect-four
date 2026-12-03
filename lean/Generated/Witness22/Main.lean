import Generated.Witness22.Proof
import Generated.Witness22.Link0
import Generated.Witness22.Link1
import Generated.Witness22.Link2
import Generated.Witness22.Link3
import Generated.Witness22.Link4
import Generated.Witness22.Link5
import Generated.Witness22.Link6
import Generated.Witness22.Link7
import Generated.Witness22.Link8
import Generated.Witness22.Link9
import Generated.Witness22.Link10
import Generated.Witness22.Link11
import Generated.Witness22.Link12
import Generated.Witness22.Link13
import Generated.Witness22.Link14
import Generated.Witness22.Link15
import Generated.Witness22.Link16
import Generated.Witness22.Link17
import Generated.Witness22.Link18
import Generated.Witness22.Link19
import Generated.Witness22.Link20
import Generated.Witness22.Link21
import Generated.Witness22.Link22
import Generated.Witness22.Link23
import Generated.Witness22.Link24
import Generated.Witness22.Link25
import Generated.Witness22.Link26
import Generated.Witness22.Link27
import Generated.Witness22.Link28
import Generated.Witness22.Link29
import Generated.Witness22.Link30
import Generated.Witness22.Link31
import Generated.Witness22.Link32
import Generated.Witness22.Link33
import Generated.Witness22.Link34
import Generated.Witness22.Link35
import Generated.Witness22.Link36
import Generated.Witness22.Link37
import Generated.Witness22.Link38
import Generated.SWTables.gap4_r34_W12_BWB.Main
import Generated.SWTables.gap6_r2234_W12_BWB.Main
import Generated.SWTables.gap7_r2234_W12_BBWBWBWBW.Main
import Generated.SWTables.gap_A1_H12_BW_BBWBWBW.Main
import Generated.SWTables.gap_r22_B8.Main
import Generated.SWTables.gap_r34_W12_BWB.Main
import Generated.SWTables.gap_trace_10_B_B.Main
import Generated.SWTables.op34_upB8_m2_parent.Main
import Generated.SWTables.pathC_upstream.Main
import Generated.SWTables.pathD_inner_h8.Main
import Generated.SWTables.pathD_junction_01.Main
import Generated.SWTables.pathD_middle_01.Main
import Generated.SWTables.pathD_middle_02.Main
import Generated.SWTables.pathD_middle_03.Main
import Generated.SWTables.pathD_middle_04.Main
import Generated.SWTables.pathD_spine_01.Main
import Generated.SWTables.pathD_spine_02.Main
import Generated.SWTables.pathD_spine_03.Main
import Generated.SWTables.pathD_spine_04.Main
import Generated.SWTables.pathD_spine_05.Main
import Generated.SWTables.pathD_tail_c1_h8.Main
import Generated.SWTables.pathD_upper_01.Main
import Generated.SWTables.pathD_upper_02.Main
import Generated.SWTables.path_A_end.Main
import Generated.SWTables.path_A_segments.Main
import Generated.SWTables.path_A_sib_alt5_h12.Main
import Generated.SWTables.path_A_sib_bottom.Main
import Generated.SWTables.path_A_sib_center_replies.Main
import Generated.SWTables.path_A_sib_double_tower.Main
import Generated.SWTables.path_A_sib_last_pair.Main
import Generated.SWTables.path_A_sib_ports_east_h10.Main
import Generated.SWTables.path_A_sib_ports_west_h10.Main
import Generated.SWTables.path_A_sib_ports_west_h12.Main
import Generated.SWTables.path_A_sib_spine.Main
import Generated.SWTables.path_A_sib_support.Main
import Generated.SWTables.path_A_sib_tip14.Main
import Generated.SWTables.path_A_sib_wing.Main
import Generated.SWTables.path_A_sib_witness.Main
import Generated.SWTables.path_E_upper.Main
namespace PairLeaf180.AllEven.Generated.Witness22
open PairLeaf180.AllEven
open PairLeaf180.AllEven.FastHybridWitness
set_option maxRecDepth 48000
set_option maxHeartbeats 0
noncomputable def tables : Array TableFile := #[PairLeaf180.AllEven.Generated.SWTables.gap4_r34_W12_BWB.win.file, PairLeaf180.AllEven.Generated.SWTables.gap6_r2234_W12_BWB.win.file, PairLeaf180.AllEven.Generated.SWTables.gap7_r2234_W12_BBWBWBWBW.win.file, PairLeaf180.AllEven.Generated.SWTables.gap_A1_H12_BW_BBWBWBW.win.file, PairLeaf180.AllEven.Generated.SWTables.gap_r22_B8.win.file, PairLeaf180.AllEven.Generated.SWTables.gap_r34_W12_BWB.win.file, PairLeaf180.AllEven.Generated.SWTables.gap_trace_10_B_B.win.file, PairLeaf180.AllEven.Generated.SWTables.op34_upB8_m2_parent.win.file, PairLeaf180.AllEven.Generated.SWTables.pathC_upstream.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_inner_h8.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_junction_01.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_middle_01.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_middle_02.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_middle_03.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_middle_04.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_spine_01.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_spine_02.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_spine_03.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_spine_04.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_spine_05.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_tail_c1_h8.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_upper_01.win.file, PairLeaf180.AllEven.Generated.SWTables.pathD_upper_02.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_end.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_segments.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_alt5_h12.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_bottom.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_center_replies.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_double_tower.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_last_pair.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_east_h10.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_west_h10.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_west_h12.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_spine.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_support.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_tip14.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_wing.win.file, PairLeaf180.AllEven.Generated.SWTables.path_A_sib_witness.win.file, PairLeaf180.AllEven.Generated.SWTables.path_E_upper.win.file]
theorem bound : Bound views tables := by
  apply boundOf (by rfl)
  intro ⟨i,hi⟩
  change i < 39 at hi
  match i,hi with
  | 0,_ => exact binding0
  | 1,_ => exact binding1
  | 2,_ => exact binding2
  | 3,_ => exact binding3
  | 4,_ => exact binding4
  | 5,_ => exact binding5
  | 6,_ => exact binding6
  | 7,_ => exact binding7
  | 8,_ => exact binding8
  | 9,_ => exact binding9
  | 10,_ => exact binding10
  | 11,_ => exact binding11
  | 12,_ => exact binding12
  | 13,_ => exact binding13
  | 14,_ => exact binding14
  | 15,_ => exact binding15
  | 16,_ => exact binding16
  | 17,_ => exact binding17
  | 18,_ => exact binding18
  | 19,_ => exact binding19
  | 20,_ => exact binding20
  | 21,_ => exact binding21
  | 22,_ => exact binding22
  | 23,_ => exact binding23
  | 24,_ => exact binding24
  | 25,_ => exact binding25
  | 26,_ => exact binding26
  | 27,_ => exact binding27
  | 28,_ => exact binding28
  | 29,_ => exact binding29
  | 30,_ => exact binding30
  | 31,_ => exact binding31
  | 32,_ => exact binding32
  | 33,_ => exact binding33
  | 34,_ => exact binding34
  | 35,_ => exact binding35
  | 36,_ => exact binding36
  | 37,_ => exact binding37
  | 38,_ => exact binding38
  | k+39, h => omega
theorem tables_checked : (file tables).tablesChecked=true := by
  apply IndexedHybridFile.tablesChecked_of
  intro ⟨i,hi⟩
  change i < 39 at hi
  match i,hi with
  | 0,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap4_r34_W12_BWB.win.checked
  | 1,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap6_r2234_W12_BWB.win.checked
  | 2,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap7_r2234_W12_BBWBWBWBW.win.checked
  | 3,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap_A1_H12_BW_BBWBWBW.win.checked
  | 4,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap_r22_B8.win.checked
  | 5,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap_r34_W12_BWB.win.checked
  | 6,_ => exact PairLeaf180.AllEven.Generated.SWTables.gap_trace_10_B_B.win.checked
  | 7,_ => exact PairLeaf180.AllEven.Generated.SWTables.op34_upB8_m2_parent.win.checked
  | 8,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathC_upstream.win.checked
  | 9,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_inner_h8.win.checked
  | 10,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_junction_01.win.checked
  | 11,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_middle_01.win.checked
  | 12,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_middle_02.win.checked
  | 13,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_middle_03.win.checked
  | 14,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_middle_04.win.checked
  | 15,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_spine_01.win.checked
  | 16,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_spine_02.win.checked
  | 17,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_spine_03.win.checked
  | 18,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_spine_04.win.checked
  | 19,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_spine_05.win.checked
  | 20,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_tail_c1_h8.win.checked
  | 21,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_upper_01.win.checked
  | 22,_ => exact PairLeaf180.AllEven.Generated.SWTables.pathD_upper_02.win.checked
  | 23,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_end.win.checked
  | 24,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_segments.win.checked
  | 25,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_alt5_h12.win.checked
  | 26,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_bottom.win.checked
  | 27,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_center_replies.win.checked
  | 28,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_double_tower.win.checked
  | 29,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_last_pair.win.checked
  | 30,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_east_h10.win.checked
  | 31,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_west_h10.win.checked
  | 32,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_ports_west_h12.win.checked
  | 33,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_spine.win.checked
  | 34,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_support.win.checked
  | 35,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_tip14.win.checked
  | 36,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_wing.win.checked
  | 37,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_A_sib_witness.win.checked
  | 38,_ => exact PairLeaf180.AllEven.Generated.SWTables.path_E_upper.win.checked
  | k+39, h => omega
theorem checked : (file tables).check=true := assembled tables bound tables_checked
theorem win (m : Nat) (hm : 4 ≤ m) : SW.WWin false (root22 (2*m)) := win_of_check tables checked m hm
#print axioms checked
#print axioms win
end PairLeaf180.AllEven.Generated.Witness22

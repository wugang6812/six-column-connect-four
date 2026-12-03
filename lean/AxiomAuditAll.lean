/-
  AxiomAuditAll.lean
  Axiom audit for the complete C4W6 PairLeaf180 + S-W Closure Lean 4 suite (v4.34.0-rc2).
  Verifies all top-level theorems depend solely on standard Lean axioms
  (propext, Classical.choice, Quot.sound).
-/

import CounterexampleQ20
import ShapeLattice
import AirMonotonicity
import ClippingTheorem
import GlobalStretch
import GapTransport
import MoveTransferBPrime
import PairLeafEncoding
import TheoremSWComplete

#print axioms PairLeaf180.q20_refutes_unconditional_pairleaf
#print axioms PairLeaf180.minShape_valid
#print axioms PairLeaf180.maxShape_valid
#print axioms PairLeaf180.air_monotonicity
#print axioms PairLeaf180.clipping_half_plus_16_iff
#print axioms PairLeaf180.clipping_full_plus_16_iff
#print axioms PairLeaf180.exists_matching_clipping_iff
#print axioms PairLeaf180.global_lemma_A
#print axioms PairLeaf180.clearG_no_marks_in_band
#print axioms PairLeaf180.global_shape_envelope_valid
#print axioms PairLeaf180.clearG_after_play_of_ne
#print axioms PairLeaf180.play_stretch_commute
#print axioms PairLeaf180.clearG_after_prestretch_play
#print axioms PairLeaf180.SW.cone_series
#print axioms PairLeaf180.SW.sorted_cone
#print axioms PairLeaf180.SW.common_cut_in_cone
#print axioms PairLeaf180.SW.constantSmall_cone
#print axioms PairLeaf180.SW.four_cone
#print axioms PairLeaf180.SW.physical_move_series
#print axioms PairLeaf180.SW.retain_or_discard
#print axioms PairLeaf180.SW.live_wide_gap_distinct_colors
#print axioms PairLeaf180.SW.move_transfer_bprime
#print axioms PairLeaf180.SW.finite_table_sound
#print axioms PairLeaf180.pairleaf_encoding_iff
#print axioms PairLeaf180.full_cone_pairleaf_soundness
#print axioms PairLeaf180.full_cone_pairleaf_soundness_conservative

#print axioms PairLeaf180.Complete.board6ToPos_stacks
#print axioms PairLeaf180.Complete.board6ToPos_posToBoard6
#print axioms PairLeaf180.Complete.posToBoard6_board6ToPos
#print axioms PairLeaf180.Complete.board6_roundtrip_stoneB
#print axioms PairLeaf180.Complete.board6_roundtrip_iff
#print axioms PairLeaf180.Complete.board6_roundtrip_counterexample
#print axioms PairLeaf180.Complete.board6ToPos_collision
#print axioms PairLeaf180.Complete.posToBoard6_canonical
#print axioms PairLeaf180.Complete.board6_pos_bridge
#print axioms PairLeaf180.Complete.pairleaf_implies_wwin
#print axioms PairLeaf180.Complete.seriesBoard_canonical
#print axioms PairLeaf180.Complete.finite_box_leaf_certificate
#print axioms PairLeaf180.Complete.full_cone_pairleaf_wwin
#print axioms PairLeaf180.Complete.mirror_invol
#print axioms PairLeaf180.Complete.mirror_four
#print axioms PairLeaf180.Complete.mirror_free
#print axioms PairLeaf180.Complete.mirror_play
#print axioms PairLeaf180.Complete.mirror_allowed
#print axioms PairLeaf180.Complete.mirror_cone
#print axioms PairLeaf180.Complete.mirror_variant
#print axioms PairLeaf180.Complete.mirror_wwin
#print axioms PairLeaf180.Complete.representative_table_sw_sound

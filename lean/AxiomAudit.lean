/-
  AxiomAudit.lean
  Imports all four PairLeaf 180 modules and prints the exact axioms used by every
  top-level theorem (`propext`, `Classical.choice`, `Quot.sound`).
-/

import CounterexampleQ20
import ShapeLattice
import AirMonotonicity
import ClippingTheorem

open PairLeaf180

#print axioms p20_live
#print axioms p20_is_pairleaf
#print axioms q20_live
#print axioms q20_is_admissible_stretch
#print axioms q20_not_pairleaf
#print axioms q20_black_16_move_win
#print axioms q20_refutes_unconditional_pairleaf

#print axioms adjacent_marks_compatible
#print axioms minShape_le_maxShape
#print axioms minMax_col_swap
#print axioms minShape_valid
#print axioms maxShape_valid

#print axioms air_monotonicity

#print axioms clipping_preserves_anchor_mod2
#print axioms clipping_preserves_anchor_diff
#print axioms clipping_forall_exists_iff
#print axioms clipping_half_plus_16_iff
#print axioms clipping_full_plus_16_iff
#print axioms exists_matching_clipping_iff

import SWTableChecker

namespace PairLeaf180.MidCut
open SW
open AllEven (allowedRanks mem_allowedRanks)

theorem cone_first_step {p q : Pos} :
    Cone p q ↔ q = p ∨ ∃ k ∈ allowedRanks p, Cone (stretch p k) q := by
  constructor
  · intro path
    cases path with
    | base => exact Or.inl rfl
    | step k hk tail => exact Or.inr ⟨k, mem_allowedRanks.mpr hk, tail⟩
  · rintro (rfl | ⟨k, hk, tail⟩)
    · exact .base _
    · exact .step k (mem_allowedRanks.mp hk) tail

theorem cone_split_win {p : Pos} {turn : Bool} (base : WWin turn p)
    (steps : ∀ k ∈ allowedRanks p, ∀ r, Cone (stretch p k) r → WWin turn r) :
    ∀ r, Cone p r → WWin turn r := by
  intro r hr
  rcases cone_first_step.mp hr with rfl | ⟨k, hk, tail⟩
  · exact base
  · exact steps k hk r tail

#print axioms cone_first_step
#print axioms cone_split_win
end PairLeaf180.MidCut

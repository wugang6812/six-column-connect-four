import Generated.Witness14.Main
import Generated.Witness22.Main
import Generated.W6x4Z.Main
import Generated.W6x6Z.Main
import Empty6x2Refutation
import OpeningGlue

namespace PairLeaf180.AllEven.W5

theorem root14 : ∀ m : Nat, 4 ≤ m → SW.WWin false (root14 (2*m)) :=
  Generated.Witness14.win
theorem root22 : ∀ m : Nat, 4 ≤ m → SW.WWin false (root22 (2*m)) :=
  Generated.Witness22.win

theorem characterizationOfRoot34
    (win34 : ∀ m : Nat, 4 ≤ m → SW.WWin false (root34 (2*m))) :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2*m))) := by
  refine ⟨c4w6_empty_6x2_not_wwin, ?_⟩
  intro m hm
  by_cases h2 : m = 2
  · subst m
    exact GenH4.h4_empty_win
  by_cases h3 : m = 3
  · subst m
    exact GenH6.h6_empty_win
  have h4 : 4 ≤ m := by omega
  apply opening_all_even_of_roots (by omega) (by omega)
  exact ⟨root14 m h4, root22 m h4, win34 m h4⟩

#check Generated.Witness14.win
#check Generated.Witness22.win
#print axioms Generated.Witness14.checked
#print axioms Generated.Witness14.win
#print axioms Generated.Witness22.checked
#print axioms Generated.Witness22.win
#print axioms characterizationOfRoot34
end PairLeaf180.AllEven.W5

import Empty6x2Refutation
import Generated.W6x4Z.Main
import Generated.W6x6Z.Main
import OpeningGlue
import Generated.Witness14.Main
import Generated.Witness22.Main
import Generated.Witness34.Main

namespace PairLeaf180.AllEven

/-- Second player (White) wins 6-column Connect Four for every even board height `H = 2 * m ≥ 4`. -/
theorem c4w6_all_even_hge4 (m : Nat) (hm : 2 ≤ m) : SW.WWin false (emptyPos (2 * m)) := by
  by_cases h2 : m = 2
  · subst h2
    exact GenH4.h4_empty_win
  · by_cases h3 : m = 3
    · subst h3
      exact GenH6.h6_empty_win
    · have hm4 : 4 ≤ m := by omega
      refine opening_all_even_of_roots (by omega : 8 ≤ 2 * m) (by omega : (2 * m) % 2 = 0) ?_
      exact ⟨Generated.Witness14.win m hm4,
             Generated.Witness22.win m hm4,
             Generated.Witness34.win m hm4⟩

/-- Complete characterization of 6-column Connect Four at all even heights `2 * m` (`m ≥ 1`):
    height 2 is refuted (`¬ WWin false (emptyPos 2)`), and every even height `2 * m ≥ 4`
    is a forced win for the second player (`WWin false (emptyPos (2 * m))`). -/
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m))) :=
  ⟨c4w6_empty_6x2_not_wwin, c4w6_all_even_hge4⟩

end PairLeaf180.AllEven

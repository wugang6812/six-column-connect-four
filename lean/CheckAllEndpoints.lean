import C4W6AllEvenWin
import C4W6AllOddWinUnconditional
import H5Draw
import RuleAudit
import SixColumnsInfinite_PureCore

/-! Unified endpoint check combining the full six-column Connect Four positive-height
    three-way classification (`H ≥ 1`) with the ceiling-free infinite strip (`6 × ∞`):
      - `H ∈ {1, 2, 3, 5}`: strict draw (`¬ BWin ∧ ¬ WWin`)
      - even `H ≥ 4`: forced second-player (White) win (`WWin ∧ ¬ BWin`)
      - odd `H ≥ 7`: forced first-player (Black) win (`BWin ∧ ¬ WWin`)
      - `6 × ∞`: draw (`C4W6Inf.six_columns_inf_draw`) -/

namespace CheckAllEndpoints
open PairLeaf180.SW C4W6OddWin

/-- Complete unconditional three-way classification of six-column Connect Four
    across all positive finite heights `H ≥ 1`. -/
theorem c4w6_all_positive_heights :
    ∀ H : Nat, 1 ≤ H →
      (H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 5 → ¬ BWin false (emptyPos H) ∧ ¬ WWin false (emptyPos H)) ∧
      (H % 2 = 0 ∧ 4 ≤ H → WWin false (emptyPos H) ∧ ¬ BWin false (emptyPos H)) ∧
      (H % 2 = 1 ∧ 7 ≤ H → BWin false (emptyPos H) ∧ ¬ WWin false (emptyPos H)) := by
  intro H _
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact SmallDrawsAll.1
    · exact SmallDrawsAll.2.1
    · exact SmallDrawsAll.2.2.1
    · exact SmallDrawsAll.2.2.2
  · rintro ⟨heven, hge⟩
    have hEq : H = 2 * (H / 2) := by omega
    have hw : WWin false (emptyPos H) := by
      rw [hEq, Landing.sameEmpty]
      exact PairLeaf180.AllEven.c4w6_all_even_hge4 (H / 2) (by omega)
    exact ⟨hw, fun hb => Landing.exclusive hb hw⟩
  · rintro ⟨hodd, hge⟩
    have hEq : H = 2 * (H / 2) + 1 := by omega
    have hb : BWin false (emptyPos H) := by
      rw [hEq]
      exact c4w6_all_odd_hge7_unconditional (H / 2) (by omega)
    exact ⟨hb, Landing.exclusive hb⟩

#print axioms PairLeaf180.AllEven.c4w6_all_even_characterization
#print axioms C4W6OddWin.c4w6_all_odd_win_iff_unconditional
#print axioms SmallDrawsAll
#print axioms CheckAllEndpoints.c4w6_all_positive_heights
#print axioms C4W6Inf.six_columns_inf_draw
#print axioms C4W6Inf.six_columns_inf_neither_wins
#print axioms C4W6Inf.winForInf_empty_embeds

end CheckAllEndpoints

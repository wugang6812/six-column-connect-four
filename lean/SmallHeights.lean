import OddOpeningGlue
import Empty6x2Refutation

namespace Landing
theorem draw2 : (¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 2)) ∧
    (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 2)) :=
  ⟨C4W6OddWin.not_bwin_empty_of_h_le_3 (by decide), PairLeaf180.AllEven.c4w6_empty_6x2_not_wwin⟩
end Landing

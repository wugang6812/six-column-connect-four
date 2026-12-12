/- Master RowTree file for 6x5 White defense (`defendH5File`). -/
import DefendH5Data.S00
import DefendH5Data.S01
import DefendH5Data.S02
import DefendH5Data.S03

namespace C4W6OddWin.DefendH5Data

def defendH5File : FiniteDefenseFile :=
  ⟨10937, (.fork (.fork tree_S00 tree_S01) (.fork tree_S02 tree_S03))⟩

end C4W6OddWin.DefendH5Data

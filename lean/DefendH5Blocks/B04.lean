import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B04_ok : defendH5File.checkBlock 2736 684 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

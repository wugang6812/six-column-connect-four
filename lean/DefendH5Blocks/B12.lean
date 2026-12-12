import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B12_ok : defendH5File.checkBlock 8205 683 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

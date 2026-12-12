import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B15_ok : defendH5File.checkBlock 10254 683 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

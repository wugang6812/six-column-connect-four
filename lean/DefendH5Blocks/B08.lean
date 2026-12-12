import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B08_ok : defendH5File.checkBlock 5472 684 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

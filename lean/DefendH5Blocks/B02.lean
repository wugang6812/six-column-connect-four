import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B02_ok : defendH5File.checkBlock 1368 684 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

import DefendH5Data

namespace C4W6OddWin.DefendH5Blocks
open C4W6OddWin.DefendH5Data

theorem B06_ok : defendH5File.checkBlock 4104 684 = true := by decide +kernel

end C4W6OddWin.DefendH5Blocks

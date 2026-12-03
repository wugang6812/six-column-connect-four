import Generated.W6x4Z.Top

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem c12_ok : treeAllOK checkFn c12 = true := by decide +kernel
theorem c13_ok : treeAllOK checkFn c13 = true := by decide +kernel
theorem c14_ok : treeAllOK checkFn c14 = true := by decide +kernel
theorem c15_ok : treeAllOK checkFn c15 = true := by decide +kernel

end PairLeaf180.AllEven.GenH4

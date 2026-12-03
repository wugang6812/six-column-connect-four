import Generated.W6x4Z.Top

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem c4_ok : treeAllOK checkFn c4 = true := by decide +kernel
theorem c5_ok : treeAllOK checkFn c5 = true := by decide +kernel
theorem c6_ok : treeAllOK checkFn c6 = true := by decide +kernel
theorem c7_ok : treeAllOK checkFn c7 = true := by decide +kernel

end PairLeaf180.AllEven.GenH4

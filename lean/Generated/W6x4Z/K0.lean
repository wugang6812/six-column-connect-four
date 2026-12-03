import Generated.W6x4Z.Top

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem c0_ok : treeAllOK checkFn c0 = true := by decide +kernel
theorem c1_ok : treeAllOK checkFn c1 = true := by decide +kernel
theorem c2_ok : treeAllOK checkFn c2 = true := by decide +kernel
theorem c3_ok : treeAllOK checkFn c3 = true := by decide +kernel

end PairLeaf180.AllEven.GenH4

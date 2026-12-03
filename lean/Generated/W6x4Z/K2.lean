import Generated.W6x4Z.Top

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem c8_ok : treeAllOK checkFn c8 = true := by decide +kernel
theorem c9_ok : treeAllOK checkFn c9 = true := by decide +kernel
theorem c10_ok : treeAllOK checkFn c10 = true := by decide +kernel
theorem c11_ok : treeAllOK checkFn c11 = true := by decide +kernel

end PairLeaf180.AllEven.GenH4

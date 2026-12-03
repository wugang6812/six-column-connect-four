import Generated.W6x4Z.K0
import Generated.W6x4Z.K1
import Generated.W6x4Z.K2
import Generated.W6x4Z.K3

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem n0_ok : treeAllOK checkFn n0 = true := treeAllOK_node (by decide +kernel) c0_ok c1_ok
theorem n1_ok : treeAllOK checkFn n1 = true := treeAllOK_node (by decide +kernel) c2_ok c3_ok
theorem n2_ok : treeAllOK checkFn n2 = true := treeAllOK_node (by decide +kernel) n0_ok n1_ok
theorem n3_ok : treeAllOK checkFn n3 = true := treeAllOK_node (by decide +kernel) c4_ok c5_ok
theorem n4_ok : treeAllOK checkFn n4 = true := treeAllOK_node (by decide +kernel) c6_ok c7_ok
theorem n5_ok : treeAllOK checkFn n5 = true := treeAllOK_node (by decide +kernel) n3_ok n4_ok
theorem n6_ok : treeAllOK checkFn n6 = true := treeAllOK_node (by decide +kernel) n2_ok n5_ok
theorem n7_ok : treeAllOK checkFn n7 = true := treeAllOK_node (by decide +kernel) c8_ok c9_ok
theorem n8_ok : treeAllOK checkFn n8 = true := treeAllOK_node (by decide +kernel) c10_ok c11_ok
theorem n9_ok : treeAllOK checkFn n9 = true := treeAllOK_node (by decide +kernel) n7_ok n8_ok
theorem n10_ok : treeAllOK checkFn n10 = true := treeAllOK_node (by decide +kernel) c12_ok c13_ok
theorem n11_ok : treeAllOK checkFn n11 = true := treeAllOK_node (by decide +kernel) c14_ok c15_ok
theorem n12_ok : treeAllOK checkFn n12 = true := treeAllOK_node (by decide +kernel) n10_ok n11_ok
theorem n13_ok : treeAllOK checkFn n13 = true := treeAllOK_node (by decide +kernel) n9_ok n12_ok
theorem n14_ok : treeAllOK checkFn n14 = true := treeAllOK_node (by decide +kernel) n6_ok n13_ok

theorem tree_ok : treeAllOK checkFn t = true := n14_ok


theorem h4_empty_win : SW.WWin false (emptyPos 4) :=
  stage3_empty_sw_wwin (answers := openingReplies 2 3 3) tree_ok (by decide +kernel)
#print axioms h4_empty_win
end PairLeaf180.AllEven.GenH4

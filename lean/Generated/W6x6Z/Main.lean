import Generated.W6x6Z.K0
import Generated.W6x6Z.K1
import Generated.W6x6Z.K2
import Generated.W6x6Z.K3
import Generated.W6x6Z.K4
import Generated.W6x6Z.K5
import Generated.W6x6Z.K6
import Generated.W6x6Z.K7
import Generated.W6x6Z.K8
import Generated.W6x6Z.K9
import Generated.W6x6Z.K10
import Generated.W6x6Z.K11
import Generated.W6x6Z.K12
import Generated.W6x6Z.K13
import Generated.W6x6Z.K14
import Generated.W6x6Z.K15
import Generated.W6x6Z.K16
import Generated.W6x6Z.K17
import Generated.W6x6Z.K18
import Generated.W6x6Z.K19
import Generated.W6x6Z.K20
import Generated.W6x6Z.K21
import Generated.W6x6Z.K22
import Generated.W6x6Z.K23
import Generated.W6x6Z.K24
import Generated.W6x6Z.K25
import Generated.W6x6Z.K26
import Generated.W6x6Z.K27
import Generated.W6x6Z.K28
import Generated.W6x6Z.K29
import Generated.W6x6Z.K30
import Generated.W6x6Z.K31
import Generated.W6x6Z.K32
import Generated.W6x6Z.K33
import Generated.W6x6Z.K34
import Generated.W6x6Z.K35
import Generated.W6x6Z.K36
import Generated.W6x6Z.K37
import Generated.W6x6Z.K38
import Generated.W6x6Z.K39
import Generated.W6x6Z.K40
import Generated.W6x6Z.K41
import Generated.W6x6Z.K42
import Generated.W6x6Z.K43
import Generated.W6x6Z.K44
import Generated.W6x6Z.K45
import Generated.W6x6Z.K46
import Generated.W6x6Z.K47
import Generated.W6x6Z.K48
import Generated.W6x6Z.K49
import Generated.W6x6Z.K50
import Generated.W6x6Z.K51
import Generated.W6x6Z.K52
import Generated.W6x6Z.K53
import Generated.W6x6Z.K54
import Generated.W6x6Z.K55
import Generated.W6x6Z.K56
import Generated.W6x6Z.K57
import Generated.W6x6Z.K58
import Generated.W6x6Z.K59
import Generated.W6x6Z.K60
import Generated.W6x6Z.K61
import Generated.W6x6Z.K62
import Generated.W6x6Z.K63

namespace PairLeaf180.AllEven.GenH6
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
theorem n15_ok : treeAllOK checkFn n15 = true := treeAllOK_node (by decide +kernel) c16_ok c17_ok
theorem n16_ok : treeAllOK checkFn n16 = true := treeAllOK_node (by decide +kernel) c18_ok c19_ok
theorem n17_ok : treeAllOK checkFn n17 = true := treeAllOK_node (by decide +kernel) n15_ok n16_ok
theorem n18_ok : treeAllOK checkFn n18 = true := treeAllOK_node (by decide +kernel) c20_ok c21_ok
theorem n19_ok : treeAllOK checkFn n19 = true := treeAllOK_node (by decide +kernel) c22_ok c23_ok
theorem n20_ok : treeAllOK checkFn n20 = true := treeAllOK_node (by decide +kernel) n18_ok n19_ok
theorem n21_ok : treeAllOK checkFn n21 = true := treeAllOK_node (by decide +kernel) n17_ok n20_ok
theorem n22_ok : treeAllOK checkFn n22 = true := treeAllOK_node (by decide +kernel) c24_ok c25_ok
theorem n23_ok : treeAllOK checkFn n23 = true := treeAllOK_node (by decide +kernel) c26_ok c27_ok
theorem n24_ok : treeAllOK checkFn n24 = true := treeAllOK_node (by decide +kernel) n22_ok n23_ok
theorem n25_ok : treeAllOK checkFn n25 = true := treeAllOK_node (by decide +kernel) c28_ok c29_ok
theorem n26_ok : treeAllOK checkFn n26 = true := treeAllOK_node (by decide +kernel) c30_ok c31_ok
theorem n27_ok : treeAllOK checkFn n27 = true := treeAllOK_node (by decide +kernel) n25_ok n26_ok
theorem n28_ok : treeAllOK checkFn n28 = true := treeAllOK_node (by decide +kernel) n24_ok n27_ok
theorem n29_ok : treeAllOK checkFn n29 = true := treeAllOK_node (by decide +kernel) n21_ok n28_ok
theorem n30_ok : treeAllOK checkFn n30 = true := treeAllOK_node (by decide +kernel) n14_ok n29_ok
theorem n31_ok : treeAllOK checkFn n31 = true := treeAllOK_node (by decide +kernel) c32_ok c33_ok
theorem n32_ok : treeAllOK checkFn n32 = true := treeAllOK_node (by decide +kernel) c34_ok c35_ok
theorem n33_ok : treeAllOK checkFn n33 = true := treeAllOK_node (by decide +kernel) n31_ok n32_ok
theorem n34_ok : treeAllOK checkFn n34 = true := treeAllOK_node (by decide +kernel) c36_ok c37_ok
theorem n35_ok : treeAllOK checkFn n35 = true := treeAllOK_node (by decide +kernel) c38_ok c39_ok
theorem n36_ok : treeAllOK checkFn n36 = true := treeAllOK_node (by decide +kernel) n34_ok n35_ok
theorem n37_ok : treeAllOK checkFn n37 = true := treeAllOK_node (by decide +kernel) n33_ok n36_ok
theorem n38_ok : treeAllOK checkFn n38 = true := treeAllOK_node (by decide +kernel) c40_ok c41_ok
theorem n39_ok : treeAllOK checkFn n39 = true := treeAllOK_node (by decide +kernel) c42_ok c43_ok
theorem n40_ok : treeAllOK checkFn n40 = true := treeAllOK_node (by decide +kernel) n38_ok n39_ok
theorem n41_ok : treeAllOK checkFn n41 = true := treeAllOK_node (by decide +kernel) c44_ok c45_ok
theorem n42_ok : treeAllOK checkFn n42 = true := treeAllOK_node (by decide +kernel) c46_ok c47_ok
theorem n43_ok : treeAllOK checkFn n43 = true := treeAllOK_node (by decide +kernel) n41_ok n42_ok
theorem n44_ok : treeAllOK checkFn n44 = true := treeAllOK_node (by decide +kernel) n40_ok n43_ok
theorem n45_ok : treeAllOK checkFn n45 = true := treeAllOK_node (by decide +kernel) n37_ok n44_ok
theorem n46_ok : treeAllOK checkFn n46 = true := treeAllOK_node (by decide +kernel) c48_ok c49_ok
theorem n47_ok : treeAllOK checkFn n47 = true := treeAllOK_node (by decide +kernel) c50_ok c51_ok
theorem n48_ok : treeAllOK checkFn n48 = true := treeAllOK_node (by decide +kernel) n46_ok n47_ok
theorem n49_ok : treeAllOK checkFn n49 = true := treeAllOK_node (by decide +kernel) c52_ok c53_ok
theorem n50_ok : treeAllOK checkFn n50 = true := treeAllOK_node (by decide +kernel) c54_ok c55_ok
theorem n51_ok : treeAllOK checkFn n51 = true := treeAllOK_node (by decide +kernel) n49_ok n50_ok
theorem n52_ok : treeAllOK checkFn n52 = true := treeAllOK_node (by decide +kernel) n48_ok n51_ok
theorem n53_ok : treeAllOK checkFn n53 = true := treeAllOK_node (by decide +kernel) c56_ok c57_ok
theorem n54_ok : treeAllOK checkFn n54 = true := treeAllOK_node (by decide +kernel) c58_ok c59_ok
theorem n55_ok : treeAllOK checkFn n55 = true := treeAllOK_node (by decide +kernel) n53_ok n54_ok
theorem n56_ok : treeAllOK checkFn n56 = true := treeAllOK_node (by decide +kernel) c60_ok c61_ok
theorem n57_ok : treeAllOK checkFn n57 = true := treeAllOK_node (by decide +kernel) c62_ok c63_ok
theorem n58_ok : treeAllOK checkFn n58 = true := treeAllOK_node (by decide +kernel) n56_ok n57_ok
theorem n59_ok : treeAllOK checkFn n59 = true := treeAllOK_node (by decide +kernel) n55_ok n58_ok
theorem n60_ok : treeAllOK checkFn n60 = true := treeAllOK_node (by decide +kernel) n52_ok n59_ok
theorem n61_ok : treeAllOK checkFn n61 = true := treeAllOK_node (by decide +kernel) n45_ok n60_ok
theorem n62_ok : treeAllOK checkFn n62 = true := treeAllOK_node (by decide +kernel) n30_ok n61_ok
theorem n63_ok : treeAllOK checkFn n63 = true := treeAllOK_node (by decide +kernel) c64_ok c65_ok
theorem n64_ok : treeAllOK checkFn n64 = true := treeAllOK_node (by decide +kernel) c66_ok c67_ok
theorem n65_ok : treeAllOK checkFn n65 = true := treeAllOK_node (by decide +kernel) n63_ok n64_ok
theorem n66_ok : treeAllOK checkFn n66 = true := treeAllOK_node (by decide +kernel) c68_ok c69_ok
theorem n67_ok : treeAllOK checkFn n67 = true := treeAllOK_node (by decide +kernel) c70_ok c71_ok
theorem n68_ok : treeAllOK checkFn n68 = true := treeAllOK_node (by decide +kernel) n66_ok n67_ok
theorem n69_ok : treeAllOK checkFn n69 = true := treeAllOK_node (by decide +kernel) n65_ok n68_ok
theorem n70_ok : treeAllOK checkFn n70 = true := treeAllOK_node (by decide +kernel) c72_ok c73_ok
theorem n71_ok : treeAllOK checkFn n71 = true := treeAllOK_node (by decide +kernel) c74_ok c75_ok
theorem n72_ok : treeAllOK checkFn n72 = true := treeAllOK_node (by decide +kernel) n70_ok n71_ok
theorem n73_ok : treeAllOK checkFn n73 = true := treeAllOK_node (by decide +kernel) c76_ok c77_ok
theorem n74_ok : treeAllOK checkFn n74 = true := treeAllOK_node (by decide +kernel) c78_ok c79_ok
theorem n75_ok : treeAllOK checkFn n75 = true := treeAllOK_node (by decide +kernel) n73_ok n74_ok
theorem n76_ok : treeAllOK checkFn n76 = true := treeAllOK_node (by decide +kernel) n72_ok n75_ok
theorem n77_ok : treeAllOK checkFn n77 = true := treeAllOK_node (by decide +kernel) n69_ok n76_ok
theorem n78_ok : treeAllOK checkFn n78 = true := treeAllOK_node (by decide +kernel) c80_ok c81_ok
theorem n79_ok : treeAllOK checkFn n79 = true := treeAllOK_node (by decide +kernel) c82_ok c83_ok
theorem n80_ok : treeAllOK checkFn n80 = true := treeAllOK_node (by decide +kernel) n78_ok n79_ok
theorem n81_ok : treeAllOK checkFn n81 = true := treeAllOK_node (by decide +kernel) c84_ok c85_ok
theorem n82_ok : treeAllOK checkFn n82 = true := treeAllOK_node (by decide +kernel) c86_ok c87_ok
theorem n83_ok : treeAllOK checkFn n83 = true := treeAllOK_node (by decide +kernel) n81_ok n82_ok
theorem n84_ok : treeAllOK checkFn n84 = true := treeAllOK_node (by decide +kernel) n80_ok n83_ok
theorem n85_ok : treeAllOK checkFn n85 = true := treeAllOK_node (by decide +kernel) c88_ok c89_ok
theorem n86_ok : treeAllOK checkFn n86 = true := treeAllOK_node (by decide +kernel) c90_ok c91_ok
theorem n87_ok : treeAllOK checkFn n87 = true := treeAllOK_node (by decide +kernel) n85_ok n86_ok
theorem n88_ok : treeAllOK checkFn n88 = true := treeAllOK_node (by decide +kernel) c92_ok c93_ok
theorem n89_ok : treeAllOK checkFn n89 = true := treeAllOK_node (by decide +kernel) c94_ok c95_ok
theorem n90_ok : treeAllOK checkFn n90 = true := treeAllOK_node (by decide +kernel) n88_ok n89_ok
theorem n91_ok : treeAllOK checkFn n91 = true := treeAllOK_node (by decide +kernel) n87_ok n90_ok
theorem n92_ok : treeAllOK checkFn n92 = true := treeAllOK_node (by decide +kernel) n84_ok n91_ok
theorem n93_ok : treeAllOK checkFn n93 = true := treeAllOK_node (by decide +kernel) n77_ok n92_ok
theorem n94_ok : treeAllOK checkFn n94 = true := treeAllOK_node (by decide +kernel) c96_ok c97_ok
theorem n95_ok : treeAllOK checkFn n95 = true := treeAllOK_node (by decide +kernel) c98_ok c99_ok
theorem n96_ok : treeAllOK checkFn n96 = true := treeAllOK_node (by decide +kernel) n94_ok n95_ok
theorem n97_ok : treeAllOK checkFn n97 = true := treeAllOK_node (by decide +kernel) c100_ok c101_ok
theorem n98_ok : treeAllOK checkFn n98 = true := treeAllOK_node (by decide +kernel) c102_ok c103_ok
theorem n99_ok : treeAllOK checkFn n99 = true := treeAllOK_node (by decide +kernel) n97_ok n98_ok
theorem n100_ok : treeAllOK checkFn n100 = true := treeAllOK_node (by decide +kernel) n96_ok n99_ok
theorem n101_ok : treeAllOK checkFn n101 = true := treeAllOK_node (by decide +kernel) c104_ok c105_ok
theorem n102_ok : treeAllOK checkFn n102 = true := treeAllOK_node (by decide +kernel) c106_ok c107_ok
theorem n103_ok : treeAllOK checkFn n103 = true := treeAllOK_node (by decide +kernel) n101_ok n102_ok
theorem n104_ok : treeAllOK checkFn n104 = true := treeAllOK_node (by decide +kernel) c108_ok c109_ok
theorem n105_ok : treeAllOK checkFn n105 = true := treeAllOK_node (by decide +kernel) c110_ok c111_ok
theorem n106_ok : treeAllOK checkFn n106 = true := treeAllOK_node (by decide +kernel) n104_ok n105_ok
theorem n107_ok : treeAllOK checkFn n107 = true := treeAllOK_node (by decide +kernel) n103_ok n106_ok
theorem n108_ok : treeAllOK checkFn n108 = true := treeAllOK_node (by decide +kernel) n100_ok n107_ok
theorem n109_ok : treeAllOK checkFn n109 = true := treeAllOK_node (by decide +kernel) c112_ok c113_ok
theorem n110_ok : treeAllOK checkFn n110 = true := treeAllOK_node (by decide +kernel) c114_ok c115_ok
theorem n111_ok : treeAllOK checkFn n111 = true := treeAllOK_node (by decide +kernel) n109_ok n110_ok
theorem n112_ok : treeAllOK checkFn n112 = true := treeAllOK_node (by decide +kernel) c116_ok c117_ok
theorem n113_ok : treeAllOK checkFn n113 = true := treeAllOK_node (by decide +kernel) c118_ok c119_ok
theorem n114_ok : treeAllOK checkFn n114 = true := treeAllOK_node (by decide +kernel) n112_ok n113_ok
theorem n115_ok : treeAllOK checkFn n115 = true := treeAllOK_node (by decide +kernel) n111_ok n114_ok
theorem n116_ok : treeAllOK checkFn n116 = true := treeAllOK_node (by decide +kernel) c120_ok c121_ok
theorem n117_ok : treeAllOK checkFn n117 = true := treeAllOK_node (by decide +kernel) c122_ok c123_ok
theorem n118_ok : treeAllOK checkFn n118 = true := treeAllOK_node (by decide +kernel) n116_ok n117_ok
theorem n119_ok : treeAllOK checkFn n119 = true := treeAllOK_node (by decide +kernel) c124_ok c125_ok
theorem n120_ok : treeAllOK checkFn n120 = true := treeAllOK_node (by decide +kernel) c126_ok c127_ok
theorem n121_ok : treeAllOK checkFn n121 = true := treeAllOK_node (by decide +kernel) n119_ok n120_ok
theorem n122_ok : treeAllOK checkFn n122 = true := treeAllOK_node (by decide +kernel) n118_ok n121_ok
theorem n123_ok : treeAllOK checkFn n123 = true := treeAllOK_node (by decide +kernel) n115_ok n122_ok
theorem n124_ok : treeAllOK checkFn n124 = true := treeAllOK_node (by decide +kernel) n108_ok n123_ok
theorem n125_ok : treeAllOK checkFn n125 = true := treeAllOK_node (by decide +kernel) n93_ok n124_ok
theorem n126_ok : treeAllOK checkFn n126 = true := treeAllOK_node (by decide +kernel) n62_ok n125_ok
theorem n127_ok : treeAllOK checkFn n127 = true := treeAllOK_node (by decide +kernel) c128_ok c129_ok
theorem n128_ok : treeAllOK checkFn n128 = true := treeAllOK_node (by decide +kernel) c130_ok c131_ok
theorem n129_ok : treeAllOK checkFn n129 = true := treeAllOK_node (by decide +kernel) n127_ok n128_ok
theorem n130_ok : treeAllOK checkFn n130 = true := treeAllOK_node (by decide +kernel) c132_ok c133_ok
theorem n131_ok : treeAllOK checkFn n131 = true := treeAllOK_node (by decide +kernel) c134_ok c135_ok
theorem n132_ok : treeAllOK checkFn n132 = true := treeAllOK_node (by decide +kernel) n130_ok n131_ok
theorem n133_ok : treeAllOK checkFn n133 = true := treeAllOK_node (by decide +kernel) n129_ok n132_ok
theorem n134_ok : treeAllOK checkFn n134 = true := treeAllOK_node (by decide +kernel) c136_ok c137_ok
theorem n135_ok : treeAllOK checkFn n135 = true := treeAllOK_node (by decide +kernel) c138_ok c139_ok
theorem n136_ok : treeAllOK checkFn n136 = true := treeAllOK_node (by decide +kernel) n134_ok n135_ok
theorem n137_ok : treeAllOK checkFn n137 = true := treeAllOK_node (by decide +kernel) c140_ok c141_ok
theorem n138_ok : treeAllOK checkFn n138 = true := treeAllOK_node (by decide +kernel) c142_ok c143_ok
theorem n139_ok : treeAllOK checkFn n139 = true := treeAllOK_node (by decide +kernel) n137_ok n138_ok
theorem n140_ok : treeAllOK checkFn n140 = true := treeAllOK_node (by decide +kernel) n136_ok n139_ok
theorem n141_ok : treeAllOK checkFn n141 = true := treeAllOK_node (by decide +kernel) n133_ok n140_ok
theorem n142_ok : treeAllOK checkFn n142 = true := treeAllOK_node (by decide +kernel) c144_ok c145_ok
theorem n143_ok : treeAllOK checkFn n143 = true := treeAllOK_node (by decide +kernel) c146_ok c147_ok
theorem n144_ok : treeAllOK checkFn n144 = true := treeAllOK_node (by decide +kernel) n142_ok n143_ok
theorem n145_ok : treeAllOK checkFn n145 = true := treeAllOK_node (by decide +kernel) c148_ok c149_ok
theorem n146_ok : treeAllOK checkFn n146 = true := treeAllOK_node (by decide +kernel) c150_ok c151_ok
theorem n147_ok : treeAllOK checkFn n147 = true := treeAllOK_node (by decide +kernel) n145_ok n146_ok
theorem n148_ok : treeAllOK checkFn n148 = true := treeAllOK_node (by decide +kernel) n144_ok n147_ok
theorem n149_ok : treeAllOK checkFn n149 = true := treeAllOK_node (by decide +kernel) c152_ok c153_ok
theorem n150_ok : treeAllOK checkFn n150 = true := treeAllOK_node (by decide +kernel) c154_ok c155_ok
theorem n151_ok : treeAllOK checkFn n151 = true := treeAllOK_node (by decide +kernel) n149_ok n150_ok
theorem n152_ok : treeAllOK checkFn n152 = true := treeAllOK_node (by decide +kernel) c156_ok c157_ok
theorem n153_ok : treeAllOK checkFn n153 = true := treeAllOK_node (by decide +kernel) c158_ok c159_ok
theorem n154_ok : treeAllOK checkFn n154 = true := treeAllOK_node (by decide +kernel) n152_ok n153_ok
theorem n155_ok : treeAllOK checkFn n155 = true := treeAllOK_node (by decide +kernel) n151_ok n154_ok
theorem n156_ok : treeAllOK checkFn n156 = true := treeAllOK_node (by decide +kernel) n148_ok n155_ok
theorem n157_ok : treeAllOK checkFn n157 = true := treeAllOK_node (by decide +kernel) n141_ok n156_ok
theorem n158_ok : treeAllOK checkFn n158 = true := treeAllOK_node (by decide +kernel) c160_ok c161_ok
theorem n159_ok : treeAllOK checkFn n159 = true := treeAllOK_node (by decide +kernel) c162_ok c163_ok
theorem n160_ok : treeAllOK checkFn n160 = true := treeAllOK_node (by decide +kernel) n158_ok n159_ok
theorem n161_ok : treeAllOK checkFn n161 = true := treeAllOK_node (by decide +kernel) c164_ok c165_ok
theorem n162_ok : treeAllOK checkFn n162 = true := treeAllOK_node (by decide +kernel) c166_ok c167_ok
theorem n163_ok : treeAllOK checkFn n163 = true := treeAllOK_node (by decide +kernel) n161_ok n162_ok
theorem n164_ok : treeAllOK checkFn n164 = true := treeAllOK_node (by decide +kernel) n160_ok n163_ok
theorem n165_ok : treeAllOK checkFn n165 = true := treeAllOK_node (by decide +kernel) c168_ok c169_ok
theorem n166_ok : treeAllOK checkFn n166 = true := treeAllOK_node (by decide +kernel) c170_ok c171_ok
theorem n167_ok : treeAllOK checkFn n167 = true := treeAllOK_node (by decide +kernel) n165_ok n166_ok
theorem n168_ok : treeAllOK checkFn n168 = true := treeAllOK_node (by decide +kernel) c172_ok c173_ok
theorem n169_ok : treeAllOK checkFn n169 = true := treeAllOK_node (by decide +kernel) c174_ok c175_ok
theorem n170_ok : treeAllOK checkFn n170 = true := treeAllOK_node (by decide +kernel) n168_ok n169_ok
theorem n171_ok : treeAllOK checkFn n171 = true := treeAllOK_node (by decide +kernel) n167_ok n170_ok
theorem n172_ok : treeAllOK checkFn n172 = true := treeAllOK_node (by decide +kernel) n164_ok n171_ok
theorem n173_ok : treeAllOK checkFn n173 = true := treeAllOK_node (by decide +kernel) c176_ok c177_ok
theorem n174_ok : treeAllOK checkFn n174 = true := treeAllOK_node (by decide +kernel) c178_ok c179_ok
theorem n175_ok : treeAllOK checkFn n175 = true := treeAllOK_node (by decide +kernel) n173_ok n174_ok
theorem n176_ok : treeAllOK checkFn n176 = true := treeAllOK_node (by decide +kernel) c180_ok c181_ok
theorem n177_ok : treeAllOK checkFn n177 = true := treeAllOK_node (by decide +kernel) c182_ok c183_ok
theorem n178_ok : treeAllOK checkFn n178 = true := treeAllOK_node (by decide +kernel) n176_ok n177_ok
theorem n179_ok : treeAllOK checkFn n179 = true := treeAllOK_node (by decide +kernel) n175_ok n178_ok
theorem n180_ok : treeAllOK checkFn n180 = true := treeAllOK_node (by decide +kernel) c184_ok c185_ok
theorem n181_ok : treeAllOK checkFn n181 = true := treeAllOK_node (by decide +kernel) c186_ok c187_ok
theorem n182_ok : treeAllOK checkFn n182 = true := treeAllOK_node (by decide +kernel) n180_ok n181_ok
theorem n183_ok : treeAllOK checkFn n183 = true := treeAllOK_node (by decide +kernel) c188_ok c189_ok
theorem n184_ok : treeAllOK checkFn n184 = true := treeAllOK_node (by decide +kernel) c190_ok c191_ok
theorem n185_ok : treeAllOK checkFn n185 = true := treeAllOK_node (by decide +kernel) n183_ok n184_ok
theorem n186_ok : treeAllOK checkFn n186 = true := treeAllOK_node (by decide +kernel) n182_ok n185_ok
theorem n187_ok : treeAllOK checkFn n187 = true := treeAllOK_node (by decide +kernel) n179_ok n186_ok
theorem n188_ok : treeAllOK checkFn n188 = true := treeAllOK_node (by decide +kernel) n172_ok n187_ok
theorem n189_ok : treeAllOK checkFn n189 = true := treeAllOK_node (by decide +kernel) n157_ok n188_ok
theorem n190_ok : treeAllOK checkFn n190 = true := treeAllOK_node (by decide +kernel) c192_ok c193_ok
theorem n191_ok : treeAllOK checkFn n191 = true := treeAllOK_node (by decide +kernel) c194_ok c195_ok
theorem n192_ok : treeAllOK checkFn n192 = true := treeAllOK_node (by decide +kernel) n190_ok n191_ok
theorem n193_ok : treeAllOK checkFn n193 = true := treeAllOK_node (by decide +kernel) c196_ok c197_ok
theorem n194_ok : treeAllOK checkFn n194 = true := treeAllOK_node (by decide +kernel) c198_ok c199_ok
theorem n195_ok : treeAllOK checkFn n195 = true := treeAllOK_node (by decide +kernel) n193_ok n194_ok
theorem n196_ok : treeAllOK checkFn n196 = true := treeAllOK_node (by decide +kernel) n192_ok n195_ok
theorem n197_ok : treeAllOK checkFn n197 = true := treeAllOK_node (by decide +kernel) c200_ok c201_ok
theorem n198_ok : treeAllOK checkFn n198 = true := treeAllOK_node (by decide +kernel) c202_ok c203_ok
theorem n199_ok : treeAllOK checkFn n199 = true := treeAllOK_node (by decide +kernel) n197_ok n198_ok
theorem n200_ok : treeAllOK checkFn n200 = true := treeAllOK_node (by decide +kernel) c204_ok c205_ok
theorem n201_ok : treeAllOK checkFn n201 = true := treeAllOK_node (by decide +kernel) c206_ok c207_ok
theorem n202_ok : treeAllOK checkFn n202 = true := treeAllOK_node (by decide +kernel) n200_ok n201_ok
theorem n203_ok : treeAllOK checkFn n203 = true := treeAllOK_node (by decide +kernel) n199_ok n202_ok
theorem n204_ok : treeAllOK checkFn n204 = true := treeAllOK_node (by decide +kernel) n196_ok n203_ok
theorem n205_ok : treeAllOK checkFn n205 = true := treeAllOK_node (by decide +kernel) c208_ok c209_ok
theorem n206_ok : treeAllOK checkFn n206 = true := treeAllOK_node (by decide +kernel) c210_ok c211_ok
theorem n207_ok : treeAllOK checkFn n207 = true := treeAllOK_node (by decide +kernel) n205_ok n206_ok
theorem n208_ok : treeAllOK checkFn n208 = true := treeAllOK_node (by decide +kernel) c212_ok c213_ok
theorem n209_ok : treeAllOK checkFn n209 = true := treeAllOK_node (by decide +kernel) c214_ok c215_ok
theorem n210_ok : treeAllOK checkFn n210 = true := treeAllOK_node (by decide +kernel) n208_ok n209_ok
theorem n211_ok : treeAllOK checkFn n211 = true := treeAllOK_node (by decide +kernel) n207_ok n210_ok
theorem n212_ok : treeAllOK checkFn n212 = true := treeAllOK_node (by decide +kernel) c216_ok c217_ok
theorem n213_ok : treeAllOK checkFn n213 = true := treeAllOK_node (by decide +kernel) c218_ok c219_ok
theorem n214_ok : treeAllOK checkFn n214 = true := treeAllOK_node (by decide +kernel) n212_ok n213_ok
theorem n215_ok : treeAllOK checkFn n215 = true := treeAllOK_node (by decide +kernel) c220_ok c221_ok
theorem n216_ok : treeAllOK checkFn n216 = true := treeAllOK_node (by decide +kernel) c222_ok c223_ok
theorem n217_ok : treeAllOK checkFn n217 = true := treeAllOK_node (by decide +kernel) n215_ok n216_ok
theorem n218_ok : treeAllOK checkFn n218 = true := treeAllOK_node (by decide +kernel) n214_ok n217_ok
theorem n219_ok : treeAllOK checkFn n219 = true := treeAllOK_node (by decide +kernel) n211_ok n218_ok
theorem n220_ok : treeAllOK checkFn n220 = true := treeAllOK_node (by decide +kernel) n204_ok n219_ok
theorem n221_ok : treeAllOK checkFn n221 = true := treeAllOK_node (by decide +kernel) c224_ok c225_ok
theorem n222_ok : treeAllOK checkFn n222 = true := treeAllOK_node (by decide +kernel) c226_ok c227_ok
theorem n223_ok : treeAllOK checkFn n223 = true := treeAllOK_node (by decide +kernel) n221_ok n222_ok
theorem n224_ok : treeAllOK checkFn n224 = true := treeAllOK_node (by decide +kernel) c228_ok c229_ok
theorem n225_ok : treeAllOK checkFn n225 = true := treeAllOK_node (by decide +kernel) c230_ok c231_ok
theorem n226_ok : treeAllOK checkFn n226 = true := treeAllOK_node (by decide +kernel) n224_ok n225_ok
theorem n227_ok : treeAllOK checkFn n227 = true := treeAllOK_node (by decide +kernel) n223_ok n226_ok
theorem n228_ok : treeAllOK checkFn n228 = true := treeAllOK_node (by decide +kernel) c232_ok c233_ok
theorem n229_ok : treeAllOK checkFn n229 = true := treeAllOK_node (by decide +kernel) c234_ok c235_ok
theorem n230_ok : treeAllOK checkFn n230 = true := treeAllOK_node (by decide +kernel) n228_ok n229_ok
theorem n231_ok : treeAllOK checkFn n231 = true := treeAllOK_node (by decide +kernel) c236_ok c237_ok
theorem n232_ok : treeAllOK checkFn n232 = true := treeAllOK_node (by decide +kernel) c238_ok c239_ok
theorem n233_ok : treeAllOK checkFn n233 = true := treeAllOK_node (by decide +kernel) n231_ok n232_ok
theorem n234_ok : treeAllOK checkFn n234 = true := treeAllOK_node (by decide +kernel) n230_ok n233_ok
theorem n235_ok : treeAllOK checkFn n235 = true := treeAllOK_node (by decide +kernel) n227_ok n234_ok
theorem n236_ok : treeAllOK checkFn n236 = true := treeAllOK_node (by decide +kernel) c240_ok c241_ok
theorem n237_ok : treeAllOK checkFn n237 = true := treeAllOK_node (by decide +kernel) c242_ok c243_ok
theorem n238_ok : treeAllOK checkFn n238 = true := treeAllOK_node (by decide +kernel) n236_ok n237_ok
theorem n239_ok : treeAllOK checkFn n239 = true := treeAllOK_node (by decide +kernel) c244_ok c245_ok
theorem n240_ok : treeAllOK checkFn n240 = true := treeAllOK_node (by decide +kernel) c246_ok c247_ok
theorem n241_ok : treeAllOK checkFn n241 = true := treeAllOK_node (by decide +kernel) n239_ok n240_ok
theorem n242_ok : treeAllOK checkFn n242 = true := treeAllOK_node (by decide +kernel) n238_ok n241_ok
theorem n243_ok : treeAllOK checkFn n243 = true := treeAllOK_node (by decide +kernel) c248_ok c249_ok
theorem n244_ok : treeAllOK checkFn n244 = true := treeAllOK_node (by decide +kernel) c250_ok c251_ok
theorem n245_ok : treeAllOK checkFn n245 = true := treeAllOK_node (by decide +kernel) n243_ok n244_ok
theorem n246_ok : treeAllOK checkFn n246 = true := treeAllOK_node (by decide +kernel) c252_ok c253_ok
theorem n247_ok : treeAllOK checkFn n247 = true := treeAllOK_node (by decide +kernel) c254_ok c255_ok
theorem n248_ok : treeAllOK checkFn n248 = true := treeAllOK_node (by decide +kernel) n246_ok n247_ok
theorem n249_ok : treeAllOK checkFn n249 = true := treeAllOK_node (by decide +kernel) n245_ok n248_ok
theorem n250_ok : treeAllOK checkFn n250 = true := treeAllOK_node (by decide +kernel) n242_ok n249_ok
theorem n251_ok : treeAllOK checkFn n251 = true := treeAllOK_node (by decide +kernel) n235_ok n250_ok
theorem n252_ok : treeAllOK checkFn n252 = true := treeAllOK_node (by decide +kernel) n220_ok n251_ok
theorem n253_ok : treeAllOK checkFn n253 = true := treeAllOK_node (by decide +kernel) n189_ok n252_ok
theorem n254_ok : treeAllOK checkFn n254 = true := treeAllOK_node (by decide +kernel) n126_ok n253_ok
theorem n255_ok : treeAllOK checkFn n255 = true := treeAllOK_node (by decide +kernel) c256_ok c257_ok
theorem n256_ok : treeAllOK checkFn n256 = true := treeAllOK_node (by decide +kernel) c258_ok c259_ok
theorem n257_ok : treeAllOK checkFn n257 = true := treeAllOK_node (by decide +kernel) n255_ok n256_ok
theorem n258_ok : treeAllOK checkFn n258 = true := treeAllOK_node (by decide +kernel) c260_ok c261_ok
theorem n259_ok : treeAllOK checkFn n259 = true := treeAllOK_node (by decide +kernel) c262_ok c263_ok
theorem n260_ok : treeAllOK checkFn n260 = true := treeAllOK_node (by decide +kernel) n258_ok n259_ok
theorem n261_ok : treeAllOK checkFn n261 = true := treeAllOK_node (by decide +kernel) n257_ok n260_ok
theorem n262_ok : treeAllOK checkFn n262 = true := treeAllOK_node (by decide +kernel) c264_ok c265_ok
theorem n263_ok : treeAllOK checkFn n263 = true := treeAllOK_node (by decide +kernel) c266_ok c267_ok
theorem n264_ok : treeAllOK checkFn n264 = true := treeAllOK_node (by decide +kernel) n262_ok n263_ok
theorem n265_ok : treeAllOK checkFn n265 = true := treeAllOK_node (by decide +kernel) c268_ok c269_ok
theorem n266_ok : treeAllOK checkFn n266 = true := treeAllOK_node (by decide +kernel) c270_ok c271_ok
theorem n267_ok : treeAllOK checkFn n267 = true := treeAllOK_node (by decide +kernel) n265_ok n266_ok
theorem n268_ok : treeAllOK checkFn n268 = true := treeAllOK_node (by decide +kernel) n264_ok n267_ok
theorem n269_ok : treeAllOK checkFn n269 = true := treeAllOK_node (by decide +kernel) n261_ok n268_ok
theorem n270_ok : treeAllOK checkFn n270 = true := treeAllOK_node (by decide +kernel) c272_ok c273_ok
theorem n271_ok : treeAllOK checkFn n271 = true := treeAllOK_node (by decide +kernel) c274_ok c275_ok
theorem n272_ok : treeAllOK checkFn n272 = true := treeAllOK_node (by decide +kernel) n270_ok n271_ok
theorem n273_ok : treeAllOK checkFn n273 = true := treeAllOK_node (by decide +kernel) c276_ok c277_ok
theorem n274_ok : treeAllOK checkFn n274 = true := treeAllOK_node (by decide +kernel) c278_ok c279_ok
theorem n275_ok : treeAllOK checkFn n275 = true := treeAllOK_node (by decide +kernel) n273_ok n274_ok
theorem n276_ok : treeAllOK checkFn n276 = true := treeAllOK_node (by decide +kernel) n272_ok n275_ok
theorem n277_ok : treeAllOK checkFn n277 = true := treeAllOK_node (by decide +kernel) c280_ok c281_ok
theorem n278_ok : treeAllOK checkFn n278 = true := treeAllOK_node (by decide +kernel) c282_ok c283_ok
theorem n279_ok : treeAllOK checkFn n279 = true := treeAllOK_node (by decide +kernel) n277_ok n278_ok
theorem n280_ok : treeAllOK checkFn n280 = true := treeAllOK_node (by decide +kernel) c284_ok c285_ok
theorem n281_ok : treeAllOK checkFn n281 = true := treeAllOK_node (by decide +kernel) c286_ok c287_ok
theorem n282_ok : treeAllOK checkFn n282 = true := treeAllOK_node (by decide +kernel) n280_ok n281_ok
theorem n283_ok : treeAllOK checkFn n283 = true := treeAllOK_node (by decide +kernel) n279_ok n282_ok
theorem n284_ok : treeAllOK checkFn n284 = true := treeAllOK_node (by decide +kernel) n276_ok n283_ok
theorem n285_ok : treeAllOK checkFn n285 = true := treeAllOK_node (by decide +kernel) n269_ok n284_ok
theorem n286_ok : treeAllOK checkFn n286 = true := treeAllOK_node (by decide +kernel) c288_ok c289_ok
theorem n287_ok : treeAllOK checkFn n287 = true := treeAllOK_node (by decide +kernel) c290_ok c291_ok
theorem n288_ok : treeAllOK checkFn n288 = true := treeAllOK_node (by decide +kernel) n286_ok n287_ok
theorem n289_ok : treeAllOK checkFn n289 = true := treeAllOK_node (by decide +kernel) c292_ok c293_ok
theorem n290_ok : treeAllOK checkFn n290 = true := treeAllOK_node (by decide +kernel) c294_ok c295_ok
theorem n291_ok : treeAllOK checkFn n291 = true := treeAllOK_node (by decide +kernel) n289_ok n290_ok
theorem n292_ok : treeAllOK checkFn n292 = true := treeAllOK_node (by decide +kernel) n288_ok n291_ok
theorem n293_ok : treeAllOK checkFn n293 = true := treeAllOK_node (by decide +kernel) c296_ok c297_ok
theorem n294_ok : treeAllOK checkFn n294 = true := treeAllOK_node (by decide +kernel) c298_ok c299_ok
theorem n295_ok : treeAllOK checkFn n295 = true := treeAllOK_node (by decide +kernel) n293_ok n294_ok
theorem n296_ok : treeAllOK checkFn n296 = true := treeAllOK_node (by decide +kernel) c300_ok c301_ok
theorem n297_ok : treeAllOK checkFn n297 = true := treeAllOK_node (by decide +kernel) c302_ok c303_ok
theorem n298_ok : treeAllOK checkFn n298 = true := treeAllOK_node (by decide +kernel) n296_ok n297_ok
theorem n299_ok : treeAllOK checkFn n299 = true := treeAllOK_node (by decide +kernel) n295_ok n298_ok
theorem n300_ok : treeAllOK checkFn n300 = true := treeAllOK_node (by decide +kernel) n292_ok n299_ok
theorem n301_ok : treeAllOK checkFn n301 = true := treeAllOK_node (by decide +kernel) c304_ok c305_ok
theorem n302_ok : treeAllOK checkFn n302 = true := treeAllOK_node (by decide +kernel) c306_ok c307_ok
theorem n303_ok : treeAllOK checkFn n303 = true := treeAllOK_node (by decide +kernel) n301_ok n302_ok
theorem n304_ok : treeAllOK checkFn n304 = true := treeAllOK_node (by decide +kernel) c308_ok c309_ok
theorem n305_ok : treeAllOK checkFn n305 = true := treeAllOK_node (by decide +kernel) c310_ok c311_ok
theorem n306_ok : treeAllOK checkFn n306 = true := treeAllOK_node (by decide +kernel) n304_ok n305_ok
theorem n307_ok : treeAllOK checkFn n307 = true := treeAllOK_node (by decide +kernel) n303_ok n306_ok
theorem n308_ok : treeAllOK checkFn n308 = true := treeAllOK_node (by decide +kernel) c312_ok c313_ok
theorem n309_ok : treeAllOK checkFn n309 = true := treeAllOK_node (by decide +kernel) c314_ok c315_ok
theorem n310_ok : treeAllOK checkFn n310 = true := treeAllOK_node (by decide +kernel) n308_ok n309_ok
theorem n311_ok : treeAllOK checkFn n311 = true := treeAllOK_node (by decide +kernel) c316_ok c317_ok
theorem n312_ok : treeAllOK checkFn n312 = true := treeAllOK_node (by decide +kernel) c318_ok c319_ok
theorem n313_ok : treeAllOK checkFn n313 = true := treeAllOK_node (by decide +kernel) n311_ok n312_ok
theorem n314_ok : treeAllOK checkFn n314 = true := treeAllOK_node (by decide +kernel) n310_ok n313_ok
theorem n315_ok : treeAllOK checkFn n315 = true := treeAllOK_node (by decide +kernel) n307_ok n314_ok
theorem n316_ok : treeAllOK checkFn n316 = true := treeAllOK_node (by decide +kernel) n300_ok n315_ok
theorem n317_ok : treeAllOK checkFn n317 = true := treeAllOK_node (by decide +kernel) n285_ok n316_ok
theorem n318_ok : treeAllOK checkFn n318 = true := treeAllOK_node (by decide +kernel) c320_ok c321_ok
theorem n319_ok : treeAllOK checkFn n319 = true := treeAllOK_node (by decide +kernel) c322_ok c323_ok
theorem n320_ok : treeAllOK checkFn n320 = true := treeAllOK_node (by decide +kernel) n318_ok n319_ok
theorem n321_ok : treeAllOK checkFn n321 = true := treeAllOK_node (by decide +kernel) c324_ok c325_ok
theorem n322_ok : treeAllOK checkFn n322 = true := treeAllOK_node (by decide +kernel) c326_ok c327_ok
theorem n323_ok : treeAllOK checkFn n323 = true := treeAllOK_node (by decide +kernel) n321_ok n322_ok
theorem n324_ok : treeAllOK checkFn n324 = true := treeAllOK_node (by decide +kernel) n320_ok n323_ok
theorem n325_ok : treeAllOK checkFn n325 = true := treeAllOK_node (by decide +kernel) c328_ok c329_ok
theorem n326_ok : treeAllOK checkFn n326 = true := treeAllOK_node (by decide +kernel) c330_ok c331_ok
theorem n327_ok : treeAllOK checkFn n327 = true := treeAllOK_node (by decide +kernel) n325_ok n326_ok
theorem n328_ok : treeAllOK checkFn n328 = true := treeAllOK_node (by decide +kernel) c332_ok c333_ok
theorem n329_ok : treeAllOK checkFn n329 = true := treeAllOK_node (by decide +kernel) c334_ok c335_ok
theorem n330_ok : treeAllOK checkFn n330 = true := treeAllOK_node (by decide +kernel) n328_ok n329_ok
theorem n331_ok : treeAllOK checkFn n331 = true := treeAllOK_node (by decide +kernel) n327_ok n330_ok
theorem n332_ok : treeAllOK checkFn n332 = true := treeAllOK_node (by decide +kernel) n324_ok n331_ok
theorem n333_ok : treeAllOK checkFn n333 = true := treeAllOK_node (by decide +kernel) c336_ok c337_ok
theorem n334_ok : treeAllOK checkFn n334 = true := treeAllOK_node (by decide +kernel) c338_ok c339_ok
theorem n335_ok : treeAllOK checkFn n335 = true := treeAllOK_node (by decide +kernel) n333_ok n334_ok
theorem n336_ok : treeAllOK checkFn n336 = true := treeAllOK_node (by decide +kernel) c340_ok c341_ok
theorem n337_ok : treeAllOK checkFn n337 = true := treeAllOK_node (by decide +kernel) c342_ok c343_ok
theorem n338_ok : treeAllOK checkFn n338 = true := treeAllOK_node (by decide +kernel) n336_ok n337_ok
theorem n339_ok : treeAllOK checkFn n339 = true := treeAllOK_node (by decide +kernel) n335_ok n338_ok
theorem n340_ok : treeAllOK checkFn n340 = true := treeAllOK_node (by decide +kernel) c344_ok c345_ok
theorem n341_ok : treeAllOK checkFn n341 = true := treeAllOK_node (by decide +kernel) c346_ok c347_ok
theorem n342_ok : treeAllOK checkFn n342 = true := treeAllOK_node (by decide +kernel) n340_ok n341_ok
theorem n343_ok : treeAllOK checkFn n343 = true := treeAllOK_node (by decide +kernel) c348_ok c349_ok
theorem n344_ok : treeAllOK checkFn n344 = true := treeAllOK_node (by decide +kernel) c350_ok c351_ok
theorem n345_ok : treeAllOK checkFn n345 = true := treeAllOK_node (by decide +kernel) n343_ok n344_ok
theorem n346_ok : treeAllOK checkFn n346 = true := treeAllOK_node (by decide +kernel) n342_ok n345_ok
theorem n347_ok : treeAllOK checkFn n347 = true := treeAllOK_node (by decide +kernel) n339_ok n346_ok
theorem n348_ok : treeAllOK checkFn n348 = true := treeAllOK_node (by decide +kernel) n332_ok n347_ok
theorem n349_ok : treeAllOK checkFn n349 = true := treeAllOK_node (by decide +kernel) c352_ok c353_ok
theorem n350_ok : treeAllOK checkFn n350 = true := treeAllOK_node (by decide +kernel) c354_ok c355_ok
theorem n351_ok : treeAllOK checkFn n351 = true := treeAllOK_node (by decide +kernel) n349_ok n350_ok
theorem n352_ok : treeAllOK checkFn n352 = true := treeAllOK_node (by decide +kernel) c356_ok c357_ok
theorem n353_ok : treeAllOK checkFn n353 = true := treeAllOK_node (by decide +kernel) c358_ok c359_ok
theorem n354_ok : treeAllOK checkFn n354 = true := treeAllOK_node (by decide +kernel) n352_ok n353_ok
theorem n355_ok : treeAllOK checkFn n355 = true := treeAllOK_node (by decide +kernel) n351_ok n354_ok
theorem n356_ok : treeAllOK checkFn n356 = true := treeAllOK_node (by decide +kernel) c360_ok c361_ok
theorem n357_ok : treeAllOK checkFn n357 = true := treeAllOK_node (by decide +kernel) c362_ok c363_ok
theorem n358_ok : treeAllOK checkFn n358 = true := treeAllOK_node (by decide +kernel) n356_ok n357_ok
theorem n359_ok : treeAllOK checkFn n359 = true := treeAllOK_node (by decide +kernel) c364_ok c365_ok
theorem n360_ok : treeAllOK checkFn n360 = true := treeAllOK_node (by decide +kernel) c366_ok c367_ok
theorem n361_ok : treeAllOK checkFn n361 = true := treeAllOK_node (by decide +kernel) n359_ok n360_ok
theorem n362_ok : treeAllOK checkFn n362 = true := treeAllOK_node (by decide +kernel) n358_ok n361_ok
theorem n363_ok : treeAllOK checkFn n363 = true := treeAllOK_node (by decide +kernel) n355_ok n362_ok
theorem n364_ok : treeAllOK checkFn n364 = true := treeAllOK_node (by decide +kernel) c368_ok c369_ok
theorem n365_ok : treeAllOK checkFn n365 = true := treeAllOK_node (by decide +kernel) c370_ok c371_ok
theorem n366_ok : treeAllOK checkFn n366 = true := treeAllOK_node (by decide +kernel) n364_ok n365_ok
theorem n367_ok : treeAllOK checkFn n367 = true := treeAllOK_node (by decide +kernel) c372_ok c373_ok
theorem n368_ok : treeAllOK checkFn n368 = true := treeAllOK_node (by decide +kernel) c374_ok c375_ok
theorem n369_ok : treeAllOK checkFn n369 = true := treeAllOK_node (by decide +kernel) n367_ok n368_ok
theorem n370_ok : treeAllOK checkFn n370 = true := treeAllOK_node (by decide +kernel) n366_ok n369_ok
theorem n371_ok : treeAllOK checkFn n371 = true := treeAllOK_node (by decide +kernel) c376_ok c377_ok
theorem n372_ok : treeAllOK checkFn n372 = true := treeAllOK_node (by decide +kernel) c378_ok c379_ok
theorem n373_ok : treeAllOK checkFn n373 = true := treeAllOK_node (by decide +kernel) n371_ok n372_ok
theorem n374_ok : treeAllOK checkFn n374 = true := treeAllOK_node (by decide +kernel) c380_ok c381_ok
theorem n375_ok : treeAllOK checkFn n375 = true := treeAllOK_node (by decide +kernel) c382_ok c383_ok
theorem n376_ok : treeAllOK checkFn n376 = true := treeAllOK_node (by decide +kernel) n374_ok n375_ok
theorem n377_ok : treeAllOK checkFn n377 = true := treeAllOK_node (by decide +kernel) n373_ok n376_ok
theorem n378_ok : treeAllOK checkFn n378 = true := treeAllOK_node (by decide +kernel) n370_ok n377_ok
theorem n379_ok : treeAllOK checkFn n379 = true := treeAllOK_node (by decide +kernel) n363_ok n378_ok
theorem n380_ok : treeAllOK checkFn n380 = true := treeAllOK_node (by decide +kernel) n348_ok n379_ok
theorem n381_ok : treeAllOK checkFn n381 = true := treeAllOK_node (by decide +kernel) n317_ok n380_ok
theorem n382_ok : treeAllOK checkFn n382 = true := treeAllOK_node (by decide +kernel) c384_ok c385_ok
theorem n383_ok : treeAllOK checkFn n383 = true := treeAllOK_node (by decide +kernel) c386_ok c387_ok
theorem n384_ok : treeAllOK checkFn n384 = true := treeAllOK_node (by decide +kernel) n382_ok n383_ok
theorem n385_ok : treeAllOK checkFn n385 = true := treeAllOK_node (by decide +kernel) c388_ok c389_ok
theorem n386_ok : treeAllOK checkFn n386 = true := treeAllOK_node (by decide +kernel) c390_ok c391_ok
theorem n387_ok : treeAllOK checkFn n387 = true := treeAllOK_node (by decide +kernel) n385_ok n386_ok
theorem n388_ok : treeAllOK checkFn n388 = true := treeAllOK_node (by decide +kernel) n384_ok n387_ok
theorem n389_ok : treeAllOK checkFn n389 = true := treeAllOK_node (by decide +kernel) c392_ok c393_ok
theorem n390_ok : treeAllOK checkFn n390 = true := treeAllOK_node (by decide +kernel) c394_ok c395_ok
theorem n391_ok : treeAllOK checkFn n391 = true := treeAllOK_node (by decide +kernel) n389_ok n390_ok
theorem n392_ok : treeAllOK checkFn n392 = true := treeAllOK_node (by decide +kernel) c396_ok c397_ok
theorem n393_ok : treeAllOK checkFn n393 = true := treeAllOK_node (by decide +kernel) c398_ok c399_ok
theorem n394_ok : treeAllOK checkFn n394 = true := treeAllOK_node (by decide +kernel) n392_ok n393_ok
theorem n395_ok : treeAllOK checkFn n395 = true := treeAllOK_node (by decide +kernel) n391_ok n394_ok
theorem n396_ok : treeAllOK checkFn n396 = true := treeAllOK_node (by decide +kernel) n388_ok n395_ok
theorem n397_ok : treeAllOK checkFn n397 = true := treeAllOK_node (by decide +kernel) c400_ok c401_ok
theorem n398_ok : treeAllOK checkFn n398 = true := treeAllOK_node (by decide +kernel) c402_ok c403_ok
theorem n399_ok : treeAllOK checkFn n399 = true := treeAllOK_node (by decide +kernel) n397_ok n398_ok
theorem n400_ok : treeAllOK checkFn n400 = true := treeAllOK_node (by decide +kernel) c404_ok c405_ok
theorem n401_ok : treeAllOK checkFn n401 = true := treeAllOK_node (by decide +kernel) c406_ok c407_ok
theorem n402_ok : treeAllOK checkFn n402 = true := treeAllOK_node (by decide +kernel) n400_ok n401_ok
theorem n403_ok : treeAllOK checkFn n403 = true := treeAllOK_node (by decide +kernel) n399_ok n402_ok
theorem n404_ok : treeAllOK checkFn n404 = true := treeAllOK_node (by decide +kernel) c408_ok c409_ok
theorem n405_ok : treeAllOK checkFn n405 = true := treeAllOK_node (by decide +kernel) c410_ok c411_ok
theorem n406_ok : treeAllOK checkFn n406 = true := treeAllOK_node (by decide +kernel) n404_ok n405_ok
theorem n407_ok : treeAllOK checkFn n407 = true := treeAllOK_node (by decide +kernel) c412_ok c413_ok
theorem n408_ok : treeAllOK checkFn n408 = true := treeAllOK_node (by decide +kernel) c414_ok c415_ok
theorem n409_ok : treeAllOK checkFn n409 = true := treeAllOK_node (by decide +kernel) n407_ok n408_ok
theorem n410_ok : treeAllOK checkFn n410 = true := treeAllOK_node (by decide +kernel) n406_ok n409_ok
theorem n411_ok : treeAllOK checkFn n411 = true := treeAllOK_node (by decide +kernel) n403_ok n410_ok
theorem n412_ok : treeAllOK checkFn n412 = true := treeAllOK_node (by decide +kernel) n396_ok n411_ok
theorem n413_ok : treeAllOK checkFn n413 = true := treeAllOK_node (by decide +kernel) c416_ok c417_ok
theorem n414_ok : treeAllOK checkFn n414 = true := treeAllOK_node (by decide +kernel) c418_ok c419_ok
theorem n415_ok : treeAllOK checkFn n415 = true := treeAllOK_node (by decide +kernel) n413_ok n414_ok
theorem n416_ok : treeAllOK checkFn n416 = true := treeAllOK_node (by decide +kernel) c420_ok c421_ok
theorem n417_ok : treeAllOK checkFn n417 = true := treeAllOK_node (by decide +kernel) c422_ok c423_ok
theorem n418_ok : treeAllOK checkFn n418 = true := treeAllOK_node (by decide +kernel) n416_ok n417_ok
theorem n419_ok : treeAllOK checkFn n419 = true := treeAllOK_node (by decide +kernel) n415_ok n418_ok
theorem n420_ok : treeAllOK checkFn n420 = true := treeAllOK_node (by decide +kernel) c424_ok c425_ok
theorem n421_ok : treeAllOK checkFn n421 = true := treeAllOK_node (by decide +kernel) c426_ok c427_ok
theorem n422_ok : treeAllOK checkFn n422 = true := treeAllOK_node (by decide +kernel) n420_ok n421_ok
theorem n423_ok : treeAllOK checkFn n423 = true := treeAllOK_node (by decide +kernel) c428_ok c429_ok
theorem n424_ok : treeAllOK checkFn n424 = true := treeAllOK_node (by decide +kernel) c430_ok c431_ok
theorem n425_ok : treeAllOK checkFn n425 = true := treeAllOK_node (by decide +kernel) n423_ok n424_ok
theorem n426_ok : treeAllOK checkFn n426 = true := treeAllOK_node (by decide +kernel) n422_ok n425_ok
theorem n427_ok : treeAllOK checkFn n427 = true := treeAllOK_node (by decide +kernel) n419_ok n426_ok
theorem n428_ok : treeAllOK checkFn n428 = true := treeAllOK_node (by decide +kernel) c432_ok c433_ok
theorem n429_ok : treeAllOK checkFn n429 = true := treeAllOK_node (by decide +kernel) c434_ok c435_ok
theorem n430_ok : treeAllOK checkFn n430 = true := treeAllOK_node (by decide +kernel) n428_ok n429_ok
theorem n431_ok : treeAllOK checkFn n431 = true := treeAllOK_node (by decide +kernel) c436_ok c437_ok
theorem n432_ok : treeAllOK checkFn n432 = true := treeAllOK_node (by decide +kernel) c438_ok c439_ok
theorem n433_ok : treeAllOK checkFn n433 = true := treeAllOK_node (by decide +kernel) n431_ok n432_ok
theorem n434_ok : treeAllOK checkFn n434 = true := treeAllOK_node (by decide +kernel) n430_ok n433_ok
theorem n435_ok : treeAllOK checkFn n435 = true := treeAllOK_node (by decide +kernel) c440_ok c441_ok
theorem n436_ok : treeAllOK checkFn n436 = true := treeAllOK_node (by decide +kernel) c442_ok c443_ok
theorem n437_ok : treeAllOK checkFn n437 = true := treeAllOK_node (by decide +kernel) n435_ok n436_ok
theorem n438_ok : treeAllOK checkFn n438 = true := treeAllOK_node (by decide +kernel) c444_ok c445_ok
theorem n439_ok : treeAllOK checkFn n439 = true := treeAllOK_node (by decide +kernel) c446_ok c447_ok
theorem n440_ok : treeAllOK checkFn n440 = true := treeAllOK_node (by decide +kernel) n438_ok n439_ok
theorem n441_ok : treeAllOK checkFn n441 = true := treeAllOK_node (by decide +kernel) n437_ok n440_ok
theorem n442_ok : treeAllOK checkFn n442 = true := treeAllOK_node (by decide +kernel) n434_ok n441_ok
theorem n443_ok : treeAllOK checkFn n443 = true := treeAllOK_node (by decide +kernel) n427_ok n442_ok
theorem n444_ok : treeAllOK checkFn n444 = true := treeAllOK_node (by decide +kernel) n412_ok n443_ok
theorem n445_ok : treeAllOK checkFn n445 = true := treeAllOK_node (by decide +kernel) c448_ok c449_ok
theorem n446_ok : treeAllOK checkFn n446 = true := treeAllOK_node (by decide +kernel) c450_ok c451_ok
theorem n447_ok : treeAllOK checkFn n447 = true := treeAllOK_node (by decide +kernel) n445_ok n446_ok
theorem n448_ok : treeAllOK checkFn n448 = true := treeAllOK_node (by decide +kernel) c452_ok c453_ok
theorem n449_ok : treeAllOK checkFn n449 = true := treeAllOK_node (by decide +kernel) c454_ok c455_ok
theorem n450_ok : treeAllOK checkFn n450 = true := treeAllOK_node (by decide +kernel) n448_ok n449_ok
theorem n451_ok : treeAllOK checkFn n451 = true := treeAllOK_node (by decide +kernel) n447_ok n450_ok
theorem n452_ok : treeAllOK checkFn n452 = true := treeAllOK_node (by decide +kernel) c456_ok c457_ok
theorem n453_ok : treeAllOK checkFn n453 = true := treeAllOK_node (by decide +kernel) c458_ok c459_ok
theorem n454_ok : treeAllOK checkFn n454 = true := treeAllOK_node (by decide +kernel) n452_ok n453_ok
theorem n455_ok : treeAllOK checkFn n455 = true := treeAllOK_node (by decide +kernel) c460_ok c461_ok
theorem n456_ok : treeAllOK checkFn n456 = true := treeAllOK_node (by decide +kernel) c462_ok c463_ok
theorem n457_ok : treeAllOK checkFn n457 = true := treeAllOK_node (by decide +kernel) n455_ok n456_ok
theorem n458_ok : treeAllOK checkFn n458 = true := treeAllOK_node (by decide +kernel) n454_ok n457_ok
theorem n459_ok : treeAllOK checkFn n459 = true := treeAllOK_node (by decide +kernel) n451_ok n458_ok
theorem n460_ok : treeAllOK checkFn n460 = true := treeAllOK_node (by decide +kernel) c464_ok c465_ok
theorem n461_ok : treeAllOK checkFn n461 = true := treeAllOK_node (by decide +kernel) c466_ok c467_ok
theorem n462_ok : treeAllOK checkFn n462 = true := treeAllOK_node (by decide +kernel) n460_ok n461_ok
theorem n463_ok : treeAllOK checkFn n463 = true := treeAllOK_node (by decide +kernel) c468_ok c469_ok
theorem n464_ok : treeAllOK checkFn n464 = true := treeAllOK_node (by decide +kernel) c470_ok c471_ok
theorem n465_ok : treeAllOK checkFn n465 = true := treeAllOK_node (by decide +kernel) n463_ok n464_ok
theorem n466_ok : treeAllOK checkFn n466 = true := treeAllOK_node (by decide +kernel) n462_ok n465_ok
theorem n467_ok : treeAllOK checkFn n467 = true := treeAllOK_node (by decide +kernel) c472_ok c473_ok
theorem n468_ok : treeAllOK checkFn n468 = true := treeAllOK_node (by decide +kernel) c474_ok c475_ok
theorem n469_ok : treeAllOK checkFn n469 = true := treeAllOK_node (by decide +kernel) n467_ok n468_ok
theorem n470_ok : treeAllOK checkFn n470 = true := treeAllOK_node (by decide +kernel) c476_ok c477_ok
theorem n471_ok : treeAllOK checkFn n471 = true := treeAllOK_node (by decide +kernel) c478_ok c479_ok
theorem n472_ok : treeAllOK checkFn n472 = true := treeAllOK_node (by decide +kernel) n470_ok n471_ok
theorem n473_ok : treeAllOK checkFn n473 = true := treeAllOK_node (by decide +kernel) n469_ok n472_ok
theorem n474_ok : treeAllOK checkFn n474 = true := treeAllOK_node (by decide +kernel) n466_ok n473_ok
theorem n475_ok : treeAllOK checkFn n475 = true := treeAllOK_node (by decide +kernel) n459_ok n474_ok
theorem n476_ok : treeAllOK checkFn n476 = true := treeAllOK_node (by decide +kernel) c480_ok c481_ok
theorem n477_ok : treeAllOK checkFn n477 = true := treeAllOK_node (by decide +kernel) c482_ok c483_ok
theorem n478_ok : treeAllOK checkFn n478 = true := treeAllOK_node (by decide +kernel) n476_ok n477_ok
theorem n479_ok : treeAllOK checkFn n479 = true := treeAllOK_node (by decide +kernel) c484_ok c485_ok
theorem n480_ok : treeAllOK checkFn n480 = true := treeAllOK_node (by decide +kernel) c486_ok c487_ok
theorem n481_ok : treeAllOK checkFn n481 = true := treeAllOK_node (by decide +kernel) n479_ok n480_ok
theorem n482_ok : treeAllOK checkFn n482 = true := treeAllOK_node (by decide +kernel) n478_ok n481_ok
theorem n483_ok : treeAllOK checkFn n483 = true := treeAllOK_node (by decide +kernel) c488_ok c489_ok
theorem n484_ok : treeAllOK checkFn n484 = true := treeAllOK_node (by decide +kernel) c490_ok c491_ok
theorem n485_ok : treeAllOK checkFn n485 = true := treeAllOK_node (by decide +kernel) n483_ok n484_ok
theorem n486_ok : treeAllOK checkFn n486 = true := treeAllOK_node (by decide +kernel) c492_ok c493_ok
theorem n487_ok : treeAllOK checkFn n487 = true := treeAllOK_node (by decide +kernel) c494_ok c495_ok
theorem n488_ok : treeAllOK checkFn n488 = true := treeAllOK_node (by decide +kernel) n486_ok n487_ok
theorem n489_ok : treeAllOK checkFn n489 = true := treeAllOK_node (by decide +kernel) n485_ok n488_ok
theorem n490_ok : treeAllOK checkFn n490 = true := treeAllOK_node (by decide +kernel) n482_ok n489_ok
theorem n491_ok : treeAllOK checkFn n491 = true := treeAllOK_node (by decide +kernel) c496_ok c497_ok
theorem n492_ok : treeAllOK checkFn n492 = true := treeAllOK_node (by decide +kernel) c498_ok c499_ok
theorem n493_ok : treeAllOK checkFn n493 = true := treeAllOK_node (by decide +kernel) n491_ok n492_ok
theorem n494_ok : treeAllOK checkFn n494 = true := treeAllOK_node (by decide +kernel) c500_ok c501_ok
theorem n495_ok : treeAllOK checkFn n495 = true := treeAllOK_node (by decide +kernel) c502_ok c503_ok
theorem n496_ok : treeAllOK checkFn n496 = true := treeAllOK_node (by decide +kernel) n494_ok n495_ok
theorem n497_ok : treeAllOK checkFn n497 = true := treeAllOK_node (by decide +kernel) n493_ok n496_ok
theorem n498_ok : treeAllOK checkFn n498 = true := treeAllOK_node (by decide +kernel) c504_ok c505_ok
theorem n499_ok : treeAllOK checkFn n499 = true := treeAllOK_node (by decide +kernel) c506_ok c507_ok
theorem n500_ok : treeAllOK checkFn n500 = true := treeAllOK_node (by decide +kernel) n498_ok n499_ok
theorem n501_ok : treeAllOK checkFn n501 = true := treeAllOK_node (by decide +kernel) c508_ok c509_ok
theorem n502_ok : treeAllOK checkFn n502 = true := treeAllOK_node (by decide +kernel) c510_ok c511_ok
theorem n503_ok : treeAllOK checkFn n503 = true := treeAllOK_node (by decide +kernel) n501_ok n502_ok
theorem n504_ok : treeAllOK checkFn n504 = true := treeAllOK_node (by decide +kernel) n500_ok n503_ok
theorem n505_ok : treeAllOK checkFn n505 = true := treeAllOK_node (by decide +kernel) n497_ok n504_ok
theorem n506_ok : treeAllOK checkFn n506 = true := treeAllOK_node (by decide +kernel) n490_ok n505_ok
theorem n507_ok : treeAllOK checkFn n507 = true := treeAllOK_node (by decide +kernel) n475_ok n506_ok
theorem n508_ok : treeAllOK checkFn n508 = true := treeAllOK_node (by decide +kernel) n444_ok n507_ok
theorem n509_ok : treeAllOK checkFn n509 = true := treeAllOK_node (by decide +kernel) n381_ok n508_ok
theorem n510_ok : treeAllOK checkFn n510 = true := treeAllOK_node (by decide +kernel) n254_ok n509_ok

theorem tree_ok : treeAllOK checkFn t = true := n510_ok


theorem h6_empty_win : SW.WWin false (emptyPos 6) :=
  stage3_empty_sw_wwin (answers := openingReplies 3 1 3) tree_ok (by decide +kernel)
#print axioms h6_empty_win
end PairLeaf180.AllEven.GenH6

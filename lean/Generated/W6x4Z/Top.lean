import Generated.W6x4Z.D0

namespace PairLeaf180.AllEven.GenH4
open PairLeaf180.AllEven
set_option maxRecDepth 100000

def n0 : CTree Nat := .node c0 56441075238004163427 c1
def n1 : CTree Nat := .node c2 14463039270340328548475 c3
def n2 : CTree Nat := .node n0 281382407724763196542 n1
def n3 : CTree Nat := .node c4 43305472048253738304667 c5
def n4 : CTree Nat := .node c6 72512383207118347185231 c7
def n5 : CTree Nat := .node n3 72174615323346147690813 n4
def n6 : CTree Nat := .node n2 14575592104284209425980 n5
def n7 : CTree Nat := .node c8 7405188658501162159018817 c9
def n8 : CTree Nat := .node c10 7419820527129128166667046 c11
def n9 : CTree Nat := .node n7 7419539364442589866076343 n8
def n10 : CTree Nat := .node c12 7564000927879639534934671 c13
def n11 : CTree Nat := .node c14 22287515594854769283398133 c15
def n12 : CTree Nat := .node n10 22215453422773127993337615 n11
def n13 : CTree Nat := .node n9 7448549748334329773766121 n12
def n14 : CTree Nat := .node n6 7405104299045335552934096 n13

abbrev t : CTree Nat := n14
abbrev checkFn : Nat → Bool := nodeOK 4 (stage3DAG t)

end PairLeaf180.AllEven.GenH4

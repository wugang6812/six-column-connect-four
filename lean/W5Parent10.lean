import PackedSelectors

namespace PairLeaf180.W5.Parent10
open SW AllEven MidCut MidCut.XTable

def parent : Rep := ⟨10,six ⟨1,1⟩ ⟨0,0⟩ ⟨5,10⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩
def low : Rep := ⟨10,six ⟨1,1⟩ ⟨0,0⟩ ⟨6,10⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩
def pivot : Rep := ⟨12,six ⟨1,1⟩ ⟨0,0⟩ ⟨6,10⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩

def b0 : XExtRow := ⟨low,.direct (.ref "root168")⟩
def b1 : XExtRow := ⟨pivot,.direct (.ref "pivot12")⟩
def w : XWhiteRow := ⟨parent,2,[.next ⟨.ext 0,false,[]⟩,.next ⟨.ext 1,false,[]⟩]⟩
def book : XBook := ⟨2,0,1,.fork (.single b0) (.single b1),.empty,.single w⟩

theorem ofChildren (a : ConeWin low) (b : ConeWin pivot) :
    ∀ q, Cone parent.pos q → WWin true q := by
  have nodes : RangeOK (testTree book.nodes (checkB book)) 0 0 := emptyRange _
  have whites : RangeOK (testTree book.whites (checkW book)) 0 1 :=
    rangeDec (lo := 0) (n := 1) (by decide +kernel)
  have exts : ExtRange book 0 2 :=
    extJoin (extBind 0 (r := b0) (by rfl) a) (extBind 1 (r := b1) (by rfl) b)
  exact xWhiteAt (s := book) (book.structOK nodes whites) (book.boundExts exts)
    (i := 0) (r := w) (by rfl)

#print axioms ofChildren
end PairLeaf180.W5.Parent10

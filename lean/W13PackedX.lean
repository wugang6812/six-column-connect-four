import PackedSelectors

namespace PairLeaf180.W13.PackedX
open SW AllEven MidCut MidCut.Check MidCut.XTable W5

private def column (x c : Nat) : PackedCol :=
  let f := x >>> (5+25*c)
  ⟨f &&& 31, (f >>> 5) &&& 1048575⟩

def board (x : Nat) : Rep :=
  ⟨x &&& 31, six (column x 0) (column x 1) (column x 2) (column x 3) (column x 4) (column x 5)⟩

private def ranks (x : Nat) : List Rank :=
  if x = 0 then [] else
    let n := x-1
    [six (n &&& 31) ((n >>> 5) &&& 31) ((n >>> 10) &&& 31)
         ((n >>> 15) &&& 31) ((n >>> 20) &&& 31) ((n >>> 25) &&& 31)]

private def wlink (x : Nat) : Link Nat :=
  ⟨x &&& 65535, x.testBit 16, ranks (x >>> 19)⟩

private def blink (x : Nat) : XReply :=
  let k := (x >>> 17) &&& 3
  if k = 0 then .win else .next
    ⟨if k = 1 then .node (x &&& 65535) else .ext (x &&& 65535), x.testBit 16, ranks (x >>> 19)⟩

private def edges (f : Nat → α) (v : Nat) : Nat → List α
  | 0 => []
  | n+1 => f (v &&& 1125899906842623) :: edges f (v >>> 50) n

def ext (v : Nat) : XExtRow :=
  ⟨board v, .direct (if v.testBit 155 then .ref "W13" else .paired)⟩

def node (v : Nat) : XBlackRow :=
  ⟨board v, edges wlink (v >>> 162) ((v >>> 158) &&& 15)⟩

def white (v : Nat) : XWhiteRow :=
  ⟨board v, ⟨((v >>> 155) &&& 7) % 6, Nat.mod_lt _ (by decide)⟩,
    edges blink (v >>> 162) ((v >>> 158) &&& 15)⟩

def width : Nat → Nat
  | 0 => 1
  | d+1 => width d + width d

def chunk {α : Type} (f : Nat → α) (bits packed : Nat) : (depth offset : Nat) → RowTree α (width depth)
  | 0, i => .single (f (packed >>> (bits*i)))
  | d+1, i => .fork (chunk f bits packed d i) (chunk f bits packed d (i + width d))
end PairLeaf180.W13.PackedX

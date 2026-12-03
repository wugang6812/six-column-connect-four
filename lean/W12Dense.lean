import W12Rigid
namespace PairLeaf180.W5.W12Dense
open AllEven W12Rigid

def count : Nat → Nat
  | 0 => 1
  | d+1 => count d + count d

def block {α : Type} (get : Nat → α) (start : Nat) : (depth : Nat) → RowTree α (count depth)
  | 0 => .single (get start)
  | d+1 => .fork (block get start d) (block get (start+count d) d)

def unpack {h} (dict : RowTree (Atom h) n) (fallback : Atom h) (v : Nat) : Row h :=
  ⟨fun c => (dict.lookup ((v >>> (9*c.val)) &&& 511)).getD fallback,
   v.testBit 54, (v >>> 55) &&& 262143, v >>> 73⟩

def packedBlock {h n} (dict : RowTree (Atom h) n) (fallback : Atom h) (data : Nat) (depth : Nat) :=
  block (fun i => unpack dict fallback ((data >>> (175*i)) &&& ((1 <<< 175) - 1))) 0 depth
end PairLeaf180.W5.W12Dense

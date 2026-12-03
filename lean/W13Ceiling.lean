import CeilingAndTallCol
import W10Rules

namespace PairLeaf180.W13.Ceiling
open SW AllEven MidCut MidCut.Check MidCut.XTable W5

/-- A K=10 row has six 11-bit key digits and six 20-bit reply fields.
    A reply field uses zero for an unavailable column and target zero for a win. -/
def unpack (v : Nat) : LiftCertNode :=
  let field (c : Col) := (v >>> (67 + 20 * c.val)) &&& 1048575
  let col (x : Nat) : Col := ⟨x % 6, Nat.mod_lt _ (by decide)⟩
  let inst := if v.testBit 66 then Instructions.pairLeaf (fun c => col (field c))
    else Instructions.replies fun c =>
      let f := field c
      if f = 0 then none else
        let x := f-1
        let d := x >>> 3
        some (col (x &&& 7), if d = 0 then .win else .node (d-1))
  ⟨v &&& 73786976294838206463, inst, .unused⟩

def width : Nat → Nat
  | 0 => 1
  | d+1 => width d + width d

/-- Each packed numeral holds a consecutive power-of-two run of 192-bit rows. -/
def chunk (packed : Nat) : (depth offset : Nat) → LiftTree (width depth)
  | 0, i => .single (unpack (packed >>> (192*i)))
  | d+1, i => .fork (chunk packed d i) (chunk packed d (i + width d))

abbrev Block {n : Nat} (K : Nat) (s : Columns) (t : LiftTree n) (i len : Nat) :=
  IndexedLiftCert.checkCeilingBlock K false s t i len = true

theorem join {n K s} {t : LiftTree n} {i a b : Nat}
    (l : Block K s t i a) (r : Block K s t (i+a) b) : Block K s t i (a+b) := by
  change (List.range' i (a+b)).all _ = true
  rw [← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨l,r⟩

theorem checked {n K s} {t : LiftTree n}
    (header : ceilingHeaderOK K s t = true) (allRows : Block K s t 0 n) :
    checkCeilingCert K false s t.toArray = true :=
  ceilingBlocks_all_ok header [n] (by simp) ⟨allRows, trivial⟩

def flatEntry (s : Columns) : Entry := ⟨s,fun _ => none,false,fun _ => none,fun _ => 0⟩

theorem pureAir_words (H : Nat) (s : Columns) : pureAirPos H s = wordsPos H s := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    change (if y < (s c).length then Cell.stone
      (if y < (s c).length then ((s c)[y]?).getD false else _) else Cell.air) =
      (if y < (s c).length then Cell.stone ((s c).getD y false) else Cell.air)
    by_cases h : y < (s c).length <;> simp [h, List.getD_eq_getElem?_getD]

/-- Transfer the frozen certificate to the precise cone used by W5Parent10. -/
theorem cone {K s nodes} {p : Rep}
    (cert : checkCeilingCert K false s nodes = true)
    (ev : p.pos.h % 2 = 0) (size : K+2 ≤ p.pos.h)
    (ranks : rootB p.pos.h (flatEntry s) = true)
    (same : samePosB (wordsPos p.pos.h s) p.pos = true) : ConeWin p := by
  let n := flatEntry s
  have bound : wordsPos p.pos.h n.words = p.pos :=
    samePosB_spec (wordsPos_stack _ _) (Complete.board6ToPos_stacks _ _) same
  obtain ⟨_,uniq,init⟩ := rootB_spec ranks
  intro r path
  have source : Cone (wordsPos p.pos.h n.words) r := bound.symm ▸ path
  obtain ⟨j,eq⟩ := leaf_cone_eq (wordsPos_stack _ _) uniq init r source
  have flat : airCuts n = true := by apply allCols_iff.mpr; intro c; rfl
  rw [eq, air_image flat, ← pureAir_words]
  apply ceiling_cert_sound cert
  · omega
  · simp; omega

#print axioms join
#print axioms checked
#print axioms cone
end PairLeaf180.W13.Ceiling

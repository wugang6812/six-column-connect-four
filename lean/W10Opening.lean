import W5Parent10
import HybridSoundness
namespace PairLeaf180.W10
open SW AllEven PairLeaf180.W5

def reaches (p q : Rep) : Nat → Bool
  | 0 => samePosP p q
  | d+1 => samePosP p q || (allowedRanksP p).any (fun k => reaches (stretchRep p k) q d)

theorem reaches_sound {p q : Rep} {d} (h : reaches p q d = true) : Cone p.pos q.pos := by
  induction d generalizing p with
  | zero =>
    rw [← samePosP_iff.mp h]
    exact .base _
  | succ d ih =>
    rcases Bool.or_eq_true_iff.mp h with eq | step
    · rw [← samePosP_iff.mp eq]
      exact .base _
    · obtain ⟨k,mem,yes⟩ := List.any_eq_true.mp step
      have allow := mem_allowedRanks.mp ((allowedRanksP_eq p) ▸ mem)
      exact .step k allow (by simpa only [stretch_pos allow] using ih yes)

def parentVariants : List Rep := [
  Parent10.parent,
  ⟨12,six ⟨1,1⟩ ⟨0,0⟩ ⟨5,10⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩,
  ⟨12,six ⟨1,1⟩ ⟨0,0⟩ ⟨7,42⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩,
  ⟨14,six ⟨1,1⟩ ⟨0,0⟩ ⟨7,42⟩ ⟨1,1⟩ ⟨0,0⟩ ⟨0,0⟩⟩]

def parentExt : Array (Bool × Rep) := (parentVariants.map (true,·)).toArray

theorem parentExtSound (a : ConeWin Parent10.low) (b : ConeWin Parent10.pivot) :
    ExtCertsSound parentExt := by
  have cover : parentVariants.all (fun q => reaches Parent10.parent q 2) = true := by decide +kernel
  intro i e he fit d path
  have mem : e ∈ parentVariants.map (true,·) :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? he)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  apply Parent10.ofChildren a b
  apply cone_trans (reaches_sound (List.all_eq_true.mp cover q hq))
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path

#print axioms reaches_sound
#print axioms parentExtSound
end PairLeaf180.W10

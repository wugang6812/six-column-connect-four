import PairedPlay

namespace PairLeaf180.MidCut
open SW

/-- A White response can exit to an established win or return to the family at
a strictly smaller measure. Both physical moves must be legal on that board. -/
theorem forcing_ladder {ι : Type} (p : ι → Pos) (measure : ι → Nat) (valid : ι → Prop)
    (start : ∀ i, valid i → (Four (p i) true ∧ ¬ Four (p i) false) ∨ Live (p i))
    (step : ∀ i, valid i → ∀ c, Free (p i) c →
      WWin true (play (p i) c false) ∨
      ∃ e j, Live (play (p i) c false) ∧ Free (play (p i) c false) e ∧
        play (play (p i) c false) e true = p j ∧ valid j ∧ measure j < measure i)
    (i : ι) (hi : valid i) : WWin false (p i) := by
  rcases start i hi with ⟨white,black⟩|live
  · exact .terminal white black
  apply WWin.black live
  intro c room
  rcases step i hi c room with done|⟨e,j,live',room',eq,ok,smaller⟩
  · exact done
  apply WWin.white live' e room'
  rw [eq]
  exact forcing_ladder p measure valid start step j ok
termination_by measure i
decreasing_by assumption

#print axioms forcing_ladder
end PairLeaf180.MidCut

import OddOpeningGlue

namespace C4W6OddWin.H5
open PairLeaf180.SW

private def flipCell : Cell → Cell
  | .air => .air
  | .floor => .floor
  | .stone x => .stone (!x)

/-- The height, every gravity frontier, and every non-stone cell are fixed. -/
def exchange (p : Pos) : Pos :=
  ⟨p.h, fun c => ⟨(p.col c).top, fun y => flipCell ((p.col c).read y)⟩⟩

private theorem stone (z : Cell) (x : Bool) :
    flipCell z = .stone (!x) ↔ z = .stone x := by
  cases z <;> cases x <;> simp [flipCell]

theorem exchange_four (p : Pos) (x : Bool) :
    Four (exchange p) (!x) ↔ Four p x := by
  simp only [Four, exchange, stone]

theorem exchange_play (p : Pos) (c : Col) (x : Bool) :
    exchange (play p c x) = play (exchange p) c (!x) := by
  refine Pos.ext rfl (funext fun j => ?_)
  by_cases h : j = c
  · subst j
    refine Axis.ext (by simp [exchange, play, putAxis]) (funext fun y => ?_)
    by_cases hy : y = (p.col c).top <;> simp [exchange, play, putAxis, hy, flipCell]
  · simp [exchange, play, h]

theorem exchange_live {p : Pos} (h : Live p) : Live (exchange p) :=
  ⟨fun hb => h.2.1 ((exchange_four p true).mp hb),
   fun hw => h.1 ((exchange_four p false).mp hw), h.2.2⟩

/-- Exchange the two stone colours and the turn in an actual WWin derivation.
    Every universal reply and existential move keeps its legal column. -/
theorem transport {t : Bool} {p : Pos} (w : WWin t p) :
    BWin (!t) (exchange p) := by
  induction w with
  | terminal white nb =>
    exact .terminal ((exchange_four _ true).mpr white)
      (fun h => nb ((exchange_four _ false).mp h))
  | black live _ ih =>
    refine .white (exchange_live live) (fun c hc => ?_)
    have h := ih c hc
    rw [exchange_play] at h
    exact h
  | white live c hc _ ih =>
    rw [exchange_play] at ih
    exact .black (exchange_live live) c hc ih

theorem exchange_empty (h : Nat) : exchange (emptyPos h) = emptyPos h := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun y => ?_))
  cases y <;> rfl

theorem preventWhite (h : Nat) (defense : ¬ BWin true (emptyPos h)) :
    ¬ WWin false (emptyPos h) := by
  intro w
  have b := transport w
  rw [exchange_empty] at b
  exact defense b

end C4W6OddWin.H5

import TheoryEven.Result

/-!
  C4W6AllEvenWin.lean (v2.0.0 — Pure-Theory Rewrite)
  Unconditional Machine-Verified Lean 4 Proof of the All-Even-Heights
  6-Column Connect Four Second-Player (`White`) Forced Win Characterization:
    (¬ SW.WWin false (emptyPos 2)) ∧ (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))
  Built from the 28-module symbolic theory under `TheoryEven/` with zero legacy strategy tables,
  zero Mathlib, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace PairLeaf180.AllEven

/-- Second player (White) wins 6-column Connect Four for every even board height `H = 2 * m ≥ 4`. -/
theorem c4w6_all_even_hge4 (m : Nat) (hm : 2 ≤ m) : SW.WWin false (emptyPos (2 * m)) :=
  c4w6_all_even_win m hm

end PairLeaf180.AllEven

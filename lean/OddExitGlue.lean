/-
  OddExitGlue.lean
  Reusable opening-tree reduction lemmas and turn-generalized `ShadowFile` root glue
  for assembling partial/complete branch proofs (`212`, `263`, `233`, `244`, `222`).

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddBundleSoundness

namespace C4W6OddWin.Bundle

open PairLeaf180
open PairLeaf180.SW
open C4W6OddWin
open C4W6OddWin.Shadow

private theorem no_white_four_airExtend_rep {p : OddRep}
    (hFit : ∀ c, (p.cols c).len ≤ p.h) (hNoW : oddRepFour p true = false) (n : Nat) :
    ¬ Four (airExtendPos p.pos n) true := by
  intro h4
  have h4_0 := (four_airExtendPos p.pos p.pos_stacks
    (fun c => by change (p.cols c).len ≤ p.h; exact hFit c) n true).mp h4
  have hT := (oddRepFour_spec p true).mpr h4_0
  rw [hT] at hNoW; cases hNoW

/-- Turn-generalized `ShadowFile` root bridge: proves `∀ j, BWin wt (airExtendPos p.pos j)`
    for either WTM (`wt = true`) or BTM (`wt = false`) from any checked infinite `ShadowFile` row `i`. -/
theorem shadowFile_root_air_bwin_turn {f : ShadowFile} {p : OddRep} {i : Nat} {wt : Bool}
    (ok : f.check = true) (hExt : ExtShadowSound f.extDeps)
    (hInf : f.exact = false) (hH : p.h = f.h0)
    (hFit : ∀ c, (p.cols c).len ≤ p.h)
    (hNoW : oddRepFour p true = false)
    (hRoot : (f.rows.lookup i).any (fun r => (r.white == wt) && sameColsP r.cols p.cols) = true) :
    ∀ j : Nat, BWin wt (airExtendPos p.pos j) := by
  obtain ⟨r, hLook, hBoth⟩ := (Option.any_eq_true _ _).mp hRoot
  obtain ⟨hW, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
  have hWT : r.white = wt := beq_iff_eq.mp hW
  have hColEq : packedColsList r.cols = packedColsList p.cols := sameColsP_iff.mp hSame
  have hPosEq : (OddRep.mk f.h0 r.cols).pos = p.pos := by
    rw [(OddRep.mk f.h0 r.cols).pos_eq_colsToPos, p.pos_eq_colsToPos, hH]
    exact congrArg (colsToPos f.h0) hColEq
  intro j
  have hNoWj : ¬ Four (airExtendPos (OddRep.mk f.h0 r.cols).pos j) true := by
    rw [hPosEq]
    exact no_white_four_airExtend_rep hFit hNoW j
  have hWin := f.sound_air ok hExt hLook j (by simp [hInf]) hNoWj
  rw [hWT, hPosEq] at hWin
  exact hWin

/-- Single Black move step across all air extensions `airExtendPos p.pos j`:
    if playing Black in column `c` yields a WTM win for all `j`, then `p` is a BTM win for all `j`. -/
theorem bwin_air_black_step {p : OddRep} {c : Col}
    (hFit : ∀ col, (p.cols col).len ≤ p.h)
    (hFree : (p.cols c).len < p.h)
    (hNoW : oddRepFour p true = false)
    (hChild : ∀ j : Nat, BWin true (airExtendPos (playOddRep p c false).pos j)) :
    ∀ j : Nat, BWin false (airExtendPos p.pos j) := by
  intro j
  have hNoWj := no_white_four_airExtend_rep hFit hNoW j
  have hFreeJ : Free (airExtendPos p.pos j) c := by
    change (p.cols c).len + 1 ≤ p.h + 2 * j
    omega
  by_cases hB4 : Four (airExtendPos p.pos j) false
  · exact .terminal hB4 hNoWj
  · apply BWin.black ⟨hB4, hNoWj, c, hFreeJ⟩ c hFreeJ
    have hEq : play (airExtendPos p.pos j) c false = airExtendPos (playOddRep p c false).pos j := by
      rw [← playOddRep_pos]; rfl
    rw [hEq]
    exact hChild j

/-- Single White branching step across all air extensions `airExtendPos p.pos j`:
    if every White reply `c ∈ 0..5` yields a BTM win for all `j`, then `p` is a WTM win for all `j`. -/
theorem bwin_air_white_step {p : OddRep}
    (hFreeAll : ∀ c : Col, (p.cols c).len < p.h)
    (hNoW : oddRepFour p true = false)
    (h0 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 0 true).pos j))
    (h1 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 1 true).pos j))
    (h2 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 2 true).pos j))
    (h3 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 3 true).pos j))
    (h4 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 4 true).pos j))
    (h5 : ∀ j : Nat, BWin false (airExtendPos (playOddRep p 5 true).pos j)) :
    ∀ j : Nat, BWin true (airExtendPos p.pos j) := by
  intro j
  have hFit : ∀ col, (p.cols col).len ≤ p.h := fun col => Nat.le_of_lt (hFreeAll col)
  have hNoWj := no_white_four_airExtend_rep hFit hNoW j
  have hFree0 : Free (airExtendPos p.pos j) 0 := by
    change (p.cols 0).len + 1 ≤ p.h + 2 * j; have := hFreeAll 0; omega
  by_cases hB4 : Four (airExtendPos p.pos j) false
  · exact .terminal hB4 hNoWj
  · apply BWin.white ⟨hB4, hNoWj, 0, hFree0⟩
    intro c _
    have hEq : play (airExtendPos p.pos j) c true = airExtendPos (playOddRep p c true).pos j := by
      rw [← playOddRep_pos]; rfl
    rw [hEq]
    match c with
    | ⟨0, _⟩ => exact h0 j
    | ⟨1, _⟩ => exact h1 j
    | ⟨2, _⟩ => exact h2 j
    | ⟨3, _⟩ => exact h3 j
    | ⟨4, _⟩ => exact h4 j
    | ⟨5, _⟩ => exact h5 j

/-- Lift an all-odd `seqOddRep h1 ms` proof to any higher same-parity base `h2 = h1 + 2 * d`. -/
theorem bwin_air_shift {h1 h2 : Nat} {ms : List Col} {wt : Bool}
    (hLe : h1 ≤ h2) (hPar : (h2 - h1) % 2 = 0)
    (hWin : ∀ j : Nat, BWin wt (airExtendPos (seqOddRep h1 ms).pos j)) :
    ∀ j : Nat, BWin wt (airExtendPos (seqOddRep h2 ms).pos j) := by
  intro j
  have hEq : airExtendPos (seqOddRep h2 ms).pos j =
      airExtendPos (seqOddRep h1 ms).pos ((h2 - h1) / 2 + j) := by
    simp only [seqOddRep_pos, seqPos_airExtend]
    congr 1; omega
  rw [hEq]
  exact hWin ((h2 - h1) / 2 + j)

/-- Combine an exact base height `h` proof with an all-odd `h + 2` proof into all-odd `h`. -/
theorem bwin_air_combine_base {h : Nat} {ms : List Col} {wt : Bool}
    (hBase : BWin wt (seqOddRep h ms).pos)
    (hTail : ∀ j : Nat, BWin wt (airExtendPos (seqOddRep (h + 2) ms).pos j)) :
    ∀ j : Nat, BWin wt (airExtendPos (seqOddRep h ms).pos j) := by
  intro j
  cases j with
  | zero =>
    have hEq : airExtendPos (seqOddRep h ms).pos 0 = (seqOddRep h ms).pos := by
      simp only [seqOddRep_pos, seqPos_airExtend, Nat.mul_zero, Nat.add_zero]
    rw [hEq]; exact hBase
  | succ k =>
    have hEq : airExtendPos (seqOddRep h ms).pos (k + 1) =
        airExtendPos (seqOddRep (h + 2) ms).pos k := by
      simp only [seqOddRep_pos, seqPos_airExtend]
      congr 1; omega
    rw [hEq]; exact hTail k

/-- `seqOddRep h (ms ++ [c]) = playOddRep (seqOddRep h ms) c (ms.length % 2 == 1)` helper
    (evaluated directly on concrete `OddRep` via `sameOddRepP`!). -/
theorem bwin_air_of_sameOddRep {p q : OddRep} {wt : Bool}
    (hSame : sameOddRepP p q = true)
    (hWin : ∀ j : Nat, BWin wt (airExtendPos q.pos j)) :
    ∀ j : Nat, BWin wt (airExtendPos p.pos j) := by
  have hEq : p.pos = q.pos := sameOddRepP_iff.mp hSame
  intro j
  rw [hEq]
  exact hWin j

end C4W6OddWin.Bundle

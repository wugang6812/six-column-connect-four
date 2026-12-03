import MidCutTerminal
import PairedPlay

/-!
# Middle-cut transfer, part 7: partially filled even-cut leaves are pairing-play positions

At a leaf, a parked column whose cut row `r` is even and which carries `k` filled virtual pairs `(B,W)` is exactly
the prefix of height `r + 2k` of the claim colouring of the zero-fill board (`claimColor` gives Black to even
zero-based rows and White to odd ones above an even column).  Hence, with Layer 0's pairing argument
(`paired_win`, public copy in `PairedPlay`), a PairLeaf certificate of the zero-fill image makes every such
partial fill a White win (`leaf_even_partial`).
-/

namespace PairLeaf180.MidCut

open SW
open Paired

theorem stone_color {s : Axis} (hs : Stack s) {y : Nat} (hy : y + 1 < s.top) :
    s.read (y + 1) = .stone (!(decide (s.read (y + 1) = .stone false))) := by
  obtain ⟨x, hx⟩ := hs.material (y + 1) (by omega) hy
  rw [hx]; cases x <;> simp

/-- An even parked column with `k` filled pairs is the prefix of height `r + 2k` of its claim colouring. -/
theorem prefix_parked_even {s : Axis} (hs : Stack s) {r : Nat} (top : s.top = r + 1) (ev : r % 2 = 0)
    (white : Nat → Bool) (hw : ∀ y, y < r → s.read (y + 1) = .stone (white y))
    (hc : ∀ y, r ≤ y → white y = decide (y % 2 = 1)) (k : Nat) :
    prefixAxis (r + 2 * k) white = imgAxis s r false true k := by
  apply Axis.ext
  · simp [prefixAxis, imgAxis]; omega
  · funext y
    cases y with
    | zero => simp [prefixAxis, imgAxis, hs.floor]
    | succ y =>
      dsimp only [prefixAxis, imgAxis, pairCell]
      by_cases a : y + 1 ≤ r
      · have : y < r + 2 * k := by omega
        rw [if_pos this, if_pos a, hw y (by omega)]
      · rw [if_neg a]
        by_cases b : y + 1 ≤ r + 2 * k
        · have : y < r + 2 * k := by omega
          rw [if_pos this, if_pos b, hc y (by omega)]
          by_cases q : y % 2 = 1
          · have : ¬ (y + 1 - r) % 2 = 1 := by omega
            rw [if_neg this]; simp [q]
          · have : (y + 1 - r) % 2 = 1 := by omega
            rw [if_pos this]; simp [q]
        · have : ¬ y < r + 2 * k := by omega
          rw [if_neg this, if_neg b, hs.air _ (by omega)]

/-- Partial fills of even parked columns at a leaf are White wins once the zero-fill image is a PairLeaf. -/
theorem leaf_even_partial {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat}
    (hH : Q.h % 2 = 0) (g : Good Q cs) (f : FillOK j Q cs m)
    (oddEmpty : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 1 → m c = 0)
    {M : CrossPairing (posToBoard6 (img j Q cs zeroFill))}
    (cert : PairLeafProp (img j Q cs zeroFill).h (posToBoard6 (img j Q cs zeroFill)) M)
    (nb : ¬ Four (img j Q cs m) false) : WWin false (img j Q cs m) := by
  let Z := img j Q cs zeroFill
  let b := posToBoard6 Z
  obtain ⟨o, valid⟩ := exists_orientation M
  -- heights of the partial fill
  let t : Rank := fun c => b.ht c + 2 * (match cs c with
    | none => 0
    | some (r, _, _) => if (Q.col c).top = r + 1 then m c else 0)
  have zst : ∀ c, Stack (Z.col c) := fun c => by
    change Stack (imgCol j Q cs zeroFill c)
    unfold imgCol
    cases h : cs c with
    | none => exact g.stack c
    | some t => obtain ⟨r, p0, p1⟩ := t; exact imgAxis_stack (g.stack c) (g.below c r p0 p1 h) p0 p1 _
  have colEq : ∀ c, prefixAxis (t c) (claimColor b o c) = imgCol j Q cs m c := by
    intro c
    have base : prefixAxis (b.ht c) (claimColor b o c) = Z.col c := by
      have h1 := congrArg (fun p => p.col c) (initial_prefix Z.h b o)
      have h2 := congrArg (fun p => p.col c) (board6ToPos_posToBoard6 Z zst)
      exact h1.trans h2
    cases h : cs c with
    | none =>
      have e : t c = b.ht c := by simp [t, h]
      rw [e, base]; change imgCol j Q cs zeroFill c = imgCol j Q cs m c
      unfold imgCol; rw [h]
    | some tt =>
      obtain ⟨r, p0, p1⟩ := tt
      by_cases top : (Q.col c).top = r + 1
      · -- parked column
        have zc : Z.col c = Q.col c := imgCol_zero_parked h top
        have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
        have bw := g.parkedBW c r p0 p1 h top
        have e : t c = r + 2 * m c := by simp [t, h, top, bht]
        by_cases ev : r % 2 = 0
        · rw [e]
          have mc : imgCol j Q cs m c = imgAxis (Q.col c) r false true (m c) := by
            unfold imgCol fillOf; rw [h]; simp only; rw [if_pos top, bw.1, bw.2]
          rw [mc]
          apply prefix_parked_even (g.stack c) top ev
          · intro y hy
            have hlt : y < b.ht c := by omega
            simp only [claimColor, if_pos hlt]
            change (Q.col c).read (y + 1) = .stone (!(decide ((Z.col c).read (y + 1) = .stone false)))
            rw [zc]; exact stone_color (g.stack c) (by omega)
          · intro y hy
            have hlt : ¬ y < b.ht c := by omega
            have hodd : ¬ (b.ht c % 2 = 1 ∧ y = b.ht c) := by omega
            simp only [claimColor, if_neg hlt, if_neg hodd]
        · have m0 : m c = 0 := oddEmpty c r p0 p1 h top (by omega)
          have e' : t c = b.ht c := by rw [e, m0, bht]; omega
          rw [e', base]; change imgCol j Q cs zeroFill c = imgCol j Q cs m c
          unfold imgCol fillOf; rw [h]; simp only; rw [if_pos top, if_pos top, m0]; rfl
      · have e : t c = b.ht c := by simp [t, h, top]
        rw [e, base]; change imgCol j Q cs zeroFill c = imgCol j Q cs m c
        unfold imgCol fillOf; rw [h]; simp only; rw [if_neg top, if_neg top]
  have posEq : prefixPos Z.h t (claimColor b o) = img j Q cs m := by
    apply Pos.ext
    · rfl
    · funext c; exact colEq c
  have heights : PairedHeights Z.h b M t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c; simp only [t]; omega
    · intro c
      have cap := g.cap c
      simp only [t]
      cases h : cs c with
      | none =>
        simp only
        have : b.ht c = (Q.col c).top - 1 := by
          change (Z.col c).top - 1 = _; change (imgCol j Q cs zeroFill c).top - 1 = _
          unfold imgCol; rw [h]
        change b.ht c + 2 * 0 ≤ Q.h + 2 * j; omega
      | some tt =>
        obtain ⟨r, p0, p1⟩ := tt
        simp only
        by_cases top : (Q.col c).top = r + 1
        · rw [if_pos top]
          have zc : Z.col c = Q.col c := imgCol_zero_parked h top
          have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
          have := f.le c ⟨r, p0, p1, h, top⟩
          rw [bht]; change r + 2 * m c ≤ Q.h + 2 * j; omega
        · rw [if_neg top]
          have zc : Z.col c = imgAxis (Q.col c) r p0 p1 j := imgCol_zero_passed h top
          have bht : b.ht c = (Q.col c).top - 1 + 2 * j := by
            change (Z.col c).top - 1 = _; rw [zc]; simp [imgAxis]; have := (g.stack c).positive; omega
          rw [bht]; change (Q.col c).top - 1 + 2 * j + 2 * 0 ≤ Q.h + 2 * j; omega
    · intro c
      simp only [t]
      cases h : cs c with
      | none => right; simp
      | some tt =>
        obtain ⟨r, p0, p1⟩ := tt
        simp only
        by_cases top : (Q.col c).top = r + 1
        · rw [if_pos top]
          have zc : Z.col c = Q.col c := imgCol_zero_parked h top
          have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
          by_cases ev : r % 2 = 0
          · left; rw [bht]; omega
          · right; rw [oddEmpty c r p0 p1 h top (by omega)]; simp
        · rw [if_neg top]; right; simp
    · intro c odd
      have untouched : ∀ d, b.ht d % 2 = 1 → t d = b.ht d := by
        intro d od
        simp only [t]
        cases h : cs d with
        | none => simp
        | some tt =>
          obtain ⟨r, p0, p1⟩ := tt
          simp only
          by_cases top : (Q.col d).top = r + 1
          · rw [if_pos top]
            have zc : Z.col d = Q.col d := imgCol_zero_parked h top
            have bht : b.ht d = r := by change (Z.col d).top - 1 = r; rw [zc]; omega
            rw [oddEmpty d r p0 p1 h top (by rw [← bht]; exact od)]; simp
          · rw [if_neg top]; simp
      rw [untouched c odd, untouched (M.partner c) (M.partner_odd c odd)]
      simp
  have even : Z.h % 2 = 0 := by change (Q.h + 2 * j) % 2 = 0; omega
  have win := paired_win even cert _ t o rfl valid heights (by rw [posEq]; exact nb)
  rw [posEq] at win
  exact win

theorem imgCol_parked {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {r : Nat} {p0 p1 : Bool}
    (h : cs c = some (r, p0, p1)) (top : (Q.col c).top = r + 1) :
    imgCol j Q cs m c = imgAxis (Q.col c) r p0 p1 (m c) := by
  unfold imgCol fillOf; rw [h]; simp only; rw [if_pos top]

theorem imgCol_passed {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} {r : Nat} {p0 p1 : Bool}
    (h : cs c = some (r, p0, p1)) (top : ¬ (Q.col c).top = r + 1) :
    imgCol j Q cs m c = imgAxis (Q.col c) r p0 p1 j := by
  unfold imgCol fillOf; rw [h]; simp only; rw [if_neg top]

theorem imgCol_none {j : Nat} {Q : Pos} {cs : CutState} {m : Col → Nat} {c : Col} (h : cs c = none) :
    imgCol j Q cs m c = Q.col c := by
  unfold imgCol; rw [h]

/-- Generalisation of `leaf_even_partial`: the base board `img j Q cs m0` keeps the fills of the odd parked columns
    and empties the even ones; a PairLeaf certificate of the base makes every partial fill of the even parked
    columns a White win. -/
theorem leaf_partial {j : Nat} {Q : Pos} {cs : CutState} {m m0 : Col → Nat}
    (hH : Q.h % 2 = 0) (g : Good Q cs) (f : FillOK j Q cs m) (f0 : FillOK j Q cs m0)
    (oddSame : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 1 → m0 c = m c)
    (evenEmpty : ∀ c r p0 p1, cs c = some (r, p0, p1) → (Q.col c).top = r + 1 → r % 2 = 0 → m0 c = 0)
    {M : CrossPairing (posToBoard6 (img j Q cs m0))}
    (cert : PairLeafProp (img j Q cs m0).h (posToBoard6 (img j Q cs m0)) M)
    (nb : ¬ Four (img j Q cs m) false) : WWin false (img j Q cs m) := by
  let Z := img j Q cs m0
  let b := posToBoard6 Z
  obtain ⟨o, valid⟩ := exists_orientation M
  let ext : Col → Nat := fun c => match cs c with
    | none => 0
    | some (r, _, _) => if (Q.col c).top = r + 1 ∧ r % 2 = 0 then m c else 0
  let t : Rank := fun c => b.ht c + 2 * ext c
  have zst : ∀ c, Stack (Z.col c) := fun c => by
    change Stack (imgCol j Q cs m0 c)
    unfold imgCol
    cases h : cs c with
    | none => exact g.stack c
    | some t => obtain ⟨r, p0, p1⟩ := t; exact imgAxis_stack (g.stack c) (g.below c r p0 p1 h) p0 p1 _
  have zcap : ∀ c, b.ht c ≤ Z.h := by
    intro c
    change (imgCol j Q cs m0 c).top - 1 ≤ Q.h + 2 * j
    rw [imgCol_top]; have := fillOf_le f0 c; have := g.cap c; omega
  have base : ∀ c, prefixAxis (b.ht c) (claimColor b o c) = Z.col c := by
    intro c
    have h1 := congrArg (fun p => p.col c) (initial_prefix Z.h b o)
    have h2 := congrArg (fun p => p.col c) (board6ToPos_posToBoard6 Z zst)
    exact h1.trans h2
  -- classification of a column for the extension
  have extCases : ∀ c, (ext c = 0 ∧ Z.col c = imgCol j Q cs m c) ∨
      (∃ r, cs c = some (r, false, true) ∧ (Q.col c).top = r + 1 ∧ r % 2 = 0 ∧ ext c = m c ∧ Z.col c = Q.col c) := by
    intro c
    cases h : cs c with
    | none =>
      left; refine ⟨by simp [ext, h], ?_⟩
      change imgCol j Q cs m0 c = imgCol j Q cs m c
      rw [imgCol_none h, imgCol_none h]
    | some tt =>
      obtain ⟨r, p0, p1⟩ := tt
      by_cases top : (Q.col c).top = r + 1
      · by_cases ev : r % 2 = 0
        · right
          have bw := g.parkedBW c r p0 p1 h top
          refine ⟨r, by rw [bw.1, bw.2], top, ev, by simp [ext, h, top, ev], ?_⟩
          change imgCol j Q cs m0 c = Q.col c
          rw [imgCol_parked h top, evenEmpty c r p0 p1 h top ev, imgAxis_zero]
        · left
          refine ⟨by simp [ext, h, top, ev], ?_⟩
          change imgCol j Q cs m0 c = imgCol j Q cs m c
          rw [imgCol_parked h top, imgCol_parked h top, oddSame c r p0 p1 h top (by omega)]
      · left
        refine ⟨by simp [ext, h, top], ?_⟩
        change imgCol j Q cs m0 c = imgCol j Q cs m c
        rw [imgCol_passed h top, imgCol_passed h top]
  have colEq : ∀ c, prefixAxis (t c) (claimColor b o c) = imgCol j Q cs m c := by
    intro c
    rcases extCases c with ⟨e0, zc⟩ | ⟨r, h, top, ev, em, zc⟩
    · have : t c = b.ht c := by simp only [t, e0]; omega
      rw [this, base c, zc]
    · have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
      have : t c = r + 2 * m c := by simp only [t, em, bht]
      rw [this, imgCol_parked h top]
      apply prefix_parked_even (g.stack c) top ev
      · intro y hy
        have hlt : y < b.ht c := by omega
        simp only [claimColor, if_pos hlt]
        change (Q.col c).read (y + 1) = .stone (!(decide ((Z.col c).read (y + 1) = .stone false)))
        rw [zc]; exact stone_color (g.stack c) (by omega)
      · intro y hy
        have hlt : ¬ y < b.ht c := by omega
        have hodd : ¬ (b.ht c % 2 = 1 ∧ y = b.ht c) := by omega
        simp only [claimColor, if_neg hlt, if_neg hodd]
  have posEq : prefixPos Z.h t (claimColor b o) = img j Q cs m := by
    apply Pos.ext
    · rfl
    · funext c; exact colEq c
  have heights : PairedHeights Z.h b M t := by
    refine ⟨fun c => by simp only [t]; omega, ?_, ?_, ?_⟩
    · intro c
      rcases extCases c with ⟨e0, _⟩ | ⟨r, h, top, ev, em, zc⟩
      · simp only [t, e0]; have := zcap c; omega
      · have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
        have := f.le c ⟨r, false, true, h, top⟩
        have := g.cap c
        simp only [t, em, bht]; change r + 2 * m c ≤ Q.h + 2 * j; omega
    · intro c
      rcases extCases c with ⟨e0, _⟩ | ⟨r, h, top, ev, em, zc⟩
      · right; simp only [t, e0]; omega
      · left
        have bht : b.ht c = r := by change (Z.col c).top - 1 = r; rw [zc]; omega
        simp only [t, em, bht]; omega
    · have untouched : ∀ d, b.ht d % 2 = 1 → t d = b.ht d := by
        intro d od
        rcases extCases d with ⟨e0, _⟩ | ⟨r, h, top, ev, em, zc⟩
        · simp only [t, e0]; omega
        · have bht : b.ht d = r := by change (Z.col d).top - 1 = r; rw [zc]; omega
          omega
      intro c odd
      rw [untouched c odd, untouched (M.partner c) (M.partner_odd c odd)]
      simp
  have even : Z.h % 2 = 0 := by change (Q.h + 2 * j) % 2 = 0; omega
  have win := paired_win even cert _ t o rfl valid heights (by rw [posEq]; exact nb)
  rw [posEq] at win
  exact win

end PairLeaf180.MidCut

/-
  OddShadowResume.lean
  Resumable OddPairLeaf theorem (shadowPaint + oddPairLeaf_shadow_resume):
  proves that any checked OddPairLeaf (multiCap, stacked2A, stacked2B)
  remains a forced Black win (BWin true) from any pre-filled height vector 	
  whose overflow columns above cols are odd-length regular columns filled with
  alternating (White, Black) pairs.

  Kept separate from OddPairLeaf.lean so frozen/already-compiled finite base
  layers remain untouched.
  Zero sorry, zero custom axioms (propext, Classical.choice, Quot.sound only).
-/

import OddPairLeaf

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open PairLeaf180.Encoding (Line)

-- ============================================================================
-- 4. Kind 1 Soundness (MultiCap + Optional Timing)
-- ============================================================================

private def claimKind1 (cols : Col → List Bool) (cstar : Col) (o : Col → Bool)
    (c : Col) (y : Nat) : Bool :=
  if hy : y < (cols c).length then !((cols c)[y]'hy)
  else if c == cstar then decide (y % 2 = 0)
  else if (cols c).length % 2 == 0 && y == (cols c).length then o c
  else decide (y % 2 = 1)

private theorem claimKind1_base (cols : Col → List Bool) (cstar : Col) (o : Col → Bool)
    (c : Col) (y : Nat) (hy : y < (cols c).length) :
    claimKind1 cols cstar o c y = !(cellIsBlack cols c y) := by
  unfold claimKind1
  rw [dite_eq_left hy]
  unfold cellIsBlack
  rw [List.getElem?_eq_getElem hy]
  cases (cols c)[y]'hy <;> rfl

private theorem claimKind1_initial (H : Nat) (cols : Col → List Bool) (cstar : Col) (o : Col → Bool) :
    prefixPos H (fun c => (cols c).length) (claimKind1 cols cstar o) = colsToPos H cols := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    by_cases hy : y < (cols c).length
    · simp [prefixPos, prefixAxis, colsToPos, colsToAxis, claimKind1, hy]
    · simp [prefixPos, prefixAxis, colsToPos, colsToAxis, hy]

private structure Kind1Heights (H : Nat) (cols : Col → List Bool) (cstar : Col)
    (bstar : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarBound : t cstar < bstar ∧ t cstar % 2 = 0
  otherBound : ∀ c, c ≠ cstar → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c d, partnerOf pairs c = some d →
    ((cols c).length < t c ↔ (cols d).length < t d)

private theorem kind1Heights_cap {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hbLt : bstar < H) (s : Kind1Heights H cols cstar bstar pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hc : c = cstar
  · subst hc; have := s.cstarBound.1; omega
  · exact (s.otherBound c hc).2

private theorem kind1Heights_init {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs)
    (hFit : ∀ c, (cols c).length ≤ H)
    (hbGe : (cols cstar).length + 1 ≤ bstar) :
    Kind1Heights H cols cstar bstar pairs (fun c => (cols c).length) := by
  refine ⟨fun _ => Nat.le_refl _, ⟨by omega, ep.cstarEven⟩, ?_, fun _ _ => Or.inr rfl, fun _ _ _ => by simp⟩
  intro c _
  refine ⟨fun hlt => ?_, hFit c⟩
  have hspec := capOther_lt_spec hlt
  have hst := startRow_ge cols c
  omega

private def reorientPair (_pairs : List (Col × Col)) (o : Col → Bool) (c d : Col) (j : Col) : Bool :=
  if j == c then true else if j == d then false else o j

private theorem reorientPair_valid {cols : Col → List Bool} {cstar : Col} {pairs : List (Col × Col)}
    (ep : EvenPairing cols cstar pairs) {o : Col → Bool} (hValid : ValidPairOrient pairs o)
    {c d : Col} (hcd : partnerOf pairs c = some d) :
    ValidPairOrient pairs (reorientPair pairs o c d) := by
  obtain ⟨hdc, hdne, _, _, _, _⟩ := partnerOf_symm ep hcd
  intro x y hxy
  by_cases hxc : x = c
  · subst hxc
    rw [hcd] at hxy; cases hxy
    simp [reorientPair, hdne]
  · by_cases hxd : x = d
    · subst hxd
      rw [hdc] at hxy; cases hxy
      simp [reorientPair, hdne]
    · have hyc : y ≠ c := fun h => by
        subst h
        obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
        rw [hcd] at hyx; cases hyx
        exact hxd rfl
      have hyd : y ≠ d := fun h => by
        subst h
        obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
        rw [hdc] at hyx; cases hyx
        exact hxc rfl
      simpa [reorientPair, hxc, hxd, hyc, hyd] using hValid x y hxy

private theorem claimKind1_wMax {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (s : Kind1Heights H cols cstar bstar pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimKind1 cols cstar o col y = true) :
    wMaxKind1 H cols cstar bstar o col y = true := by
  unfold wMaxKind1
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimKind1_base cols cstar o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack] at hnb
      rw [List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimKind1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have := s.cstarBound.1
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      have hcapY : y < capOther H cols col := by
        by_cases hcapLt : capOther H cols col < H
        · have := (s.otherBound col hcs).1 hcapLt
          omega
        · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
          rw [hcapEq]
          rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
          · have := (s.otherBound col hcs).2; omega
          · exact hFree
      by_cases hodd : (cols col).length % 2 = 1
      · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
        simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
        simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
        have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
        rw [hst]
        exact ⟨by omega, hcapY, hWhite⟩
      · have hev : (cols col).length % 2 = 0 := by omega
        have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hyEq : y = (cols col).length
        · subst hyEq
          simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
          exact Or.inl ⟨rfl, hWhite⟩
        · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
          simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          right
          unfold baseWOther
          rw [decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
          rw [hst]
          exact ⟨by omega, hcapY, hWhite⟩

private theorem bMaxKind1_is_black {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool} {c : Col} {y : Nat}
    (hb : bMaxKind1 H cols cstar bstar o c y = true) :
    claimKind1 cols cstar o c y = false := by
  unfold bMaxKind1 at hb
  rcases Bool.or_eq_true_iff.mp hb with hBase | hAbove
  · have hlt := cellIsBlack_lt hBase
    rw [claimKind1_base cols cstar o c y hlt, hBase]
    rfl
  · unfold claimKind1
    by_cases hcs : c = cstar
    · subst c
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hAbove
      have hge : ¬ y < (cols cstar).length := by omega
      simp [hge, show ¬ y % 2 = 0 by omega]
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hAbove ⊢
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseBOther, decide_eq_true_eq] at hAbove
        have hst : startRow cols c = (cols c).length := by simp [startRow, hodd]
        rw [hst] at hAbove
        have hge : ¬ y < (cols c).length := by omega
        have hnotEv : ((cols c).length % 2 == 0) = false := by simp; omega
        simp [hge, hnotEv, show ¬ y % 2 = 1 by omega]
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hAbove
        rcases hAbove with ⟨rfl, hof⟩ | hB
        · have hev : (cols c).length % 2 = 0 := by omega
          simp [hev, hof]
        · unfold baseBOther at hB
          rw [decide_eq_true_eq] at hB
          have hst : startRow cols c = (cols c).length + 1 := by simp [startRow, hnotOdd]
          rw [hst] at hB
          have hge : ¬ y < (cols c).length := by omega
          have hne : (y == (cols c).length) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [hge, hne, show ¬ y % 2 = 1 by omega]

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init bound : Nat)
    (hInit : init ≤ bound) (hAll : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons a rest ih =>
    apply ih (max init (f a))
    · have ha := hAll a (by simp)
      omega
    · intro x hx
      exact hAll x (by simp [hx])

private theorem timingMinH_le_t {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (ep : EvenPairing cols cstar pairs)
    (s : Kind1Heights H cols cstar bstar pairs t)
    {a : Line} {baseY : Nat} {last : Fin 4}
    (hUpper : ∀ j : Fin 4, baseY + a.dy j ≤ t (a.col j))
    (hEarlier : ∀ j : Fin 4, j ≠ last → baseY + a.dy j < t (a.col j))
    (hWhite : ∀ j : Fin 4, claimKind1 cols cstar o (a.col j) (baseY + a.dy j) = true) :
    ∀ c : Col, timingMinH cols pairs a baseY last c ≤ t c := by
  have hRaw : ∀ c : Col, rawMinH cols pairs a baseY last c ≤ t c := by
    intro c
    apply foldl_max_le _ _ _ _ (s.extendsBase c)
    intro j _
    unfold slotContrib
    dsimp only
    let cj := a.col j
    let rj := baseY + a.dy j
    change (if rj < (cols cj).length then 0
      else if j == last then if c == cj then rj else 0
      else if (partnerOf pairs cj).isSome && rj == (cols cj).length then
        if c == cj || partnerOf pairs cj == some c then (cols c).length + 1 else 0
      else if c == cj then rj + 2 else 0) ≤ t c
    by_cases hlt : rj < (cols cj).length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hjl : j = last
      · simp only [hjl, beq_self_eq_true, ↓reduceIte]
        by_cases hccj : c = cj
        · subst c
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hUpper j
        · simp [hccj]
      · have hjlf : (j == last) = false := beq_eq_false_iff_ne.mpr hjl
        simp only [hjlf, Bool.false_eq_true, ↓reduceIte]
        have hjLtT : rj < t cj := hEarlier j hjl
        by_cases hCross : (partnerOf pairs cj).isSome = true ∧ rj = (cols cj).length
        · have hCrossB : ((partnerOf pairs cj).isSome && (rj == (cols cj).length)) = true := by
            simp [hCross.1, hCross.2]
          simp only [hCrossB, ↓reduceIte]
          by_cases hcHit : (c == cj) = true ∨ partnerOf pairs cj = some c
          · have hHitB : ((c == cj) || (partnerOf pairs cj == some c)) = true := by
              rcases hcHit with h1 | h2
              · simp [h1]
              · simp [h2]
            simp only [hHitB, ↓reduceIte]
            rcases hcHit with h1 | h2
            · have hccj : c = cj := beq_iff_eq.mp h1
              subst c
              omega
            · have hSync := s.crossSync cj c h2
              have hlt1 : (cols cj).length < t cj := by omega
              have hlt2 : (cols c).length < t c := hSync.mp hlt1
              omega
          · have hHitF : ((c == cj) || (partnerOf pairs cj == some c)) = false := by
              cases h1 : (c == cj) <;> cases h2 : (partnerOf pairs cj == some c) <;> simp_all
            simp [hHitF]
        · have hCrossF : ((partnerOf pairs cj).isSome && (rj == (cols cj).length)) = false := by
            cases h1 : (partnerOf pairs cj).isSome <;> cases h2 : (rj == (cols cj).length) <;> simp_all
          simp only [hCrossF, Bool.false_eq_true, ↓reduceIte]
          by_cases hccj : c = cj
          · subst c
            simp only [beq_self_eq_true, ↓reduceIte]
            have hwj : claimKind1 cols cstar o cj rj = true := hWhite j
            unfold claimKind1 at hwj
            rw [dite_eq_right hlt] at hwj
            by_cases hcs : cj = cstar
            · rw [hcs] at hwj hjLtT ⊢
              simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hwj
              have hte := s.cstarBound.2
              omega
            · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hwj
              have hNotCrossCell : ¬ ((cols cj).length % 2 = 0 ∧ rj = (cols cj).length) := by
                rintro ⟨hev, heq⟩
                obtain ⟨d, hcd, _⟩ := ep.partner_some cj hev hcs
                exact hCross ⟨by simp [hcd], heq⟩
              have hncB : (((cols cj).length % 2 == 0) && (rj == (cols cj).length)) = false := by
                cases h1 : ((cols cj).length % 2 == 0) <;> cases h2 : (rj == (cols cj).length) <;> simp_all
              simp only [hncB, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hwj
              have htOdd : t cj % 2 = 1 := by
                rcases s.otherParity cj hcs with hodd | hbase
                · exact hodd
                · omega
              omega
          · simp [hccj]
  intro c
  unfold timingMinH
  cases hp : partnerOf pairs c with
  | none => exact hRaw c
  | some pc =>
    dsimp only
    by_cases hTrig : rawMinH cols pairs a baseY last c > (cols c).length ∨
        rawMinH cols pairs a baseY last pc > (cols pc).length
    · have hTrigB : (decide (rawMinH cols pairs a baseY last c > (cols c).length) ||
          decide (rawMinH cols pairs a baseY last pc > (cols pc).length)) = true := by
        rcases hTrig with h1 | h2
        · simp [h1]
        · simp [h2]
      simp only [hTrigB, ↓reduceIte]
      have h1 := hRaw c
      have h2 := hRaw pc
      have hSync := s.crossSync c pc hp
      have hltC : (cols c).length < t c := by
        rcases hTrig with ha | hb
        · omega
        · exact hSync.mpr (by omega)
      omega
    · have hTrigF : (decide (rawMinH cols pairs a baseY last c > (cols c).length) ||
          decide (rawMinH cols pairs a baseY last pc > (cols pc).length)) = false := by
        have h1 : ¬ rawMinH cols pairs a baseY last c > (cols c).length := fun h => hTrig (Or.inl h)
        have h2 : ¬ rawMinH cols pairs a baseY last pc > (cols pc).length := fun h => hTrig (Or.inr h)
        simp [h1, h2]
      simp only [hTrigF, Bool.false_eq_true, ↓reduceIte]
      exact hRaw c

private theorem wMaxKind1_bound {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H) (hbLt : bstar < H) :
    ∀ c y, wMaxKind1 H cols cstar bstar o c y = true → y < H := by
  intro c y hw
  unfold wMaxKind1 at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseWOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

private theorem bMaxKind1_bound {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o : Col → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H) (hbLt : bstar < H) :
    ∀ c y, bMaxKind1 H cols cstar bstar o c y = true → y < H := by
  intro c y hb
  unfold bMaxKind1 at hb
  rcases Bool.or_eq_true_iff.mp hb with hB | hA
  · have := cellIsBlack_lt hB; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      omega
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hodd : (cols c).length % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseBOther, decide_eq_true_eq] at hA
        have := capOther_le H cols c; omega
      · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          baseBOther] at hA
        rcases hA with ⟨rfl, _⟩ | hB
        · have := hFit c; omega
        · have := capOther_le H cols c; omega

private theorem wMaxKind1_agree {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o1 o2 : Col → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    wMaxKind1 H cols cstar bstar o1 = wMaxKind1 H cols cstar bstar o2 := by
  funext c y
  unfold wMaxKind1
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hodd : (cols c).length % 2 = 1
    · simp [hcs, hodd]
    · have hev : (cols c).length % 2 = 0 := by omega
      have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
      simp [hcs, hnotOdd, hAgree c hev hcs]

private theorem bMaxKind1_agree {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {o1 o2 : Col → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    bMaxKind1 H cols cstar bstar o1 = bMaxKind1 H cols cstar bstar o2 := by
  funext c y
  unfold bMaxKind1
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hodd : (cols c).length % 2 = 1
    · simp [hcs, hodd]
    · have hev : (cols c).length % 2 = 0 := by omega
      have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
      simp [hcs, hnotOdd, hAgree c hev hcs]

private theorem white_safe_kind1 {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {allowTiming : Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs) (hbLt : bstar < H)
    (hOrients : ∀ o ∈ allPairOrients pairs,
      let wMax := wMaxKind1 H cols cstar bstar o
      let bMax := bMaxKind1 H cols cstar bstar o
      (!hasFourBounded H wMax || (allowTiming && checkTimingOrientation H cols cstar bstar pairs wMax bMax)) = true)
    {t : Rank} {o : Col → Bool} (hValid : ValidPairOrient pairs o)
    (s : Kind1Heights H cols cstar bstar pairs t)
    {c : Col} (hFree : t c < H)
    (hNoB : ¬ Four (prefixPos H t (claimKind1 cols cstar o)) false)
    (hNoW : ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true) :
    ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) true := by
  intro hFourW
  have hCap := kind1Heights_cap hbLt s
  obtain ⟨w, hCells⟩ := (four_prefix (bump_cap hCap hFree) _ _).mp hFourW
  obtain ⟨o', ho'Mem, ho'Agree⟩ := allPairOrients_covers ep hValid
  have hwEq : wMaxKind1 H cols cstar bstar o' = wMaxKind1 H cols cstar bstar o :=
    wMaxKind1_agree ho'Agree
  have hbEq : bMaxKind1 H cols cstar bstar o' = bMaxKind1 H cols cstar bstar o :=
    bMaxKind1_agree ho'Agree
  have hWCells : ∀ i : Fin 4, wMaxKind1 H cols cstar bstar o (w.col i) (w.row i) = true :=
    fun i => claimKind1_wMax s hFree (hCells i).1 (hCells i).2
  have hWFour : hasFourBounded H (wMaxKind1 H cols cstar bstar o') = true := by
    rw [hasFourBounded_iff (wMaxKind1_bound hOdd hFit hbLt), hasFour_window, hwEq]
    exact ⟨w, hWCells⟩
  have hCheck := hOrients o' ho'Mem
  simp only [hWFour, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCheck
  have hTiming := hCheck.2
  rw [hwEq, hbEq] at hTiming
  obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
  have hBaseLt : baseY < H := by
    obtain ⟨i0, hi0⟩ := line_has_zero_dy a
    have h0 := hWCells i0
    simp only [Encoding.win_col, Encoding.win_row, hi0, Nat.add_zero] at h0
    exact wMaxKind1_bound hOdd hFit hbLt _ _ h0
  unfold checkTimingOrientation at hTiming
  simp only [List.all_eq_true, List.mem_range] at hTiming
  have hLine := hTiming baseY hBaseLt a (Encoding.lines.mem a)
  have hCond : ∀ x ∈ (Encoding.fins 4).xs,
      wMaxKind1 H cols cstar bstar o (a.col x) (baseY + a.dy x) = true :=
    fun i _ => by simpa only [Encoding.win_col, Encoding.win_row] using hWCells i
  rw [ite_eq_left hCond] at hLine
  -- Find the newly placed cell `last`
  have hLastEx : ∃ last : Fin 4, a.col last = c ∧ baseY + a.dy last = t c := by
    apply Classical.byContradiction
    intro hNone
    apply hNoW
    apply (four_prefix hCap _ _).mpr
    refine ⟨a.win baseY, fun i => ⟨?_, (hCells i).2⟩⟩
    rcases below_bump (hCells i).1 with hOld | ⟨hCol, hRow⟩
    · exact hOld
    · simp only [Encoding.win_col, Encoding.win_row] at hCol hRow
      exact False.elim (hNone ⟨i, hCol, hCol ▸ hRow⟩)
  obtain ⟨last, hLastCol, hLastRow⟩ := hLastEx
  have hUpper : ∀ j : Fin 4, baseY + a.dy j ≤ t (a.col j) := by
    intro j
    rcases below_bump (hCells j).1 with hOld | ⟨_, hRow⟩
    · simp only [Encoding.win_col, Encoding.win_row] at hOld; omega
    · simp only [Encoding.win_col, Encoding.win_row] at hRow; omega
  have hEarlier : ∀ j : Fin 4, j ≠ last → baseY + a.dy j < t (a.col j) := by
    intro j hj
    rcases below_bump (hCells j).1 with hOld | ⟨hCol, hRow⟩
    · simpa only [Encoding.win_col, Encoding.win_row] using hOld
    · simp only [Encoding.win_col, Encoding.win_row] at hCol hRow
      exact False.elim (hj (window_injective (a.win baseY)
        (by simp [hCol, hLastCol]) (by simp [hRow, hCol, hLastRow])))
  have hLastEmpty : ¬ baseY + a.dy last < (cols (a.col last)).length := by
    rw [hLastCol, hLastRow]
    have := s.extendsBase c
    omega
  have hNotImp : timingImpossible H cols cstar bstar a baseY last = false := by
    unfold timingImpossible
    apply Bool.eq_false_iff.mpr
    intro hImp
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at hImp
    obtain ⟨j, _, ⟨hjne, _⟩, ⟨hcs, htr⟩ | ⟨⟨hncs, hcapLt⟩, htr⟩⟩ := hImp
    · have hjlt := hEarlier j hjne
      rw [hcs] at hjlt
      have := s.cstarBound.1
      omega
    · have hjlt := hEarlier j hjne
      have := (s.otherBound (a.col j) hncs).1 hcapLt
      omega
  unfold checkOneLineTiming at hLine
  have hAllLast := (Bool.and_eq_true_iff.mp hLine).2
  have hLastCheck := List.all_eq_true.mp hAllLast last ((Encoding.fins 4).mem last)
  simp only [hLastEmpty, ↓reduceIte, hNotImp, Bool.false_eq_true] at hLastCheck
  have hMinLe := timingMinH_le_t ep s hUpper hEarlier
    (fun j => by simpa only [Encoding.win_col, Encoding.win_row] using (hCells j).2)
  have hBPrefFour : hasFourProp (fun col y =>
      (decide (y < timingMinH cols pairs a baseY last col) &&
       bMaxKind1 H cols cstar bstar o col y) = true) :=
    (hasFourBounded_iff (fun col y h =>
      bMaxKind1_bound hOdd hFit hbLt col y (Bool.and_eq_true_iff.mp h).2)).mp hLastCheck
  apply hNoB
  apply (four_prefix hCap _ _).mpr
  apply (hasFour_window (fun col y => y < t col ∧ claimKind1 cols cstar o col y = false)).mp
  apply hasFour_mono _ hBPrefFour
  intro col y hy
  obtain ⟨hylt, hbmax⟩ := Bool.and_eq_true_iff.mp hy
  rw [decide_eq_true_eq] at hylt
  exact ⟨Nat.lt_of_lt_of_le hylt (hMinLe col), bMaxKind1_is_black hbmax⟩

private theorem kind1_paired_win {H : Nat} {cols : Col → List Bool} {cstar : Col}
    {bstar : Nat} {pairs : List (Col × Col)} {allowTiming : Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hbGe : (cols cstar).length + 1 ≤ bstar) (hbLt : bstar < H) (hbOdd : bstar % 2 = 1)
    (hbThreat : StaticBlackThreat H cols cstar bstar)
    (hOrients : ∀ o ∈ allPairOrients pairs,
      let wMax := wMaxKind1 H cols cstar bstar o
      let bMax := bMaxKind1 H cols cstar bstar o
      (!hasFourBounded H wMax || (allowTiming && checkTimingOrientation H cols cstar bstar pairs wMax bMax)) = true)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimKind1 cols cstar o)) = n →
      ValidPairOrient pairs o →
      Kind1Heights H cols cstar bstar pairs t →
      ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true →
      BWin true (prefixPos H t (claimKind1 cols cstar o)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimKind1 cols cstar o)) false
    · exact .terminal hB hNoW
    have hFreeCstar : Free (prefixPos H t (claimKind1 cols cstar o)) cstar := by
      change t cstar + 1 ≤ H
      have := s.cstarBound.1
      omega
    have hLive : Live (prefixPos H t (claimKind1 cols cstar o)) :=
      ⟨hB, hNoW, cstar, hFreeCstar⟩
    apply BWin.white hLive
    intro c hFree
    have hRoom : t c < H := hFree
    -- Case split on whether `c` is an untouched cross-pair column
    by_cases hCross : c ≠ cstar ∧ (cols c).length % 2 = 0 ∧ t c = (cols c).length
    · obtain ⟨hcs, hcev, hct⟩ := hCross
      obtain ⟨d, hcd, hdc, hdne, hdneC, hdev⟩ := ep.partner_some c hcev hcs
      have hdt : t d = (cols d).length := by
        have h1 := s.extendsBase d
        have hSync := s.crossSync c d hcd
        omega
      let o' := reorientPair pairs o c d
      have hValid' : ValidPairOrient pairs o' := reorientPair_valid ep hValid hcd
      have hSame : prefixPos H t (claimKind1 cols cstar o) =
          prefixPos H t (claimKind1 cols cstar o') := by
        apply prefix_congr
        intro j y hy
        by_cases hjc : j = c
        · subst hjc; rw [hct] at hy
          rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
        · by_cases hjd : j = d
          · subst hjd; rw [hdt] at hy
            rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
          · simp [claimKind1, o', reorientPair, hjc, hjd]
      rw [hSame] at hB hNoW hn ⊢
      have hWCell : claimKind1 cols cstar o' c (t c) = true := by
        simp [claimKind1, hct, hcs, hcev, o', reorientPair]
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o')) c true =
          prefixPos H (bump t c) (claimKind1 cols cstar o') := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 : ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) true :=
        white_safe_kind1 hOdd hFit ep hbLt hOrients hValid' s hRoom hB hNoW
      by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) false
      · exact .terminal hB1 hNoW1
      have hDfree : bump t c d < H := by
        simp only [bump, hdne, ↓reduceIte, hdt]
        have := hFit d; omega
      have hLive1 : Live (prefixPos H (bump t c) (claimKind1 cols cstar o')) :=
        ⟨hB1, hNoW1, d, hDfree⟩
      apply BWin.black hLive1 d hDfree
      have hBCell : claimKind1 cols cstar o' d (bump t c d) = false := by
        simp [bump, hdne, claimKind1, hdt, hdneC, hdev, o', reorientPair]
      have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o')) d false =
          prefixPos H (bump (bump t c) d) (claimKind1 cols cstar o') := prefix_play hBCell
      rw [hMoveB]
      have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) d) (claimKind1 cols cstar o')) true := by
        rw [← hMoveB]
        exact no_four_other_of_play (x := false) hNoW1
      have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t c) d) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hjc : j = c
          · subst hjc; simp [bump, hdne.symm, hct]
          · by_cases hjd : j = d
            · subst hjd; simp [bump, hdne, hdt]
            · simp [bump, hjc, hjd, s.extendsBase j]
        · have hcs1 : cstar ≠ c := Ne.symm hcs
          have hcs2 : cstar ≠ d := Ne.symm hdneC
          simpa [bump, hcs1, hcs2] using s.cstarBound
        · intro j hjcs
          by_cases hjc : j = c
          · subst j
            simp only [bump, hdne.symm, ↓reduceIte, hct]
            refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
            have hspec := capOther_lt_spec hcapLt
            have hst : startRow cols c = (cols c).length + 1 := by
              unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
            omega
          · by_cases hjd : j = d
            · subst j
              simp only [bump, hdne, ↓reduceIte, hdt]
              refine ⟨fun hcapLt => ?_, by have := hFit d; omega⟩
              have hspec := capOther_lt_spec hcapLt
              have hst : startRow cols d = (cols d).length + 1 := by
                unfold startRow; simp [show ¬ (cols d).length % 2 = 1 by omega]
              omega
            · simpa [bump, hjc, hjd] using s.otherBound j hjcs
        · intro j hjcs
          by_cases hjc : j = c
          · subst hjc; left; simp [bump, hdne.symm, hct]; omega
          · by_cases hjd : j = d
            · subst hjd; left; simp [bump, hdne, hdt]; omega
            · simpa [bump, hjc, hjd] using s.otherParity j hjcs
        · intro x y hxy
          by_cases hxc : x = c
          · subst hxc; rw [hcd] at hxy; cases hxy
            simp [bump, hdne, hdne.symm, hct, hdt]
          · by_cases hxd : x = d
            · subst hxd; rw [hdc] at hxy; cases hxy
              simp [bump, hdne, hdne.symm, hct, hdt]
            · have hyc : y ≠ c := fun h => by
                subst h; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                rw [hcd] at hyx; cases hyx; exact hxd rfl
              have hyd : y ≠ d := fun h => by
                subst h; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                rw [hdc] at hyx; cases hyx; exact hxc rfl
              simpa [bump, hxc, hxd, hyc, hyd] using s.crossSync x y hxy
      have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o')) hFree true
      have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o')) hDfree false
      rw [hMoveW] at hDropW
      rw [hMoveB] at hDropB
      exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
    · -- Non-cross move: either `c = cstar` or vertical ClaimOdd column `c ≠ cstar`
      have hWCell : claimKind1 cols cstar o c (t c) = true := by
        unfold claimKind1
        have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
        rw [dite_eq_right hge]
        by_cases hcs : c = cstar
        · subst hcs; simp [s.cstarBound.2]
        · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte]
          have hnc : ¬ ((cols c).length % 2 = 0 ∧ t c = (cols c).length) :=
            fun h => hCross ⟨hcs, h.1, h.2⟩
          have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
            cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
          simp only [hncB, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          rcases s.otherParity c hcs with hodd | hbase
          · exact hodd
          · omega
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) c true =
          prefixPos H (bump t c) (claimKind1 cols cstar o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 : ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) true :=
        white_safe_kind1 hOdd hFit ep hbLt hOrients hValid s hRoom hB hNoW
      have hCap1 := bump_cap (kind1Heights_cap hbLt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
        by_cases hj : j = c
        · subst j; simp [bump]; have := s.extendsBase c; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hcs : c = cstar
      · -- Column `cstar`
        subst c
        by_cases hTrig : t cstar + 1 = bstar
        · exact bwin_of_staticThreat (c := cstar) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig] using hbThreat) hNoW1
        · -- Non-trigger move in `cstar`: Black replies at `t cstar + 1`
          have htcLt : t cstar + 2 < bstar := by
            have := s.cstarBound.1; have := s.cstarBound.2; omega
          have hFreeB : bump t cstar cstar < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, cstar, hFreeB⟩ cstar hFreeB
          have hBCell : claimKind1 cols cstar o cstar (bump t cstar cstar) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t cstar + 1 < (cols cstar).length := by have := s.extendsBase cstar; omega
            have hodd1 : ¬ (t cstar + 1) % 2 = 0 := by have := s.cstarBound.2; omega
            simp [hge, hodd1]
          have hMoveB : play (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) cstar false =
              prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t cstar) cstar) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hj : j = cstar
              · subst j; simp [bump]; have := s.extendsBase cstar; omega
              · simp [bump, hj, s.extendsBase j]
            · simp only [bump, ↓reduceIte]; exact ⟨htcLt, by have := s.cstarBound.2; omega⟩
            · intro j hj; simpa [bump, hj] using s.otherBound j hj
            · intro j hj; simpa [bump, hj] using s.otherParity j hj
            · intro x y hxy
              obtain ⟨_, _, _, _, hxne, _⟩ := partnerOf_symm ep hxy
              obtain ⟨_, _, hyne, _, _, _⟩ := partnerOf_symm ep hxy
              simpa [bump, hxne, hyne] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t cstar) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW
          rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
      · -- Column `c ≠ cstar` (vertical ClaimOdd pair)
        have htcOdd : t c % 2 = 1 := by
          rcases s.otherParity c hcs with hodd | hbase
          · exact hodd
          · by_cases hev : (cols c).length % 2 = 0
            · exact False.elim (hCross ⟨hcs, hev, hbase⟩)
            · omega
        by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
        · have hspec := capOther_lt_spec hTrig.1
          exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
        · -- Non-trigger move in `c ≠ cstar`: Black replies at `t c + 1` (even)
          have hFreeB : bump t c c < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
          have hBCell : claimKind1 cols cstar o c (bump t c c) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
            have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
            have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
            simp [hge, hcs, hneBase, hev1]
          have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o)) c false =
              prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Kind1Heights H cols cstar bstar pairs (bump (bump t c) c) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hj : j = c
              · subst j; simp [bump]; have := s.extendsBase c; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hcs] using s.cstarBound
            · intro j hjcs
              by_cases hj : j = c
              · subst j
                simp only [bump, ↓reduceIte]
                refine ⟨fun hcapLt => ?_, by omega⟩
                have hcapEv := (capOther_lt_spec hcapLt).2.1
                have htcLtCap := (s.otherBound c hcs).1 hcapLt
                have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                omega
              · simpa [bump, hj] using s.otherBound j hjcs
            · intro j hjcs
              by_cases hj : j = c
              · subst j; left; simp [bump]; omega
              · simpa [bump, hj] using s.otherParity j hjcs
            · intro x y hxy
              by_cases hxc : x = c
              · subst x
                obtain ⟨_, _, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                have hyne : y ≠ c := (partnerOf_symm ep hxy).2.1
                have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                  show (cols c).length < t c + 1 + 1 by omega]
              · by_cases hyc : y = c
                · subst y
                  obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · simpa [bump, hxc, hyc] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW
          rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2

-- ============================================================================
-- 5. Unified Kind 2A & Kind 2B Soundness (StackedOddCol)
-- ============================================================================

private def claimPhase1 (cols : Col → List Bool) (cstar d : Col) (sRow : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) : Bool :=
  if hy : y < (cols c).length then !((cols c)[y]'hy)
  else if c == cstar then decide (y % 2 = 0)
  else if c == d then
    if y < sRow then decide (y % 2 = 1)
    else if y == sRow then false
    else decide (y % 2 = 0)
  else if (cols c).length % 2 == 0 && y == (cols c).length then o c
  else decide (y % 2 = 1)

private theorem claimPhase1_base (cols : Col → List Bool) (cstar d : Col) (sRow : Nat)
    (o : Col → Bool) (c : Col) (y : Nat) (hy : y < (cols c).length) :
    claimPhase1 cols cstar d sRow o c y = !(cellIsBlack cols c y) := by
  unfold claimPhase1
  rw [dite_eq_left hy]
  unfold cellIsBlack
  rw [List.getElem?_eq_getElem hy]
  cases (cols c)[y]'hy <;> rfl

private theorem wMaxStacked_bound {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o : Col → Bool} {dPat : Nat → Bool}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (hdBound : ∀ y, dPat y = true → y < H) :
    ∀ c y, wMaxStacked H cols cstar d o dPat c y = true → y < H := by
  intro c y hw
  unfold wMaxStacked at hw
  rcases Bool.or_eq_true_iff.mp hw with hW | hA
  · have := cellIsWhite_lt hW; have := hFit c; omega
  · by_cases hcs : c = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hA
      exact hA.2.1
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hA
      by_cases hcd : c = d
      · subst hcd
        simp only [beq_self_eq_true, ↓reduceIte] at hA
        exact hdBound y hA
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hodd : (cols c).length % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq] at hA
          have := capOther_le H cols c; omega
        · have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            baseWOther] at hA
          rcases hA with ⟨rfl, _⟩ | hB
          · have := hFit c; omega
          · have := capOther_le H cols c; omega

private theorem wMaxStacked_agree {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {o1 o2 : Col → Bool} {dPat : Nat → Bool}
    (hAgree : ∀ c : Col, (cols c).length % 2 = 0 → c ≠ cstar → o1 c = o2 c) :
    wMaxStacked H cols cstar d o1 dPat = wMaxStacked H cols cstar d o2 dPat := by
  funext c y
  unfold wMaxStacked
  by_cases hcs : c = cstar
  · simp [hcs]
  · by_cases hcd : c = d
    · simp [hcd]
    · by_cases hodd : (cols c).length % 2 = 1
      · simp [hcs, hcd, hodd]
      · have hev : (cols c).length % 2 = 0 := by omega
        have hnotOdd : ((cols c).length % 2 == 1) = false := by simp; omega
        simp [hcs, hcd, hnotOdd, hAgree c hev hcs]

private structure Phase1Heights (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (dCap1 sRow : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarFull : t cstar = H
  dBound : sRow + 1 ≤ t d ∧ t d < dCap1 ∧ t d % 2 = 0
  otherBound : ∀ c, c ≠ cstar → c ≠ d → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → c ≠ d → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c e, partnerOf pairs c = some e →
    ((cols c).length < t c ↔ (cols e).length < t e)

private theorem phase1Heights_cap {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hdCap1Lt : dCap1 < H) (s : Phase1Heights H cols cstar d dCap1 sRow pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hcs : c = cstar
  · subst c; rw [s.cstarFull]; exact Nat.le_refl _
  · by_cases hcd : c = d
    · subst c; have := s.dBound.2.1; omega
    · exact (s.otherBound c hcs hcd).2

private theorem claimPhase1_wMax {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (s : Phase1Heights H cols cstar d dCap1 sRow pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimPhase1 cols cstar d sRow o col y = true) :
    wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow) col y = true := by
  unfold wMaxStacked
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimPhase1_base cols cstar d sRow o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack, List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimPhase1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have hyLtH : y < H := by
        rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
        · rw [s.cstarFull] at h1; exact h1
        · exact hFree
      exact ⟨by omega, hyLtH, hWhite⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      by_cases hcd : col = d
      · subst hcd
        simp only [beq_self_eq_true, ↓reduceIte] at hWhite ⊢
        unfold dPatPhase1
        rw [decide_eq_true_eq]
        have hyLtCap : y < dCap1 := by have := s.dBound.2.1; omega
        by_cases hys : y < sRow
        · simp only [hys, ↓reduceIte, decide_eq_true_eq] at hWhite
          exact Or.inl ⟨by omega, hys, hWhite⟩
        · by_cases hyeq : y = sRow
          · simp [hyeq] at hWhite
          · simp only [hys, beq_eq_false_iff_ne.mpr hyeq, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hWhite
            exact Or.inr ⟨by omega, hyLtCap, hWhite⟩
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
        have hcapY : y < capOther H cols col := by
          by_cases hcapLt : capOther H cols col < H
          · have := (s.otherBound col hcs hcd).1 hcapLt; omega
          · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
            rw [hcapEq]
            rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
            · have := (s.otherBound col hcs hcd).2; omega
            · exact hFree
        by_cases hodd : (cols col).length % 2 = 1
        · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
          simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
          rw [hst]; exact ⟨by omega, hcapY, hWhite⟩
        · have hev : (cols col).length % 2 = 0 := by omega
          have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          by_cases hyEq : y = (cols col).length
          · subst hyEq
            simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
            exact Or.inl ⟨rfl, hWhite⟩
          · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
            simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
            right
            unfold baseWOther; rw [decide_eq_true_eq]
            have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
            rw [hst]; exact ⟨by omega, hcapY, hWhite⟩

private theorem phase1_win {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap1 sRow : Nat} {pairs : List (Col × Col)}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hdOdd : (cols d).length % 2 = 1) (hdCap1Lt : dCap1 < H) (hdCap1Odd : dCap1 % 2 = 1)
    (hsRowLt : sRow < dCap1)
    (hdThreat1 : StaticBlackThreat H cols d dCap1)
    (hNoW4 : ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow)) = false)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimPhase1 cols cstar d sRow o)) = n →
      ValidPairOrient pairs o →
      Phase1Heights H cols cstar d dCap1 sRow pairs t →
      ¬ Four (prefixPos H t (claimPhase1 cols cstar d sRow o)) true →
      BWin true (prefixPos H t (claimPhase1 cols cstar d sRow o)) := by
  have hdNeCstar : d ≠ cstar := fun h => by subst h; have := ep.cstarEven; omega
  have hdPatBound : ∀ y, dPatPhase1 (cols d).length dCap1 sRow y = true → y < H := by
    intro y hy
    unfold dPatPhase1 at hy
    rw [decide_eq_true_eq] at hy
    rcases hy with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · omega
    · omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimPhase1 cols cstar d sRow o)) false
    · exact .terminal hB hNoW
    have hFreeD : Free (prefixPos H t (claimPhase1 cols cstar d sRow o)) d := by
      change t d + 1 ≤ H; have := s.dBound.2.1; omega
    apply BWin.white ⟨hB, hNoW, d, hFreeD⟩
    intro c hFree
    have hRoom : t c < H := hFree
    have hNeCstar : c ≠ cstar := fun h => by subst c; rw [s.cstarFull] at hRoom; omega
    have whiteSafe (o' : Col → Bool) (hVal' : ValidPairOrient pairs o')
        (hNoW' : ¬ Four (prefixPos H t (claimPhase1 cols cstar d sRow o')) true) :
        ¬ Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) true := by
      intro hFourW
      obtain ⟨w, hCells⟩ := (four_prefix (bump_cap (phase1Heights_cap hdCap1Lt s) hRoom) _ _).mp hFourW
      obtain ⟨o'', ho''Mem, ho''Agree⟩ := allPairOrients_covers ep hVal'
      have hwEq := wMaxStacked_agree (H := H) (d := d) (dPat := dPatPhase1 (cols d).length dCap1 sRow) ho''Agree
      have hFourM : hasFourBounded H (wMaxStacked H cols cstar d o'' (dPatPhase1 (cols d).length dCap1 sRow)) = true := by
        rw [hasFourBounded_iff (wMaxStacked_bound hOdd hFit hdPatBound), hasFour_window, hwEq]
        exact ⟨w, fun i => claimPhase1_wMax s hRoom (hCells i).1 (hCells i).2⟩
      rw [hNoW4 o'' ho''Mem] at hFourM; cases hFourM
    by_cases hcd : c = d
    · -- Move in column `d`
      subst c
      have hWCell : claimPhase1 cols cstar d sRow o d (t d) = true := by
        have hge : ¬ t d < (cols d).length := by have := s.extendsBase d; omega
        have hgtS : ¬ t d < sRow := by have := s.dBound.1; omega
        have hneS : (t d == sRow) = false := beq_eq_false_iff_ne.mpr (by have := s.dBound.1; omega)
        simp [claimPhase1, hge, hNeCstar, hgtS, hneS, s.dBound.2.2]
      have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o)) d true =
          prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 := whiteSafe o hValid hNoW
      have hCap1 := bump_cap (phase1Heights_cap hdCap1Lt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t d j := fun j => by
        by_cases hj : j = d
        · subst j; simp [bump]; have := s.extendsBase d; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hTrig : t d + 1 = dCap1
      · exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimPhase1_base cols cstar d sRow o)
          (by simpa [bump, hTrig] using hdThreat1) hNoW1
      · have htdLt : t d + 2 < dCap1 := by have := s.dBound.2.1; have := s.dBound.2.2; omega
        have hFreeB : bump t d d < H := by simp [bump]; omega
        by_cases hB1 : Four (prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) false
        · exact .terminal hB1 hNoW1
        apply BWin.black ⟨hB1, hNoW1, d, hFreeB⟩ d hFreeB
        have hBCell : claimPhase1 cols cstar d sRow o d (bump t d d) = false := by
          simp only [bump, ↓reduceIte, claimPhase1]
          have hge : ¬ t d + 1 < (cols d).length := by have := s.extendsBase d; omega
          have hgtS : ¬ t d + 1 < sRow := by have := s.dBound.1; omega
          have hneS : (t d + 1 == sRow) = false := beq_eq_false_iff_ne.mpr (by have := s.dBound.1; omega)
          have hodd1 : ¬ (t d + 1) % 2 = 0 := by have := s.dBound.2.2; omega
          simp [hge, hNeCstar, hgtS, hneS, hodd1]
        have hMoveB : play (prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) d false =
            prefixPos H (bump (bump t d) d) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t d) d) (claimPhase1 cols cstar d sRow o)) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t d) d) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; by_cases hj : j = d
            · subst j; simp [bump]; have := s.extendsBase d; omega
            · simp [bump, hj, s.extendsBase j]
          · simpa [bump, Ne.symm hNeCstar] using s.cstarFull
          · simp only [bump, ↓reduceIte]
            exact ⟨by have := s.dBound.1; omega, htdLt, by have := s.dBound.2.2; omega⟩
          · intro j hjcs hjd; simpa [bump, hjd] using s.otherBound j hjcs hjd
          · intro j hjcs hjd; simpa [bump, hjd] using s.otherParity j hjcs hjd
          · intro x y hxy
            obtain ⟨_, _, _, hyev, _, hxev⟩ := partnerOf_symm ep hxy
            have hxd : x ≠ d := fun h => by subst h; omega
            have hyd : y ≠ d := fun h => by subst h; omega
            simpa [bump, hxd, hyd] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o)) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t d) (claimPhase1 cols cstar d sRow o)) hFreeB false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
    · -- Move in column `c ∉ {cstar, d}`
      by_cases hCross : (cols c).length % 2 = 0 ∧ t c = (cols c).length
      · obtain ⟨hcev, hct⟩ := hCross
        obtain ⟨e, hce, hec, hene, heneC, heev⟩ := ep.partner_some c hcev hNeCstar
        have hed : e ≠ d := fun h => by subst h; omega
        have het : t e = (cols e).length := by
          have h1 := s.extendsBase e
          have hSync := s.crossSync c e hce
          omega
        let o' := reorientPair pairs o c e
        have hValid' := reorientPair_valid ep hValid hce
        have hSame : prefixPos H t (claimPhase1 cols cstar d sRow o) =
            prefixPos H t (claimPhase1 cols cstar d sRow o') := by
          apply prefix_congr
          intro j y hy
          by_cases hjc : j = c
          · subst hjc; rw [hct] at hy
            rw [claimPhase1_base _ _ _ _ _ _ _ hy, claimPhase1_base _ _ _ _ _ _ _ hy]
          · by_cases hje : j = e
            · subst hje; rw [het] at hy
              rw [claimPhase1_base _ _ _ _ _ _ _ hy, claimPhase1_base _ _ _ _ _ _ _ hy]
            · simp [claimPhase1, o', reorientPair, hjc, hje]
        rw [hSame] at hB hNoW hn ⊢
        have hWCell : claimPhase1 cols cstar d sRow o' c (t c) = true := by
          simp [claimPhase1, hct, hNeCstar, hcd, hcev, o', reorientPair]
        have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o')) c true =
            prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o') := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o' hValid' hNoW
        by_cases hB1 : Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) false
        · exact .terminal hB1 hNoW1
        have hEfree : bump t c e < H := by simp only [bump, hene, ↓reduceIte, het]; have := hFit e; omega
        apply BWin.black ⟨hB1, hNoW1, e, hEfree⟩ e hEfree
        have hBCell : claimPhase1 cols cstar d sRow o' e (bump t c e) = false := by
          simp [bump, hene, claimPhase1, het, heneC, hed, heev, o', reorientPair]
        have hMoveB : play (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) e false =
            prefixPos H (bump (bump t c) e) (claimPhase1 cols cstar d sRow o') := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) e) (claimPhase1 cols cstar d sRow o')) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t c) e) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            by_cases hjc : j = c
            · subst hjc; simp [bump, hene.symm, hct]
            · by_cases hje : j = e
              · subst hje; simp [bump, hene, het]
              · simp [bump, hjc, hje, s.extendsBase j]
          · simpa [bump, Ne.symm hNeCstar, Ne.symm heneC] using s.cstarFull
          · simpa [bump, Ne.symm hcd, Ne.symm hed] using s.dBound
          · intro j hjcs hjd
            by_cases hjc : j = c
            · subst j
              simp only [bump, hene.symm, ↓reduceIte, hct]
              refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
              have hspec := capOther_lt_spec hcapLt
              have hst : startRow cols c = (cols c).length + 1 := by
                unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
              omega
            · by_cases hje : j = e
              · subst j
                simp only [bump, hene, ↓reduceIte, het]
                refine ⟨fun hcapLt => ?_, by have := hFit e; omega⟩
                have hspec := capOther_lt_spec hcapLt
                have hst : startRow cols e = (cols e).length + 1 := by
                  unfold startRow; simp [show ¬ (cols e).length % 2 = 1 by omega]
                omega
              · simpa [bump, hjc, hje] using s.otherBound j hjcs hjd
          · intro j hjcs hjd
            by_cases hjc : j = c
            · subst j; left; simp [bump, hene.symm, hct]; omega
            · by_cases hje : j = e
              · subst j; left; simp [bump, hene, het]; omega
              · simpa [bump, hjc, hje] using s.otherParity j hjcs hjd
          · intro x y hxy
            by_cases hxc : x = c
            · subst x; rw [hce] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
            · by_cases hxe : x = e
              · subst x; rw [hec] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
              · have hyc : y ≠ c := fun h => by
                  subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                  rw [hce] at hyx; cases hyx; exact hxe rfl
                have hye : y ≠ e := fun h => by
                  subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                  rw [hec] at hyx; cases hyx; exact hxc rfl
                simpa [bump, hxc, hxe, hyc, hye] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o')) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o')) hEfree false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
      · -- Vertical ClaimOdd column `c ∉ {cstar, d}`
        have htcOdd : t c % 2 = 1 := by
          rcases s.otherParity c hNeCstar hcd with hodd | hbase
          · exact hodd
          · by_cases hev : (cols c).length % 2 = 0
            · exact False.elim (hCross ⟨hev, hbase⟩)
            · omega
        have hWCell : claimPhase1 cols cstar d sRow o c (t c) = true := by
          have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
          have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
            cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
          simp [claimPhase1, hge, hNeCstar, hcd, hncB, htcOdd]
        have hMoveW : play (prefixPos H t (claimPhase1 cols cstar d sRow o)) c true =
            prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o) := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o hValid hNoW
        have hCap1 := bump_cap (phase1Heights_cap hdCap1Lt s) hRoom
        have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
          by_cases hj : j = c
          · subst j; simp [bump]; have := s.extendsBase c; omega
          · simp [bump, hj, s.extendsBase j]
        by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
        · have hspec := capOther_lt_spec hTrig.1
          exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimPhase1_base cols cstar d sRow o)
            (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
        · have hFreeB : bump t c c < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
          have hBCell : claimPhase1 cols cstar d sRow o c (bump t c c) = false := by
            simp only [bump, ↓reduceIte, claimPhase1]
            have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
            have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
            have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
            simp [hge, hNeCstar, hcd, hneBase, hev1]
          have hMoveB : play (prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) c false =
              prefixPos H (bump (bump t c) c) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimPhase1 cols cstar d sRow o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t c) c) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; by_cases hj : j = c
              · subst j; simp [bump]; have := s.extendsBase c; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hNeCstar] using s.cstarFull
            · simpa [bump, Ne.symm hcd] using s.dBound
            · intro j hjcs hjd
              by_cases hj : j = c
              · subst j
                simp only [bump, ↓reduceIte]
                refine ⟨fun hcapLt => ?_, by omega⟩
                have hcapEv := (capOther_lt_spec hcapLt).2.1
                have htcLtCap := (s.otherBound c hNeCstar hcd).1 hcapLt
                have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                omega
              · simpa [bump, hj] using s.otherBound j hjcs hjd
            · intro j hjcs hjd
              by_cases hj : j = c
              · subst j; left; simp [bump]; omega
              · simpa [bump, hj] using s.otherParity j hjcs hjd
            · intro x y hxy
              by_cases hxc : x = c
              · subst x
                obtain ⟨_, hyne, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                  show (cols c).length < t c + 1 + 1 by omega]
              · by_cases hyc : y = c
                · subst y
                  obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · simpa [bump, hxc, hyc] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimPhase1 cols cstar d sRow o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimPhase1 cols cstar d sRow o)) hFreeB false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2

private structure Phase0Heights (H : Nat) (cols : Col → List Bool) (cstar d : Col)
    (dCap0 : Nat) (pairs : List (Col × Col)) (t : Rank) : Prop where
  extendsBase : ∀ c, (cols c).length ≤ t c
  cstarBound : t cstar < H ∧ t cstar % 2 = 0
  dBound : t d < dCap0 ∧ t d % 2 = 1
  otherBound : ∀ c, c ≠ cstar → c ≠ d → (capOther H cols c < H → t c < capOther H cols c) ∧ t c ≤ H
  otherParity : ∀ c, c ≠ cstar → c ≠ d → t c % 2 = 1 ∨ t c = (cols c).length
  crossSync : ∀ c e, partnerOf pairs c = some e →
    ((cols c).length < t c ↔ (cols e).length < t e)

private theorem phase0Heights_cap {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 : Nat} {pairs : List (Col × Col)} {t : Rank}
    (hdCap0Lt : dCap0 < H) (s : Phase0Heights H cols cstar d dCap0 pairs t) :
    ∀ c, t c ≤ H := by
  intro c
  by_cases hcs : c = cstar
  · subst hcs; have := s.cstarBound.1; omega
  · by_cases hcd : c = d
    · subst hcd; have := s.dBound.1; omega
    · exact (s.otherBound c hcs hcd).2

private theorem claimKind1_wMax_phase0 {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 : Nat} {pairs : List (Col × Col)} {t : Rank} {o : Col → Bool}
    (hdOdd : (cols d).length % 2 = 1)
    (s : Phase0Heights H cols cstar d dCap0 pairs t)
    {c : Col} (hFree : t c < H) {col : Col} {y : Nat}
    (hLt : y < bump t c col) (hWhite : claimKind1 cols cstar o col y = true) :
    wMaxStacked H cols cstar d o (dPatPhase0 (cols d).length dCap0) col y = true := by
  unfold wMaxStacked
  by_cases hbase : y < (cols col).length
  · have hcw : cellIsWhite cols col y = true := by
      rw [claimKind1_base cols cstar o col y hbase] at hWhite
      rw [cellIsWhite_iff]
      have hnb : cellIsBlack cols col y = false := by cases h : cellIsBlack cols col y <;> simp_all
      rw [cellIsBlack, List.getElem?_eq_getElem hbase] at hnb
      refine ⟨hbase, ?_⟩
      cases hval : (cols col)[y]'hbase
      · rfl
      · rw [hval] at hnb; simp at hnb
    simp [hcw]
  · simp only [Bool.or_eq_true]
    right
    unfold claimKind1 at hWhite
    rw [dite_eq_right hbase] at hWhite
    have hyLeT : y ≤ t col := by
      rcases below_bump hLt with h1 | ⟨_, rfl⟩ <;> omega
    by_cases hcs : col = cstar
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite ⊢
      have := s.cstarBound.1
      exact ⟨by omega, by omega, hWhite⟩
    · simp only [beq_eq_false_iff_ne.mpr hcs, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
      by_cases hcd : col = d
      · subst col
        have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
        simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
        simp only [beq_self_eq_true, ↓reduceIte, dPatPhase0, decide_eq_true_eq]
        have := s.dBound.1
        exact ⟨by omega, by omega, hWhite⟩
      · simp only [beq_eq_false_iff_ne.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hWhite ⊢
        have hcapY : y < capOther H cols col := by
          by_cases hcapLt : capOther H cols col < H
          · have := (s.otherBound col hcs hcd).1 hcapLt; omega
          · have hcapEq : capOther H cols col = H := Nat.le_antisymm (capOther_le H cols col) (by omega)
            rw [hcapEq]
            rcases below_bump hLt with h1 | ⟨rfl, rfl⟩
            · have := (s.otherBound col hcs hcd).2; omega
            · exact hFree
        by_cases hodd : (cols col).length % 2 = 1
        · have hnotEv : ((cols col).length % 2 == 0) = false := by simp; omega
          simp only [hnotEv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
          simp only [hodd, beq_self_eq_true, ↓reduceIte, baseWOther, decide_eq_true_eq]
          have hst : startRow cols col = (cols col).length := by simp [startRow, hodd]
          rw [hst]; exact ⟨by omega, hcapY, hWhite⟩
        · have hev : (cols col).length % 2 = 0 := by omega
          have hnotOdd : ((cols col).length % 2 == 1) = false := by simp; omega
          simp only [hnotOdd, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          by_cases hyEq : y = (cols col).length
          · subst hyEq
            simp only [hev, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hWhite
            exact Or.inl ⟨rfl, hWhite⟩
          · have hne : (y == (cols col).length) = false := beq_eq_false_iff_ne.mpr hyEq
            simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hWhite
            right
            unfold baseWOther; rw [decide_eq_true_eq]
            have hst : startRow cols col = (cols col).length + 1 := by simp [startRow, hnotOdd]
            rw [hst]; exact ⟨by omega, hcapY, hWhite⟩

private theorem stacked_phase0_win {H : Nat} {cols : Col → List Bool} {cstar d : Col}
    {dCap0 dCap1 : Nat} {pairs : List (Col × Col)}
    (hOdd : H % 2 = 1) (hFit : ∀ c, (cols c).length ≤ H)
    (ep : EvenPairing cols cstar pairs)
    (hdOdd : (cols d).length % 2 = 1)
    (hdCap0Ge : (cols d).length + 1 ≤ dCap0) (hdCap0Lt : dCap0 < H) (hdCap0Ev : dCap0 % 2 = 0)
    (hdThreat0 : StaticBlackThreat H cols d dCap0)
    (hdCap1Lt : dCap1 < H) (hdCap1Odd : dCap1 % 2 = 1)
    (hdThreat1 : StaticBlackThreat H cols d dCap1)
    (hdCapRel : dCap0 ≤ dCap1 + 1)
    (hCheck : checkStackedPatterns H cols cstar d pairs dCap0 dCap1 = true)
    (n : Nat) :
    ∀ (t : Rank) (o : Col → Bool),
      holes (prefixPos H t (claimKind1 cols cstar o)) = n →
      ValidPairOrient pairs o →
      Phase0Heights H cols cstar d dCap0 pairs t →
      ¬ Four (prefixPos H t (claimKind1 cols cstar o)) true →
      BWin true (prefixPos H t (claimKind1 cols cstar o)) := by
  have hdNeCstar : d ≠ cstar := fun h => by subst h; have := ep.cstarEven; omega
  have hCheckAll := List.all_eq_true.mp hCheck
  have hNoW4_0 : ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase0 (cols d).length dCap0)) = false := by
    intro o ho
    have h1 := (Bool.and_eq_true_iff.mp (hCheckAll o ho)).1
    simpa using h1
  have hNoW4_1 : ∀ sRow, (cols d).length ≤ sRow → sRow < dCap1 → sRow % 2 = 1 →
      ∀ o ∈ allPairOrients pairs,
      hasFourBounded H (wMaxStacked H cols cstar d o (dPatPhase1 (cols d).length dCap1 sRow)) = false := by
    intro sRow hs1 hs2 hs3 o ho
    have h2 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hCheckAll o ho)).2 sRow (List.mem_range.mpr hs2)
    have hcond : (decide ((cols d).length ≤ sRow) && (sRow % 2 == 1)) = true := by simp [hs1, hs3]
    simp only [hcond, ↓reduceIte, Bool.not_eq_true'] at h2
    exact h2
  have hdPat0Bound : ∀ y, dPatPhase0 (cols d).length dCap0 y = true → y < H := by
    intro y hy; unfold dPatPhase0 at hy; rw [decide_eq_true_eq] at hy; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t o hn hValid s hNoW
    by_cases hB : Four (prefixPos H t (claimKind1 cols cstar o)) false
    · exact .terminal hB hNoW
    have hFreeCstar : Free (prefixPos H t (claimKind1 cols cstar o)) cstar := by
      change t cstar + 1 ≤ H; have := s.cstarBound.1; omega
    apply BWin.white ⟨hB, hNoW, cstar, hFreeCstar⟩
    intro c hFree
    have hRoom : t c < H := hFree
    have whiteSafe (o' : Col → Bool) (hVal' : ValidPairOrient pairs o') :
        ¬ Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) true := by
      intro hFourW
      obtain ⟨w, hCells⟩ := (four_prefix (bump_cap (phase0Heights_cap hdCap0Lt s) hRoom) _ _).mp hFourW
      obtain ⟨o'', ho''Mem, ho''Agree⟩ := allPairOrients_covers ep hVal'
      have hwEq := wMaxStacked_agree (H := H) (d := d) (dPat := dPatPhase0 (cols d).length dCap0) ho''Agree
      have hFourM : hasFourBounded H (wMaxStacked H cols cstar d o'' (dPatPhase0 (cols d).length dCap0)) = true := by
        rw [hasFourBounded_iff (wMaxStacked_bound hOdd hFit hdPat0Bound), hasFour_window, hwEq]
        exact ⟨w, fun i => claimKind1_wMax_phase0 hdOdd s hRoom (hCells i).1 (hCells i).2⟩
      rw [hNoW4_0 o'' ho''Mem] at hFourM; cases hFourM
    by_cases hcs : c = cstar
    · -- Move in `cstar`
      subst c
      have hWCell : claimKind1 cols cstar o cstar (t cstar) = true := by
        have hge : ¬ t cstar < (cols cstar).length := by have := s.extendsBase cstar; omega
        simp [claimKind1, hge, s.cstarBound.2]
      have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) cstar true =
          prefixPos H (bump t cstar) (claimKind1 cols cstar o) := prefix_play hWCell
      rw [hMoveW]
      have hNoW1 := whiteSafe o hValid
      have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
      have hBase1 : ∀ j, (cols j).length ≤ bump t cstar j := fun j => by
        by_cases hj : j = cstar
        · subst j; simp [bump]; have := s.extendsBase cstar; omega
        · simp [bump, hj, s.extendsBase j]
      by_cases hTop : t cstar + 1 = H
      · -- White hit the ceiling of `cstar`! Black SWITCHES into column `d` at `sRow = t d`!
        let sRow := t d
        have hsGe : (cols d).length ≤ sRow := s.extendsBase d
        have hsOdd : sRow % 2 = 1 := s.dBound.2
        have hsLt0 : sRow < dCap0 := s.dBound.1
        by_cases hEqCap1 : sRow = dCap1
        · -- Immediate win in column `d` at `dCap1`! (Kind 2A when `sRow = b`)
          exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hdNeCstar, show t d = dCap1 from hEqCap1] using hdThreat1) hNoW1
        · -- Switch into Phase 1(`sRow`)!
          have hsLt1 : sRow < dCap1 := by omega
          have hSame1 : prefixPos H (bump t cstar) (claimKind1 cols cstar o) =
              prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o) := by
            apply prefix_congr
            intro j y hy
            by_cases hjd : j = d
            · subst j
              simp only [bump, hdNeCstar, ↓reduceIte] at hy
              have hys : y < sRow := hy
              unfold claimKind1 claimPhase1
              by_cases hlt : y < (cols d).length
              · simp [hlt]
              · have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
                simp [hlt, hdNeCstar, hys, hnotEv]
            · simp [claimKind1, claimPhase1, hjd]
          rw [hSame1] at hNoW1 ⊢
          by_cases hB1 : Four (prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o)) false
          · exact .terminal hB1 hNoW1
          have hFreeD : bump t cstar d < H := by simp only [bump, hdNeCstar, ↓reduceIte]; omega
          apply BWin.black ⟨hB1, hNoW1, d, hFreeD⟩ d hFreeD
          have hBCell : claimPhase1 cols cstar d sRow o d (bump t cstar d) = false := by
            simp only [bump, hdNeCstar, ↓reduceIte, claimPhase1]
            have hge : ¬ t d < (cols d).length := by omega
            rw [dite_eq_right hge]
            simp [hdNeCstar, show t d = sRow from rfl]
          have hMoveB : play (prefixPos H (bump t cstar) (claimPhase1 cols cstar d sRow o)) d false =
              prefixPos H (bump (bump t cstar) d) (claimPhase1 cols cstar d sRow o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) d) (claimPhase1 cols cstar d sRow o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hP1 : Phase1Heights H cols cstar d dCap1 sRow pairs (bump (bump t cstar) d) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hjd : j = d
              · subst j; simp [bump, hdNeCstar]; omega
              · by_cases hjc : j = cstar
                · subst j; simp [bump, Ne.symm hdNeCstar]; have := s.extendsBase cstar; omega
                · simp [bump, hjd, hjc, s.extendsBase j]
            · simp [bump, Ne.symm hdNeCstar, hTop]
            · simp only [bump, hdNeCstar, ↓reduceIte]
              exact ⟨Nat.le_refl _, by omega, by omega⟩
            · intro j hjcs hjd; simpa [bump, hjcs, hjd] using s.otherBound j hjcs hjd
            · intro j hjcs hjd; simpa [bump, hjcs, hjd] using s.otherParity j hjcs hjd
            · intro x y hxy
              obtain ⟨_, _, hyneC, hyev, hxneC, hxev⟩ := partnerOf_symm ep hxy
              have hxd : x ≠ d := fun h => by subst h; omega
              have hyd : y ≠ d := fun h => by subst h; omega
              simpa [bump, hxneC, hyneC, hxd, hyd] using s.crossSync x y hxy
          exact phase1_win hOdd hFit ep hdOdd hdCap1Lt hdCap1Odd hsLt1 hdThreat1
            (hNoW4_1 sRow hsGe hsLt1 hsOdd) _ _ o rfl hValid hP1 hNoW2
      · -- Non-ceiling move in `cstar`: Black replies at `t cstar + 1`
        have htcLt : t cstar + 2 < H := by have := s.cstarBound.1; have := s.cstarBound.2; omega
        have hFreeB : bump t cstar cstar < H := by simp [bump]; omega
        by_cases hB1 : Four (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) false
        · exact .terminal hB1 hNoW1
        apply BWin.black ⟨hB1, hNoW1, cstar, hFreeB⟩ cstar hFreeB
        have hBCell : claimKind1 cols cstar o cstar (bump t cstar cstar) = false := by
          simp only [bump, ↓reduceIte, claimKind1]
          have hge : ¬ t cstar + 1 < (cols cstar).length := by have := s.extendsBase cstar; omega
          have hodd1 : ¬ (t cstar + 1) % 2 = 0 := by have := s.cstarBound.2; omega
          simp [hge, hodd1]
        have hMoveB : play (prefixPos H (bump t cstar) (claimKind1 cols cstar o)) cstar false =
            prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o) := prefix_play hBCell
        rw [hMoveB]
        have hNoW2 : ¬ Four (prefixPos H (bump (bump t cstar) cstar) (claimKind1 cols cstar o)) true := by
          rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
        have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t cstar) cstar) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; by_cases hj : j = cstar
            · subst j; simp [bump]; have := s.extendsBase cstar; omega
            · simp [bump, hj, s.extendsBase j]
          · simp only [bump, ↓reduceIte]; exact ⟨htcLt, by have := s.cstarBound.2; omega⟩
          · simpa [bump, hdNeCstar] using s.dBound
          · intro j hjcs hjd; simpa [bump, hjcs] using s.otherBound j hjcs hjd
          · intro j hjcs hjd; simpa [bump, hjcs] using s.otherParity j hjcs hjd
          · intro x y hxy
            obtain ⟨_, _, hyneC, _, hxneC, _⟩ := partnerOf_symm ep hxy
            simpa [bump, hxneC, hyneC] using s.crossSync x y hxy
        have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
        have hDropB := holes_play (p := prefixPos H (bump t cstar) (claimKind1 cols cstar o)) hFreeB false
        rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
        exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
    · -- Move in column `c ≠ cstar`
      by_cases hcd : c = d
      · -- Move in column `d` (Phase 0)
        subst c
        have hWCell : claimKind1 cols cstar o d (t d) = true := by
          have hge : ¬ t d < (cols d).length := by have := s.extendsBase d; omega
          have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
          simp [claimKind1, hge, hdNeCstar, hnotEv, s.dBound.2]
        have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) d true =
            prefixPos H (bump t d) (claimKind1 cols cstar o) := prefix_play hWCell
        rw [hMoveW]
        have hNoW1 := whiteSafe o hValid
        have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
        have hBase1 : ∀ j, (cols j).length ≤ bump t d j := fun j => by
          by_cases hj : j = d
          · subst j; simp [bump]; have := s.extendsBase d; omega
          · simp [bump, hj, s.extendsBase j]
        by_cases hTrig : t d + 1 = dCap0
        · exact bwin_of_staticThreat (c := d) hBase1 hCap1 (claimKind1_base cols cstar o)
            (by simpa [bump, hTrig] using hdThreat0) hNoW1
        · have htdLt : t d + 2 < dCap0 := by have := s.dBound.1; have := s.dBound.2; omega
          have hFreeB : bump t d d < H := by simp [bump]; omega
          by_cases hB1 : Four (prefixPos H (bump t d) (claimKind1 cols cstar o)) false
          · exact .terminal hB1 hNoW1
          apply BWin.black ⟨hB1, hNoW1, d, hFreeB⟩ d hFreeB
          have hBCell : claimKind1 cols cstar o d (bump t d d) = false := by
            simp only [bump, ↓reduceIte, claimKind1]
            have hge : ¬ t d + 1 < (cols d).length := by have := s.extendsBase d; omega
            have hnotEv : ((cols d).length % 2 == 0) = false := by simp; omega
            have hev1 : ¬ (t d + 1) % 2 = 1 := by have := s.dBound.2; omega
            simp [hge, hdNeCstar, hnotEv, hev1]
          have hMoveB : play (prefixPos H (bump t d) (claimKind1 cols cstar o)) d false =
              prefixPos H (bump (bump t d) d) (claimKind1 cols cstar o) := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t d) d) (claimKind1 cols cstar o)) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t d) d) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; by_cases hj : j = d
              · subst j; simp [bump]; have := s.extendsBase d; omega
              · simp [bump, hj, s.extendsBase j]
            · simpa [bump, Ne.symm hdNeCstar] using s.cstarBound
            · simp only [bump, ↓reduceIte]; exact ⟨htdLt, by have := s.dBound.2; omega⟩
            · intro j hjcs hjd; simpa [bump, hjd] using s.otherBound j hjcs hjd
            · intro j hjcs hjd; simpa [bump, hjd] using s.otherParity j hjcs hjd
            · intro x y hxy
              obtain ⟨_, _, _, hyev, _, hxev⟩ := partnerOf_symm ep hxy
              have hxd : x ≠ d := fun h => by subst h; omega
              have hyd : y ≠ d := fun h => by subst h; omega
              simpa [bump, hxd, hyd] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t d) (claimKind1 cols cstar o)) hFreeB false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o rfl hValid hNextH hNoW2
      · -- Move in `c ∉ {cstar, d}`
        by_cases hCross : (cols c).length % 2 = 0 ∧ t c = (cols c).length
        · obtain ⟨hcev, hct⟩ := hCross
          obtain ⟨e, hce, hec, hene, heneC, heev⟩ := ep.partner_some c hcev hcs
          have hed : e ≠ d := fun h => by subst h; omega
          have het : t e = (cols e).length := by
            have h1 := s.extendsBase e; have hSync := s.crossSync c e hce; omega
          let o' := reorientPair pairs o c e
          have hValid' := reorientPair_valid ep hValid hce
          have hSame : prefixPos H t (claimKind1 cols cstar o) =
              prefixPos H t (claimKind1 cols cstar o') := by
            apply prefix_congr
            intro j y hy
            by_cases hjc : j = c
            · subst j; rw [hct] at hy
              rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
            · by_cases hje : j = e
              · subst j; rw [het] at hy
                rw [claimKind1_base _ _ _ _ _ hy, claimKind1_base _ _ _ _ _ hy]
              · simp [claimKind1, o', reorientPair, hjc, hje]
          rw [hSame] at hB hNoW hn ⊢
          have hWCell : claimKind1 cols cstar o' c (t c) = true := by
            simp [claimKind1, hct, hcs, hcev, o', reorientPair]
          have hMoveW : play (prefixPos H t (claimKind1 cols cstar o')) c true =
              prefixPos H (bump t c) (claimKind1 cols cstar o') := prefix_play hWCell
          rw [hMoveW]
          have hNoW1 := whiteSafe o' hValid'
          by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o')) false
          · exact .terminal hB1 hNoW1
          have hEfree : bump t c e < H := by simp only [bump, hene, ↓reduceIte, het]; have := hFit e; omega
          apply BWin.black ⟨hB1, hNoW1, e, hEfree⟩ e hEfree
          have hBCell : claimKind1 cols cstar o' e (bump t c e) = false := by
            simp [bump, hene, claimKind1, het, heneC, heev, o', reorientPair]
          have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o')) e false =
              prefixPos H (bump (bump t c) e) (claimKind1 cols cstar o') := prefix_play hBCell
          rw [hMoveB]
          have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) e) (claimKind1 cols cstar o')) true := by
            rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
          have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t c) e) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j
              by_cases hjc : j = c
              · subst j; simp [bump, hene.symm, hct]
              · by_cases hje : j = e
                · subst j; simp [bump, hene, het]
                · simp [bump, hjc, hje, s.extendsBase j]
            · simpa [bump, Ne.symm hcs, Ne.symm heneC] using s.cstarBound
            · simpa [bump, Ne.symm hcd, Ne.symm hed] using s.dBound
            · intro j hjcs hjd
              by_cases hjc : j = c
              · subst j
                simp only [bump, hene.symm, ↓reduceIte, hct]
                refine ⟨fun hcapLt => ?_, by have := hFit c; omega⟩
                have hspec := capOther_lt_spec hcapLt
                have hst : startRow cols c = (cols c).length + 1 := by
                  unfold startRow; simp [show ¬ (cols c).length % 2 = 1 by omega]
                omega
              · by_cases hje : j = e
                · subst j
                  simp only [bump, hene, ↓reduceIte, het]
                  refine ⟨fun hcapLt => ?_, by have := hFit e; omega⟩
                  have hspec := capOther_lt_spec hcapLt
                  have hst : startRow cols e = (cols e).length + 1 := by
                    unfold startRow; simp [show ¬ (cols e).length % 2 = 1 by omega]
                  omega
                · simpa [bump, hjc, hje] using s.otherBound j hjcs hjd
            · intro j hjcs hjd
              by_cases hjc : j = c
              · subst j; left; simp [bump, hene.symm, hct]; omega
              · by_cases hje : j = e
                · subst j; left; simp [bump, hene, het]; omega
                · simpa [bump, hjc, hje] using s.otherParity j hjcs hjd
            · intro x y hxy
              by_cases hxc : x = c
              · subst x; rw [hce] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
              · by_cases hxe : x = e
                · subst x; rw [hec] at hxy; cases hxy; simp [bump, hene, hene.symm, hct, het]
                · have hyc : y ≠ c := fun h => by
                    subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                    rw [hce] at hyx; cases hyx; exact hxe rfl
                  have hye : y ≠ e := fun h => by
                    subst y; obtain ⟨hyx, _⟩ := partnerOf_symm ep hxy
                    rw [hec] at hyx; cases hyx; exact hxc rfl
                  simpa [bump, hxc, hxe, hyc, hye] using s.crossSync x y hxy
          have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o')) hFree true
          have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o')) hEfree false
          rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
          exact ih _ (by omega) _ o' rfl hValid' hNextH hNoW2
        · -- Vertical ClaimOdd column `c ∉ {cstar, d}`
          have htcOdd : t c % 2 = 1 := by
            rcases s.otherParity c hcs hcd with hodd | hbase
            · exact hodd
            · by_cases hev : (cols c).length % 2 = 0
              · exact False.elim (hCross ⟨hev, hbase⟩)
              · omega
          have hWCell : claimKind1 cols cstar o c (t c) = true := by
            have hge : ¬ t c < (cols c).length := by have := s.extendsBase c; omega
            have hncB : (((cols c).length % 2 == 0) && (t c == (cols c).length)) = false := by
              cases h1 : ((cols c).length % 2 == 0) <;> cases h2 : (t c == (cols c).length) <;> simp_all
            simp [claimKind1, hge, hcs, hncB, htcOdd]
          have hMoveW : play (prefixPos H t (claimKind1 cols cstar o)) c true =
              prefixPos H (bump t c) (claimKind1 cols cstar o) := prefix_play hWCell
          rw [hMoveW]
          have hNoW1 := whiteSafe o hValid
          have hCap1 := bump_cap (phase0Heights_cap hdCap0Lt s) hRoom
          have hBase1 : ∀ j, (cols j).length ≤ bump t c j := fun j => by
            by_cases hj : j = c
            · subst j; simp [bump]; have := s.extendsBase c; omega
            · simp [bump, hj, s.extendsBase j]
          by_cases hTrig : capOther H cols c < H ∧ t c + 1 = capOther H cols c
          · have hspec := capOther_lt_spec hTrig.1
            exact bwin_of_staticThreat (c := c) hBase1 hCap1 (claimKind1_base cols cstar o)
              (by simpa [bump, hTrig.2] using hspec.2.2) hNoW1
          · have hFreeB : bump t c c < H := by simp [bump]; omega
            by_cases hB1 : Four (prefixPos H (bump t c) (claimKind1 cols cstar o)) false
            · exact .terminal hB1 hNoW1
            apply BWin.black ⟨hB1, hNoW1, c, hFreeB⟩ c hFreeB
            have hBCell : claimKind1 cols cstar o c (bump t c c) = false := by
              simp only [bump, ↓reduceIte, claimKind1]
              have hge : ¬ t c + 1 < (cols c).length := by have := s.extendsBase c; omega
              have hneBase : ¬ t c + 1 = (cols c).length := by have := s.extendsBase c; omega
              have hev1 : ¬ (t c + 1) % 2 = 1 := by omega
              simp [hge, hcs, hneBase, hev1]
            have hMoveB : play (prefixPos H (bump t c) (claimKind1 cols cstar o)) c false =
                prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o) := prefix_play hBCell
            rw [hMoveB]
            have hNoW2 : ¬ Four (prefixPos H (bump (bump t c) c) (claimKind1 cols cstar o)) true := by
              rw [← hMoveB]; exact no_four_other_of_play (x := false) hNoW1
            have hNextH : Phase0Heights H cols cstar d dCap0 pairs (bump (bump t c) c) := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j; by_cases hj : j = c
                · subst j; simp [bump]; have := s.extendsBase c; omega
                · simp [bump, hj, s.extendsBase j]
              · simpa [bump, Ne.symm hcs] using s.cstarBound
              · simpa [bump, Ne.symm hcd] using s.dBound
              · intro j hjcs hjd
                by_cases hj : j = c
                · subst j
                  simp only [bump, ↓reduceIte]
                  refine ⟨fun hcapLt => ?_, by omega⟩
                  have hcapEv := (capOther_lt_spec hcapLt).2.1
                  have htcLtCap := (s.otherBound c hcs hcd).1 hcapLt
                  have hneCap : t c + 1 ≠ capOther H cols c := fun h => hTrig ⟨hcapLt, h⟩
                  omega
                · simpa [bump, hj] using s.otherBound j hjcs hjd
              · intro j hjcs hjd
                by_cases hj : j = c
                · subst j; left; simp [bump]; omega
                · simpa [bump, hj] using s.otherParity j hjcs hjd
              · intro x y hxy
                by_cases hxc : x = c
                · subst x
                  obtain ⟨_, hyne, _, _, _, hcev⟩ := partnerOf_symm ep hxy
                  have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                  simp [bump, hyne, (s.crossSync c y hxy).mp hltOld,
                    show (cols c).length < t c + 1 + 1 by omega]
                · by_cases hyc : y = c
                  · subst y
                    obtain ⟨_, _, _, hcev, _, _⟩ := partnerOf_symm ep hxy
                    have hltOld : (cols c).length < t c := by have := s.extendsBase c; omega
                    simp [bump, hxc, (s.crossSync x c hxy).mpr hltOld,
                      show (cols c).length < t c + 1 + 1 by omega]
                  · simpa [bump, hxc, hyc] using s.crossSync x y hxy
            have hDropW := holes_play (p := prefixPos H t (claimKind1 cols cstar o)) hFree true
            have hDropB := holes_play (p := prefixPos H (bump t c) (claimKind1 cols cstar o)) hFreeB false
            rw [hMoveW] at hDropW; rw [hMoveB] at hDropB
            exact ih _ (by omega) _ o rfl hValid hNextH hNoW2


-- ============================================================================
-- Resumable OddPairLeaf Under Paired Shadow Overflow
-- ============================================================================

/-- Physical White colour below the projected stacks, followed by White on odd
    zero-based rows. A full odd virtual column grows by pairs (White, Black). -/
def shadowPaint (cols : Col → List Bool) (c : Col) (y : Nat) : Bool :=
  if hy : y < (cols c).length then !((cols c)[y]'hy) else decide (y % 2 = 1)

/-- Resume a checked OddPairLeaf from pre-filled regular (White, Black) pairs.
    Any column that grows beyond (cols c).length must start at odd length, end at
    odd length, and (for stacked leaves) not be spec.dcol. -/
theorem oddPairLeaf_shadow_resume {H : Nat} {cols : Col → List Bool} {spec : OddCertSpec}
    {t : Rank} (base : ∀ c, (cols c).length ≤ t c) (bound : ∀ c, t c ≤ H)
    (grow : ∀ c, (cols c).length < t c →
      (cols c).length % 2 = 1 ∧ t c % 2 = 1 ∧ (spec.kind ≠ .multiCap → c ≠ spec.dcol))
    (hNoW : ¬ Four (prefixPos H t (shadowPaint cols)) true)
    (hOk : oddPairLeafCheck H cols spec = true) :
    BWin true (prefixPos H t (shadowPaint cols)) := by
  by_cases black : Four (prefixPos H t (shadowPaint cols)) false
  · exact .terminal black hNoW
  have sameEven (c : Col) (he : (cols c).length % 2 = 0) : t c = (cols c).length := by
    by_cases h : t c = (cols c).length
    · exact h
    have hg := (grow c (by have := base c; omega)).1
    omega
  have parity (c : Col) : t c % 2 = 1 ∨ t c = (cols c).length := by
    by_cases e : t c = (cols c).length
    · exact .inr e
    · exact .inl (grow c (by have := base c; omega)).2.1
  have sameD (hk : spec.kind ≠ .multiCap) : t spec.dcol = (cols spec.dcol).length := by
    by_cases h : t spec.dcol = (cols spec.dcol).length
    · exact h
    exfalso
    exact (grow spec.dcol (by have := base spec.dcol; omega)).2.2 hk rfl
  have capBound (c : Col) (hc : capOther H cols c < H) : t c < capOther H cols c := by
    obtain ⟨hlo, hev, _, _, w, k, hwc, hwy, others⟩ := capOther_lt_spec hc
    have st := startRow_ge cols c
    by_cases h : t c < capOther H cols c
    · exact h
    exfalso
    have hg := grow c (by omega)
    have hinside : capOther H cols c < t c := by omega
    apply black
    apply (four_prefix bound (shadowPaint cols) false).mpr
    refine ⟨w, fun j => ?_⟩
    by_cases e : j = k
    · subst j; rw [hwc, hwy]
      exact ⟨hinside, by simp [shadowPaint, show ¬ capOther H cols c < (cols c).length by omega, hev]⟩
    · obtain ⟨hy, stone⟩ := (cellIsBlack_iff _ _ _).mp (others j e)
      exact ⟨Nat.lt_of_lt_of_le hy (base _), by simp [shadowPaint, hy, stone]⟩
  unfold oddPairLeafCheck at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨⟨hOdd, hFitAll⟩, hPairs⟩, hKind⟩ := hOk
  have hFit : ∀ c : Col, (cols c).length ≤ H := fun c => hFitAll c ((Encoding.fins 6).mem c)
  have ep := validEvenPairs_spec hPairs
  obtain ⟨o, hValid⟩ := exists_validPairOrient ep
  have star := sameEven spec.cstar ep.cstarEven
  have sync (c d : Col) (pair : partnerOf spec.pairs c = some d) :
      ((cols c).length < t c ↔ (cols d).length < t d) := by
    obtain ⟨_, _, _, de, _, ce⟩ := partnerOf_symm ep pair
    simp [sameEven c ce, sameEven d de]
  have paint : prefixPos H t (shadowPaint cols) = prefixPos H t (claimKind1 cols spec.cstar o) := by
    apply prefix_congr
    intro c y hy
    by_cases init : y < (cols c).length
    · simp [shadowPaint, claimKind1, init]
    · have past : (cols c).length < t c := by omega
      have regular := (grow c past).1
      have notStar : c ≠ spec.cstar := by rintro rfl; omega
      simp [shadowPaint, claimKind1, init, regular, notStar]
  rw [paint] at hNoW ⊢
  cases hSpecKind : spec.kind with
  | multiCap =>
    simp only [hSpecKind] at hKind
    cases hB : bstarOpt H cols spec.cstar with
    | none => simp [hB] at hKind
    | some bstar =>
      simp only [hB, List.all_eq_true] at hKind
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBArith := of_decide_eq_true hBProps.1
      have hBThreat := (isStaticBlackThreat_iff H cols spec.cstar bstar).mp hBProps.2
      have hOrients : ∀ o' ∈ allPairOrients spec.pairs,
          let wMax := wMaxKind1 H cols spec.cstar bstar o'
          let bMax := bMaxKind1 H cols spec.cstar bstar o'
          (!hasFourBounded H wMax ||
            (spec.allowTiming && checkTimingOrientation H cols spec.cstar bstar spec.pairs wMax bMax)) = true := by
        intro o' ho'
        have hk := hKind o' ho'
        by_cases hw : hasFourBounded H (wMaxKind1 H cols spec.cstar bstar o') = true
        · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
          simp [hw, hk]
        · have hwf : hasFourBounded H (wMaxKind1 H cols spec.cstar bstar o') = false :=
            Bool.eq_false_iff.mpr hw
          simp [hwf]
      have hInit : Kind1Heights H cols spec.cstar bstar spec.pairs t :=
        ⟨base, ⟨by omega, by rw [star]; exact ep.cstarEven⟩,
         fun c _ => ⟨capBound c, bound c⟩, fun c _ => parity c, sync⟩
      exact kind1_paired_win hOdd hFit ep hBArith.1 hBSpec.1 hBArith.2 hBThreat hOrients
        _ t o rfl hValid hInit hNoW
  | stacked2A =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind
    obtain ⟨⟨hdOdd, _⟩, hSt⟩ := hKind
    cases hB : stacked2AOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBProps1 := Bool.and_eq_true_iff.mp hBProps.1
      have hBArith := of_decide_eq_true hBProps1.1
      have hBThreat1 := (isStaticBlackThreat_iff H cols spec.dcol b).mp hBProps1.2
      have hBThreat0 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hdEq := sameD (by simp [hSpecKind])
      have hInit0 : Phase0Heights H cols spec.cstar spec.dcol (b + 1) spec.pairs t :=
        ⟨base,
         ⟨by have := hFit spec.cstar; have := ep.cstarEven; omega, by rw [star]; exact ep.cstarEven⟩,
         ⟨by omega, by rw [hdEq]; exact hdOdd⟩,
         fun c _ _ => ⟨capBound c, bound c⟩,
         fun c _ _ => parity c,
         sync⟩
      exact stacked_phase0_win hOdd hFit ep hdOdd (by omega) hBThreat0.2.1 (by omega) hBThreat0
        hBSpec.1 hBArith.2 hBThreat1 (Nat.le_refl _) hSt _ t o rfl hValid hInit0 hNoW
  | stacked2B =>
    simp only [hSpecKind, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hKind
    obtain ⟨⟨hdOdd, _⟩, hSt⟩ := hKind
    cases hB : stacked2BOpt H cols spec.dcol with
    | none => simp [hB] at hSt
    | some b =>
      simp only [hB] at hSt
      have hBSpec := (firstMatching_some _ _ _).mp hB
      have hBProps := Bool.and_eq_true_iff.mp hBSpec.2.1
      have hBProps1 := Bool.and_eq_true_iff.mp hBProps.1
      have hBArith := of_decide_eq_true hBProps1.1
      have hBThreat0 := (isStaticBlackThreat_iff H cols spec.dcol b).mp hBProps1.2
      have hBThreat1 := (isStaticBlackThreat_iff H cols spec.dcol (b + 1)).mp hBProps.2
      have hdEq := sameD (by simp [hSpecKind])
      have hInit0 : Phase0Heights H cols spec.cstar spec.dcol b spec.pairs t :=
        ⟨base,
         ⟨by have := hFit spec.cstar; have := ep.cstarEven; omega, by rw [star]; exact ep.cstarEven⟩,
         ⟨by omega, by rw [hdEq]; exact hdOdd⟩,
         fun c _ _ => ⟨capBound c, bound c⟩,
         fun c _ _ => parity c,
         sync⟩
      exact stacked_phase0_win hOdd hFit ep hdOdd hBArith.1 hBSpec.1 hBArith.2 hBThreat0
        hBThreat1.2.1 (by omega) hBThreat1 (by omega) hSt _ t o rfl hValid hInit0 hNoW

end C4W6OddWin

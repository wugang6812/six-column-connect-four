import OddOpeningGlue
/- Extended pairing lemma adapted from C4W6OddWin.OddOpeningGlue (snapshot in odd_src).
   We keep the attacker's name BWin in this lemma. H5Draw transports WWin by
   exchanging stone colours and turns on physical positions. In a column with a
   winning cap the defender wins before reaching the top. Only uncapped columns
   need an even number of remaining cells after cross-pairs. -/
namespace C4W6OddWin.H5
open PairLeaf180 PairLeaf180.SW
open PairLeaf180.Encoding (Line)

private theorem white_four_of_maskFour_add {p : OddRep} {c : Col} {y : Nat} {q : Pos}
    (hFit : ∀ j, (p.cols j).len ≤ p.h) (hy : y < p.h)
    (hM : maskFour (addBit (oddRepWhiteMask p) c y) = true)
    (hqh : q.h = p.h)
    (hSub : ∀ j r, r < (p.cols j).len → (p.pos.col j).read (r + 1) = .stone true →
      (q.col j).read (r + 1) = .stone true)
    (hNew : (q.col c).read (y + 1) = .stone true) :
    Four q true := by
  rw [four_window]
  rw [maskFour_spec, hasFour_window] at hM
  obtain ⟨w, hw⟩ := hM
  refine ⟨w, fun i => ?_⟩
  rcases (addBit_bit _ _ _ _ _).mp (hw i) with hOld | ⟨hc, hr⟩
  · obtain ⟨hlt, hst⟩ := (oddRepWhiteMask_bit p (w.col i) (w.row i)).mp hOld
    exact ⟨by rw [hqh]; exact Nat.lt_of_lt_of_le hlt (hFit _), hSub _ _ hlt hst⟩
  · rw [hc, hr]
    exact ⟨hqh ▸ hy, hNew⟩

def capDefense (p : OddRep) (groups : List (Col × Col × Nat)) : Bool :=
  allCols (fun c => Nat.ble (p.cols c).len p.h) &&
  groups.all (fun g =>
    g.1 != g.2.1 && Nat.ble 1 g.2.2 &&
    Nat.ble ((p.cols g.1).len + g.2.2) p.h &&
    Nat.ble ((p.cols g.2.1).len + g.2.2) p.h) &&
  allCols (fun c => Nat.ble (countInGroups groups c) 1 &&
    (((p.h - defStartG p groups c) % 2 == 0) ||
     decide (defWCapG p groups c < p.h))) &&
  let w0 := six (oddRepWhiteMask p 0) (oddRepWhiteMask p 1) (oddRepWhiteMask p 2)
                (oddRepWhiteMask p 3) (oddRepWhiteMask p 4) (oddRepWhiteMask p 5)
  let evM := evenBits p.h
  let oddM := oddBits p.h
  let full := lowBits p.h
  let caps := six (defWCapCol p w0 groups 0) (defWCapCol p w0 groups 1) (defWCapCol p w0 groups 2)
                  (defWCapCol p w0 groups 3) (defWCapCol p w0 groups 4) (defWCapCol p w0 groups 5)
  let allow := six (defAllowCol p w0 evM oddM full groups caps 0)
                   (defAllowCol p w0 evM oddM full groups caps 1)
                   (defAllowCol p w0 evM oddM full groups caps 2)
                   (defAllowCol p w0 evM oddM full groups caps 3)
                   (defAllowCol p w0 evM oddM full groups caps 4)
                   (defAllowCol p w0 evM oddM full groups caps 5)
  if !maskFour allow then true
  else
    Encoding.lines.xs.all fun a =>
      let lm := lineMaskP allow a
      if lm == 0 then true
      else
        (List.range p.h).all fun baseY =>
          if lm.testBit baseY then
            groups.any (windowHitsGroup p a baseY)
          else true

private theorem findWCapAux_spec (H : Nat) (wMask : Col → Nat) (c : Col) (st : Nat) :
    ∀ fuel r, st + 1 ≤ r → (r - st) % 2 = 1 →
      let cap := findWCapAux H wMask c r fuel
      cap = H ∨ (st + 1 ≤ cap ∧ cap < H ∧ (cap - st) % 2 = 1 ∧ maskFour (addBit wMask c cap) = true) := by
  intro fuel
  induction fuel with
  | zero => intro r _ _; exact Or.inl rfl
  | succ fuel ih =>
    intro r hge hpar
    unfold findWCapAux
    by_cases hlt : r < H
    · rw [ite_eq_left hlt]
      by_cases hm : maskFour (addBit wMask c r) = true
      · rw [ite_eq_left hm]
        exact Or.inr ⟨hge, hlt, hpar, hm⟩
      · rw [ite_eq_right hm]
        exact ih (r + 2) (by omega) (by omega)
    · rw [ite_eq_right hlt]; exact Or.inl rfl

private theorem mem_countInGroups_pos {groups : List (Col × Col × Nat)}
    {g : Col × Col × Nat} (hg : g ∈ groups) {x : Col} (hx : x = g.1 ∨ x = g.2.1) :
    1 ≤ countInGroups groups x := by
  induction groups with
  | nil => cases hg
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    simp only [countInGroups]
    rcases List.mem_cons.mp hg with rfl | hR
    · rcases hx with rfl | rfl <;> (simp; omega)
    · have := ih hR; omega

private theorem crossKOf_zero_of_count_zero {groups : List (Col × Col × Nat)} {c : Col}
    (h0 : countInGroups groups c = 0) : crossKOf groups c = 0 := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b, k⟩
    simp only [countInGroups] at h0
    have ha : (a == c) = false := by cases h : (a == c) <;> simp [h] at h0 ⊢
    have hb : (b == c) = false := by cases h : (b == c) <;> simp [h] at h0 ⊢
    simp only [crossKOf, ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (by simp [ha, hb] at h0; omega)

private theorem crossKOf_of_mem {groups : List (Col × Col × Nat)}
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {g : Col × Col × Nat} (hg : g ∈ groups) {x : Col} (hx : x = g.1 ∨ x = g.2.1) :
    crossKOf groups x = g.2.2 := by
  induction groups with
  | nil => cases hg
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    rcases List.mem_cons.mp hg with rfl | hR
    · rcases hx with rfl | rfl <;> simp [crossKOf]
    · have hPosR := mem_countInGroups_pos hR hx
      have hxLe := hCnt x
      simp only [countInGroups] at hxLe
      have hna : ya ≠ x := fun e => by subst e; simp at hxLe; omega
      have hnb : yb ≠ x := fun e => by subst e; simp at hxLe; omega
      simp only [crossKOf, beq_eq_false_iff_ne.mpr hna, beq_eq_false_iff_ne.mpr hnb,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j => by have := hCnt j; simp only [countInGroups] at this; omega) hR

private theorem exists_group_of_count_pos {groups : List (Col × Col × Nat)} {x : Col}
    (hPos : 1 ≤ countInGroups groups x) :
    ∃ g ∈ groups, x = g.1 ∨ x = g.2.1 := by
  induction groups with
  | nil => simp [countInGroups] at hPos
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    by_cases hx : x = ya ∨ x = yb
    · exact ⟨(ya, yb, yk), List.mem_cons_self, hx⟩
    · have hna : ya ≠ x := fun e => hx (Or.inl e.symm)
      have hnb : yb ≠ x := fun e => hx (Or.inr e.symm)
      simp only [countInGroups, beq_eq_false_iff_ne.mpr hna, beq_eq_false_iff_ne.mpr hnb,
        Bool.false_eq_true, ↓reduceIte] at hPos
      obtain ⟨g, hg, hxg⟩ := ih (by omega)
      exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩

private theorem unique_group_of_mem {groups : List (Col × Col × Nat)}
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {g1 g2 : Col × Col × Nat} (h1 : g1 ∈ groups) (h2 : g2 ∈ groups)
    {x : Col} (hx1 : x = g1.1 ∨ x = g1.2.1) (hx2 : x = g2.1 ∨ x = g2.2.1) :
    g1 = g2 := by
  induction groups with
  | nil => cases h1
  | cons y ys ih =>
    rcases y with ⟨ya, yb, yk⟩
    have hCntR : ∀ j, countInGroups ys j ≤ 1 := fun j => by
      have := hCnt j; simp only [countInGroups] at this; omega
    rcases List.mem_cons.mp h1 with rfl | h1R
    · rcases List.mem_cons.mp h2 with rfl | h2R
      · rfl
      · have hPosR := mem_countInGroups_pos h2R hx2
        have hTot := hCnt x
        simp only [countInGroups] at hTot
        rcases hx1 with rfl | rfl <;> simp at hTot <;> omega
    · rcases List.mem_cons.mp h2 with rfl | h2R
      · have hPosR := mem_countInGroups_pos h1R hx1
        have hTot := hCnt x
        simp only [countInGroups] at hTot
        rcases hx2 with rfl | rfl <;> simp at hTot <;> omega
      · exact ih hCntR h1R h2R

private theorem group_step_props {groups : List (Col × Col × Nat)}
    (hNe : ∀ g ∈ groups, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2)
    (hCnt : ∀ j, countInGroups groups j ≤ 1)
    {c : Col} (hc1 : countInGroups groups c = 1) :
    ∃ d : Col, d ≠ c ∧
      countInGroups groups d = 1 ∧
      crossKOf groups c = crossKOf groups d ∧ 1 ≤ crossKOf groups c ∧
      (∀ g ∈ stepGroup groups c, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2) ∧
      (∀ j, countInGroups (stepGroup groups c) j ≤ 1) ∧
      (∀ j, crossKOf (stepGroup groups c) j =
        if j = c ∨ j = d then crossKOf groups j - 1 else crossKOf groups j) ∧
      (∀ g ∈ stepGroup groups c, ∃ g0 ∈ groups,
        g.1 = g0.1 ∧ g.2.1 = g0.2.1 ∧
        if (g.1 = c ∧ g.2.1 = d) ∨ (g.1 = d ∧ g.2.1 = c) then
          g.2.2 + 1 = g0.2.2
        else
          g.1 ≠ c ∧ g.1 ≠ d ∧ g.2.1 ≠ c ∧ g.2.1 ≠ d ∧ g.2.2 = g0.2.2) ∧
      (∀ a b k m, (a, b, k) ∈ groups → m < k →
        ((a = c ∧ b = d ∨ a = d ∧ b = c) ∧ m = 0) ∨
        ∃ k', (a, b, k') ∈ stepGroup groups c ∧
          if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 ≤ m ∧ m - 1 < k'
          else a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ m < k') := by
  induction groups with
  | nil => simp [countInGroups] at hc1
  | cons g rest ih =>
    rcases g with ⟨ga, gb, gk⟩
    have hgab : ga ≠ gb := (hNe (ga, gb, gk) (by simp)).1
    have hgk : 1 ≤ gk := (hNe (ga, gb, gk) (by simp)).2
    have hNeR : ∀ x ∈ rest, x.1 ≠ x.2.1 ∧ 1 ≤ x.2.2 := fun x hx => hNe x (by simp [hx])
    have hCntR : ∀ j, countInGroups rest j ≤ 1 := fun j => by
      have := hCnt j; simp only [countInGroups] at this; omega
    have hGaR : countInGroups rest ga = 0 := by
      have := hCnt ga; simp only [countInGroups, beq_self_eq_true, ↓reduceIte] at this; omega
    have hGbR : countInGroups rest gb = 0 := by
      have := hCnt gb; simp only [countInGroups, beq_self_eq_true, ↓reduceIte] at this; omega
    by_cases hHere : ga = c ∨ gb = c
    · let d := if ga = c then gb else ga
      have hPairEq : (ga = c ∧ gb = d) ∨ (ga = d ∧ gb = c) := by
        dsimp only [d]
        rcases hHere with rfl | rfl
        · left; simp
        · right; simp [hgab]
      have hdc : d ≠ c := by
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hgab.symm
        · rw [← h1, ← h2]; exact hgab
      have hSet : ∀ j, (j = c ∨ j = d) ↔ (j = ga ∨ j = gb) := by
        intro j
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm
      have hOrTrue : ((ga == c) || (gb == c)) = true := by
        rcases hHere with rfl | rfl <;> simp
      have hCntD : countInGroups ((ga, gb, gk) :: rest) d = 1 := by
        rcases hPairEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [← h2]; simp [countInGroups, hgab, hGbR]
        · rw [← h1]; simp [countInGroups, Ne.symm hgab, hGaR]
      have hCrossCD : crossKOf ((ga, gb, gk) :: rest) c = crossKOf ((ga, gb, gk) :: rest) d := by
        rcases hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; simp [crossKOf]
        · rw [← h1, ← h2]; simp [crossKOf]
      have hCrossC : crossKOf ((ga, gb, gk) :: rest) c = gk := by
        simp [crossKOf, hOrTrue]
      have hStepEq : stepGroup ((ga, gb, gk) :: rest) c =
          if gk ≤ 1 then rest else (ga, gb, gk - 1) :: rest := by
        simp [stepGroup, hOrTrue]
      have hRestDisj : ∀ x ∈ rest, x.1 ≠ c ∧ x.1 ≠ d ∧ x.2.1 ≠ c ∧ x.2.1 ≠ d := by
        intro x hx
        have hNot (u : Col) (hu : u = x.1 ∨ u = x.2.1) : u ≠ c ∧ u ≠ d := by
          have hPos := mem_countInGroups_pos hx hu
          have hContra (hcd : u = c ∨ u = d) : False := by
            have h0 : countInGroups rest u = 0 := by
              rcases (hSet u).mp hcd with rfl | rfl
              · exact hGaR
              · exact hGbR
            omega
          exact ⟨fun e => hContra (Or.inl e), fun e => hContra (Or.inr e)⟩
        have h1 := hNot x.1 (Or.inl rfl)
        have h2 := hNot x.2.1 (Or.inr rfl)
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      refine ⟨d, hdc, hCntD, hCrossCD, by rw [hCrossC]; exact hgk, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hStepEq] at hx
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1] at hx; exact hNeR x hx
        · rw [ite_eq_right hk1] at hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ⟨hgab, by dsimp only; omega⟩
          · exact hNeR x hxR
      · intro j
        rw [hStepEq]
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1]; exact hCntR j
        · rw [ite_eq_right hk1]; simpa only [countInGroups] using hCnt j
      · intro j
        rw [hStepEq]
        by_cases hj : j = ga ∨ j = gb
        · have hj' : j = c ∨ j = d := (hSet j).mpr hj
          rw [ite_eq_left hj']
          have hjOr : ((ga == j) || (gb == j)) = true := by rcases hj with rfl | rfl <;> simp
          have hjR : crossKOf rest j = 0 := crossKOf_zero_of_count_zero (by
            rcases hj with rfl | rfl; exact hGaR; exact hGbR)
          simp only [crossKOf, hjOr, ↓reduceIte]
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1, hjR]; omega
          · rw [ite_eq_right hk1]; simp [crossKOf, hjOr]
        · have hj' : ¬ (j = c ∨ j = d) := fun h => hj ((hSet j).mp h)
          rw [ite_eq_right hj']
          have hjOr : ((ga == j) || (gb == j)) = false := by
            have h1 : ga ≠ j := fun e => hj (Or.inl e.symm)
            have h2 : gb ≠ j := fun e => hj (Or.inr e.symm)
            simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1]; simp [crossKOf, hjOr]
          · rw [ite_eq_right hk1]; simp [crossKOf, hjOr]
      · intro x hx
        rw [hStepEq] at hx
        by_cases hk1 : gk ≤ 1
        · rw [ite_eq_left hk1] at hx
          have hd := hRestDisj x hx
          have hNotP : ¬ ((x.1 = c ∧ x.2.1 = d) ∨ (x.1 = d ∧ x.2.1 = c)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
          exact ⟨x, List.mem_cons_of_mem _ hx, rfl, rfl, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, rfl⟩⟩
        · rw [ite_eq_right hk1] at hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ⟨(ga, gb, gk), List.mem_cons_self, rfl, rfl, by rw [ite_eq_left hPairEq]; dsimp only; omega⟩
          · have hd := hRestDisj x hxR
            have hNotP : ¬ ((x.1 = c ∧ x.2.1 = d) ∨ (x.1 = d ∧ x.2.1 = c)) := by
              rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
            exact ⟨x, List.mem_cons_of_mem _ hxR, rfl, rfl, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, rfl⟩⟩
      · intro a b k m hMem hm
        rw [hStepEq]
        rcases List.mem_cons.mp hMem with hEq | hMemR
        · injection hEq with e1 e2; injection e2 with e2a e2b; subst e1 e2a e2b
          by_cases hm0 : m = 0
          · exact Or.inl ⟨hPairEq, hm0⟩
          · right
            have hkgt : ¬ (k ≤ 1) := by omega
            rw [ite_eq_right hkgt]
            exact ⟨k - 1, List.mem_cons_self, by rw [ite_eq_left hPairEq]; omega⟩
        · right
          have hd := hRestDisj (a, b, k) hMemR
          have hNotP : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hd.1 h1; exact hd.2.1 h1
          refine ⟨k, ?_, by rw [ite_eq_right hNotP]; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hm⟩⟩
          by_cases hk1 : gk ≤ 1
          · rw [ite_eq_left hk1]; exact hMemR
          · rw [ite_eq_right hk1]; exact List.mem_cons_of_mem _ hMemR
    · have hca : ga ≠ c := fun e => hHere (Or.inl e)
      have hcb : gb ≠ c := fun e => hHere (Or.inr e)
      have hOrF : ((ga == c) || (gb == c)) = false := by
        simp [beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb]
      have hcR : countInGroups rest c = 1 := by
        simp only [countInGroups, beq_eq_false_iff_ne.mpr hca, beq_eq_false_iff_ne.mpr hcb,
          Bool.false_eq_true, ↓reduceIte] at hc1
        omega
      obtain ⟨d, hdc, hCntDR, hCrossCDR, hCrossCpos, hNeS, hCntS, hCrossS, hSubS, hMemS⟩ :=
        ih hNeR hCntR hcR
      have hda : ga ≠ d := fun e => by subst e; omega
      have hdb : gb ≠ d := fun e => by subst e; omega
      have hOrDF : ((ga == d) || (gb == d)) = false := by
        simp [beq_eq_false_iff_ne.mpr hda, beq_eq_false_iff_ne.mpr hdb]
      have hNotPHead : ¬ ((ga = c ∧ gb = d) ∨ (ga = d ∧ gb = c)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hca h1; exact hda h1
      refine ⟨d, hdc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [countInGroups, beq_eq_false_iff_ne.mpr hda, beq_eq_false_iff_ne.mpr hdb,
          Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [crossKOf, hOrF, hOrDF, Bool.false_eq_true, ↓reduceIte]; exact hCrossCDR
      · simp only [crossKOf, hOrF, Bool.false_eq_true, ↓reduceIte]; exact hCrossCpos
      · intro x hx
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact ⟨hgab, hgk⟩
        · exact hNeS x hxR
      · intro j
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte, countInGroups]
        by_cases hj : j = ga ∨ j = gb
        · have hjR0 : countInGroups rest j = 0 := by rcases hj with rfl | rfl; exact hGaR; exact hGbR
          have hStepZero : countInGroups (stepGroup rest c) j = 0 := by
            by_cases hPos : 1 ≤ countInGroups (stepGroup rest c) j
            · obtain ⟨y, hy, hyj⟩ := exists_group_of_count_pos hPos
              obtain ⟨g0, hg0, e1, e2, _⟩ := hSubS y hy
              have hMemJ : j = g0.1 ∨ j = g0.2.1 := by
                rcases hyj with h1 | h2
                · exact Or.inl (h1.trans e1)
                · exact Or.inr (h2.trans e2)
              have := mem_countInGroups_pos hg0 hMemJ
              omega
            · omega
          rw [hStepZero]
          rcases hj with rfl | rfl <;> simp [hgab, Ne.symm hgab]
        · have h1 : ga ≠ j := fun e => hj (Or.inl e.symm)
          have h2 : gb ≠ j := fun e => hj (Or.inr e.symm)
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
            Bool.false_eq_true, ↓reduceIte]
          have := hCntS j; omega
      · intro j
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte, crossKOf]
        by_cases hj : (ga == j) || (gb == j)
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hjNotCD : ¬ (j = c ∨ j = d) := by
            rcases Bool.or_eq_true_iff.mp hj with h1 | h2
            · have := beq_iff_eq.mp h1; subst this; rintro (rfl | rfl); exact hca rfl; exact hda rfl
            · have := beq_iff_eq.mp h2; subst this; rintro (rfl | rfl); exact hcb rfl; exact hdb rfl
          rw [ite_eq_right hjNotCD]
        · rw [ite_eq_right hj, ite_eq_right hj]; exact hCrossS j
      · intro x hx
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact ⟨(ga, gb, gk), List.mem_cons_self, rfl, rfl,
            by rw [ite_eq_right hNotPHead]; exact ⟨hca, hda, hcb, hdb, rfl⟩⟩
        · obtain ⟨g0, hg0, h1, h2, h3⟩ := hSubS x hxR
          exact ⟨g0, List.mem_cons_of_mem _ hg0, h1, h2, h3⟩
      · intro a b k m hMem hm
        simp only [stepGroup, hOrF, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hMem with hEq | hMemR
        · injection hEq with e1 e2; injection e2 with e2a e2b; subst e1 e2a e2b
          right; exact ⟨k, List.mem_cons_self,
            by rw [ite_eq_right hNotPHead]; exact ⟨hca, hda, hcb, hdb, hm⟩⟩
        · rcases hMemS a b k m hMemR hm with hZero | ⟨k', hk', hCond⟩
          · exact Or.inl hZero
          · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hCond⟩

/-- Inductive invariant for Generalized Pairing Defense (`capDefense`). -/
private structure GenPairInv (p : OddRep) (groups : List (Col × Col × Nat)) (caps : Col → Nat) : Prop where
  fit : ∀ c, (p.cols c).len ≤ p.h
  gValid : ∀ g ∈ groups, g.1 ≠ g.2.1 ∧ 1 ≤ g.2.2 ∧
    (p.cols g.1).len + g.2.2 ≤ p.h ∧ (p.cols g.2.1).len + g.2.2 ≤ p.h
  cntLe : ∀ c, countInGroups groups c ≤ 1
  evenRem : ∀ c, (p.h - defStartG p groups c) % 2 = 0 ∨ caps c < p.h
  capOk : ∀ c, caps c = p.h ∨
    (defStartG p groups c + 1 ≤ caps c ∧ caps c < p.h ∧
     (caps c - defStartG p groups c) % 2 = 1 ∧
     maskFour (addBit (oddRepWhiteMask p) c (caps c)) = true)
  killed : ∀ w : Window4, (∀ i, w.row i < p.h) →
    (∃ i, ((w.row i < (p.cols (w.col i)).len ∧ (p.pos.col (w.col i)).read (w.row i + 1) = .stone true) ∨
      caps (w.col i) ≤ w.row i ∨
      (defStartG p groups (w.col i) + 1 ≤ w.row i ∧ (w.row i - defStartG p groups (w.col i)) % 2 = 1))) ∨
    (∃ a b k d, (a, b, k) ∈ groups ∧ d < k ∧
      (∃ i, w.col i = a ∧ w.row i = (p.cols a).len + d) ∧
      (∃ j, w.col j = b ∧ w.row j = (p.cols b).len + d))

private theorem genPairInv_no_black_four {p : OddRep} {groups : List (Col × Col × Nat)}
    {caps : Col → Nat} (inv : GenPairInv p groups caps) : ¬ Four p.pos false := by
  intro h4
  obtain ⟨w, hw⟩ := (four_window p.pos false).mp h4
  have hRowLt (i : Fin 4) : w.row i < (p.cols (w.col i)).len := by
    have hst := (hw i).2
    simp only [OddRep.pos_col, packedAxis_succ] at hst
    split at hst
    · assumption
    · cases hst
  rcases inv.killed w (fun i => (hw i).1) with ⟨i, hForb⟩ | ⟨a, b, k, d, _, _, ⟨i, hc, hr⟩, _⟩
  · have hlt := hRowLt i
    have hst := (hw i).2
    rcases hForb with ⟨_, hW⟩ | hCap | ⟨hVert, _⟩
    · rw [hW] at hst; cases hst
    · rcases inv.capOk (w.col i) with hEq | ⟨hGe, _, _, _⟩
      · have := (hw i).1; change w.row i < p.h at this; omega
      · unfold defStartG at hGe; omega
    · unfold defStartG at hVert; omega
  · have hlt := hRowLt i; rw [hc, hr] at hlt; omega

private theorem genPairInv_no_black_four_after_move {p : OddRep} {groups : List (Col × Col × Nat)}
    {caps : Col → Nat} (inv : GenPairInv p groups caps) (c : Col) (hFree : Free p.pos c) :
    ¬ Four (play p.pos c false) false := by
  intro h4
  have hFreeLen : (p.cols c).len < p.h := by
    have := (oddFreeP_iff p c).mpr hFree; simp [oddFreeP, Nat.ble_eq] at this; omega
  obtain ⟨w, hw⟩ := (four_window _ false).mp h4
  have hCell (i : Fin 4) :
      (w.row i < (p.cols (w.col i)).len ∧ (p.pos.col (w.col i)).read (w.row i + 1) = .stone false) ∨
      (w.col i = c ∧ w.row i = (p.cols c).len) := by
    have hst := (hw i).2
    by_cases hci : w.col i = c
    · rw [hci] at hst ⊢
      simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top] at hst
      by_cases htop : w.row i = (p.cols c).len
      · right; exact ⟨rfl, htop⟩
      · left
        have hne : w.row i + 1 ≠ (p.cols c).len + 1 := by omega
        simp only [hne, ↓reduceIte, packedAxis_succ] at hst
        split at hst
        · rename_i hlt; exact ⟨hlt, by simp [OddRep.pos_col, packedAxis_succ, hlt, hst]⟩
        · cases hst
    · left
      simp only [play, hci, ↓reduceIte, OddRep.pos_col, packedAxis_succ] at hst
      split at hst
      · rename_i hlt; exact ⟨hlt, by simp [OddRep.pos_col, packedAxis_succ, hlt, hst]⟩
      · cases hst
  rcases inv.killed w (fun i => (hw i).1) with ⟨i, hForb⟩ | ⟨a, b, k, d, hMem, _, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
  · rcases hCell i with ⟨hlt, hB⟩ | ⟨hci, hri⟩
    · rcases hForb with ⟨_, hW⟩ | hCap | ⟨hVert, _⟩
      · rw [hW] at hB; cases hB
      · rcases inv.capOk (w.col i) with hEq | ⟨hGe, _, _, _⟩
        · have := (hw i).1; change w.row i < p.h at this; omega
        · unfold defStartG at hGe; omega
      · unfold defStartG at hVert; omega
    · rw [hci, hri] at hForb
      rcases hForb with ⟨hlt, _⟩ | hCap | ⟨hVert, _⟩
      · omega
      · rcases inv.capOk c with hEq | ⟨hGe, _, _, _⟩
        · omega
        · unfold defStartG at hGe; omega
      · unfold defStartG at hVert; omega
  · have hab : a ≠ b := (inv.gValid _ hMem).1
    rcases hCell i with ⟨hlt, _⟩ | ⟨hiC, _⟩
    · rw [hci, hri] at hlt; omega
    · rcases hCell j with ⟨hlt, _⟩ | ⟨hjC, _⟩
      · rw [hcj, hrj] at hlt; omega
      · rw [hci] at hiC; rw [hcj] at hjC; exact hab (hiC.trans hjC.symm)

private theorem playOddRep_len (p : OddRep) (c : Col) (x : Bool) (j : Col) :
    ((playOddRep p c x).cols j).len = if j = c then (p.cols j).len + 1 else (p.cols j).len := by
  have hpos := congrArg (fun q => (q.col j).top) (playOddRep_pos p c x)
  by_cases hj : j = c
  · subst hj
    simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top] at hpos ⊢
    omega
  · simp only [play, hj, ↓reduceIte, OddRep.pos_col, packedAxis_top] at hpos ⊢
    omega

private theorem playOddRep_white_mono (p : OddRep) (c : Col) (x : Bool)
    (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
    (hW : (p.pos.col j).read (r + 1) = .stone true) :
    ((playOddRep p c x).pos.col j).read (r + 1) = .stone true := by
  rw [← playOddRep_pos]
  by_cases hj : j = c
  · subst hj
    have hne : r + 1 ≠ (p.cols j).len + 1 := by omega
    simp only [play, ↓reduceIte, putAxis, OddRep.pos_col, packedAxis_top, hne]
    exact hW
  · simp only [play, hj, ↓reduceIte]; exact hW

private theorem maskFour_mono {m1 m2 : Col → Nat}
    (hSub : ∀ j r, (m1 j).testBit r = true → (m2 j).testBit r = true)
    (h1 : maskFour m1 = true) : maskFour m2 = true := by
  rw [maskFour_spec, hasFour_window] at h1 ⊢
  obtain ⟨w, hw⟩ := h1
  exact ⟨w, fun i => hSub _ _ (hw i)⟩

private theorem not_bwin_of_genPairInv (k : Nat) :
    ∀ p groups caps, holes p.pos = k → GenPairInv p groups caps → ¬ BWin false p.pos := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p groups caps hk inv hWin
    cases hWin with
    | terminal h4 _ => exact genPairInv_no_black_four inv h4
    | black _ c hFree hChild =>
      have hFreeLen : (p.cols c).len < p.h := by
        have := (oddFreeP_iff p c).mpr hFree; simp [oddFreeP, Nat.ble_eq] at this; omega
      have hNoB1 := genPairInv_no_black_four_after_move inv c hFree
      cases hChild with
      | terminal h4' _ => exact hNoB1 h4'
      | white _ reply =>
        let p1 := playOddRep p c false
        have hp1Pos : p1.pos = play p.pos c false := (playOddRep_pos p c false).symm
        have hp1H : p1.h = p.h := rfl
        have hp1Len (j : Col) : (p1.cols j).len = if j = c then (p.cols j).len + 1 else (p.cols j).len :=
          playOddRep_len p c false j
        by_cases hc0 : countInGroups groups c = 0
        · -- Case A: `c` is unpaired -> White replies directly above in column `c`!
          have hCrossC : crossKOf groups c = 0 := crossKOf_zero_of_count_zero hc0
          have hStC : defStartG p groups c = (p.cols c).len := by simp [defStartG, hCrossC]
          have hEvenC : (p.h - (p.cols c).len) % 2 = 0 ∨ caps c < p.h := by
            have := inv.evenRem c; rwa [hStC] at this
          have hLen2Le : (p.cols c).len + 2 ≤ p.h := by
            rcases inv.capOk c with heq | ⟨hge,hlt,_,_⟩
            · omega
            · rw [hStC] at hge
              omega
          have hFreeW : Free (play p.pos c false) c := by
            rw [← hp1Pos]; apply (oddFreeP_iff p1 c).mp
            simp only [oddFreeP, hp1Len c, hp1H, ↓reduceIte, Nat.ble_eq]; omega
          have hChild2 : BWin false (play (play p.pos c false) c true) := reply c hFreeW
          let p2 := playOddRep p1 c true
          have hp2Pos : p2.pos = play (play p.pos c false) c true := by
            rw [← playOddRep_pos, hp1Pos]
          have hp2H : p2.h = p.h := rfl
          rw [← hp2Pos] at hChild2
          have hp2Len (j : Col) : (p2.cols j).len = if j = c then (p.cols j).len + 2 else (p.cols j).len := by
            rw [playOddRep_len p1 c true j, hp1Len j]
            by_cases hj : j = c
            · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
            · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
          have hWMono (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
              (hW : (p.pos.col j).read (r + 1) = .stone true) :
              (p2.pos.col j).read (r + 1) = .stone true :=
            playOddRep_white_mono p1 c true j r (by rw [hp1Len j]; split <;> omega)
              (playOddRep_white_mono p c false j r hlt hW)
          have hNewW : (p2.pos.col c).read ((p.cols c).len + 1 + 1) = .stone true := by
            rw [hp2Pos]; simp [play, putAxis, OddRep.pos_col, packedAxis_top]
          by_cases hHitCap : (p.cols c).len + 1 = caps c
          · rcases inv.capOk c with hCapH | ⟨_, hCapLt, _, hCapM⟩
            · omega
            · have hW4 : Four p2.pos true :=
                white_four_of_maskFour_add inv.fit (by omega) (hHitCap ▸ hCapM) rfl hWMono hNewW
              exact bwin_not_of_white_four hW4 hChild2
          · have hNotInG : ∀ g ∈ groups, g.1 ≠ c ∧ g.2.1 ≠ c := by
              intro g hg
              exact ⟨fun e => by have := mem_countInGroups_pos hg (Or.inl e.symm); omega,
                fun e => by have := mem_countInGroups_pos hg (Or.inr e.symm); omega⟩
            have hInv2 : GenPairInv p2 groups caps := by
              refine ⟨?_, ?_, inv.cntLe, ?_, ?_, ?_⟩
              · intro j; rw [hp2Len j, hp2H]; split
                · rename_i hj; subst hj; exact hLen2Le
                · exact inv.fit j
              · intro g hg
                obtain ⟨h1, h2, h3, h4⟩ := inv.gValid g hg
                obtain ⟨hn1, hn2⟩ := hNotInG g hg
                exact ⟨h1, h2, by rw [hp2Len g.1, hp2H, ite_eq_right hn1]; exact h3,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_right hn2]; exact h4⟩
              · intro j
                have hSt2 : defStartG p2 groups j = if j = c then defStartG p groups j + 2 else defStartG p groups j := by
                  simp only [defStartG, hp2Len j]; split <;> omega
                rw [hSt2, hp2H]; split
                · rename_i hj; subst hj; rw [hStC]; omega
                · exact inv.evenRem j
              · intro j
                have hWSub : ∀ col r, (oddRepWhiteMask p col).testBit r = true →
                    (oddRepWhiteMask p2 col).testBit r = true := by
                  intro col r hr
                  obtain ⟨hlt, hw⟩ := (oddRepWhiteMask_bit p col r).mp hr
                  exact (oddRepWhiteMask_bit p2 col r).mpr
                    ⟨by rw [hp2Len col]; split <;> omega, hWMono col r hlt hw⟩
                rw [hp2H]
                rcases inv.capOk j with hEq | ⟨hGe, hLt, hPar, hM⟩
                · exact Or.inl hEq
                · right
                  have hM2 : maskFour (addBit (oddRepWhiteMask p2) j (caps j)) = true :=
                    maskFour_mono (fun col r hr => by
                      rcases (addBit_bit _ _ _ _ _).mp hr with h1 | h2
                      · exact (addBit_bit _ _ _ _ _).mpr (Or.inl (hWSub col r h1))
                      · exact (addBit_bit _ _ _ _ _).mpr (Or.inr h2)) hM
                  by_cases hj : j = c
                  · subst hj
                    have hSt2 : defStartG p2 groups j = (p.cols j).len + 2 := by
                      simp [defStartG, hp2Len j, hCrossC]
                    rw [hStC] at hGe hPar
                    rw [hSt2]
                    exact ⟨by omega, hLt, by omega, hM2⟩
                  · have hSt2 : defStartG p2 groups j = defStartG p groups j := by
                      simp [defStartG, hp2Len j, hj]
                    rw [hSt2]; exact ⟨hGe, hLt, hPar, hM2⟩
              · intro w hw
                rcases inv.killed w hw with ⟨i, hForb⟩ | ⟨a, b, gk, d, hMem, hdk, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
                · left; refine ⟨i, ?_⟩
                  rcases hForb with ⟨hlt, hW⟩ | hCap | ⟨hVert, hPar⟩
                  · left; exact ⟨by rw [hp2Len _]; split <;> omega, hWMono _ _ hlt hW⟩
                  · right; left; exact hCap
                  · by_cases hci : w.col i = c
                    · rw [hci] at hVert hPar ⊢
                      rw [hStC] at hVert hPar
                      by_cases hEq1 : w.row i = (p.cols c).len + 1
                      · left; exact ⟨by rw [hp2Len c]; simp; omega, hEq1 ▸ hNewW⟩
                      · right; right
                        have hSt2 : defStartG p2 groups c = (p.cols c).len + 2 := by
                          simp [defStartG, hp2Len c, hCrossC]
                        rw [hSt2]; omega
                    · right; right
                      have hSt2 : defStartG p2 groups (w.col i) = defStartG p groups (w.col i) := by
                        simp [defStartG, hp2Len _, hci]
                      rw [hSt2]; exact ⟨hVert, hPar⟩
                · right
                  obtain ⟨hn1, hn2⟩ := hNotInG (a, b, gk) hMem
                  exact ⟨a, b, gk, d, hMem, hdk,
                    ⟨i, hci, by rw [hp2Len a, ite_eq_right hn1]; exact hri⟩,
                    ⟨j, hcj, by rw [hp2Len b, ite_eq_right hn2]; exact hrj⟩⟩
            have hDec1 := holes_play hFree false
            have hDec2 := holes_play hFreeW true
            exact ih _ (by rw [hp2Pos]; omega) p2 groups caps rfl hInv2 hChild2
        · -- Case B: `c` is in a unique cross-pair group with partner `d` -> White replies in `d`!
          have hc1 : countInGroups groups c = 1 := by have := inv.cntLe c; omega
          obtain ⟨d, hdc, hCntD, hCrossCD, hCrossCpos, hNeS, hCntS, hCrossS, hSubS, hMemS⟩ :=
            group_step_props (fun g hg => ⟨(inv.gValid g hg).1, (inv.gValid g hg).2.1⟩) inv.cntLe hc1
          have hdFit : (p.cols d).len + crossKOf groups d ≤ p.h := by
            obtain ⟨g, hg, hdG⟩ := exists_group_of_count_pos (by omega : 1 ≤ countInGroups groups d)
            rw [crossKOf_of_mem inv.cntLe hg hdG]
            rcases hdG with rfl | rfl
            · exact (inv.gValid g hg).2.2.1
            · exact (inv.gValid g hg).2.2.2
          have hFreeW : Free (play p.pos c false) d := by
            rw [← hp1Pos]; apply (oddFreeP_iff p1 d).mp
            simp only [oddFreeP, hp1Len d, hp1H, ite_eq_right hdc, Nat.ble_eq]; omega
          have hChild2 : BWin false (play (play p.pos c false) d true) := reply d hFreeW
          let p2 := playOddRep p1 d true
          let groups2 := stepGroup groups c
          have hp2Pos : p2.pos = play (play p.pos c false) d true := by
            rw [← playOddRep_pos, hp1Pos]
          have hp2H : p2.h = p.h := rfl
          rw [← hp2Pos] at hChild2
          have hp2Len (j : Col) : (p2.cols j).len =
              if j = c ∨ j = d then (p.cols j).len + 1 else (p.cols j).len := by
            rw [playOddRep_len p1 d true j, hp1Len j]
            by_cases hjd : j = d
            · rw [ite_eq_left hjd, ite_eq_right (by rwa [hjd]), ite_eq_left (Or.inr hjd)]
            · rw [ite_eq_right hjd]
              by_cases hjc : j = c
              · rw [ite_eq_left hjc, ite_eq_left (Or.inl hjc)]
              · rw [ite_eq_right hjc, ite_eq_right (by rintro (h | h); exact hjc h; exact hjd h)]
          have hStEq (j : Col) : defStartG p2 groups2 j = defStartG p groups j := by
            unfold defStartG
            rw [hp2Len j, hCrossS j]
            by_cases h : j = c ∨ j = d
            · rw [ite_eq_left h, ite_eq_left h]
              rcases h with rfl | rfl <;> omega
            · rw [ite_eq_right h, ite_eq_right h]
          have hWMono (j : Col) (r : Nat) (hlt : r < (p.cols j).len)
              (hW : (p.pos.col j).read (r + 1) = .stone true) :
              (p2.pos.col j).read (r + 1) = .stone true :=
            playOddRep_white_mono p1 d true j r (by rw [hp1Len j]; split <;> omega)
              (playOddRep_white_mono p c false j r hlt hW)
          have hNewW : (p2.pos.col d).read ((p.cols d).len + 1) = .stone true := by
            rw [hp2Pos]
            simp [play, hdc, putAxis, OddRep.pos_col, packedAxis_top]
          have hInv2 : GenPairInv p2 groups2 caps := by
            refine ⟨?_, ?_, hCntS, ?_, ?_, ?_⟩
            · intro j; rw [hp2Len j, hp2H]; split
              · rename_i h; rcases h with rfl | rfl <;> omega
              · exact inv.fit j
            · intro g hg
              obtain ⟨hNeG, hGe1⟩ := hNeS g hg
              obtain ⟨g0, hg0, h1, h2, h3⟩ := hSubS g hg
              obtain ⟨_, _, hFit1, hFit2⟩ := inv.gValid g0 hg0
              by_cases hPair : (g.1 = c ∧ g.2.1 = d) ∨ (g.1 = d ∧ g.2.1 = c)
              · rw [ite_eq_left hPair] at h3
                have h1In : g.1 = c ∨ g.1 = d := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                have h2In : g.2.1 = c ∨ g.2.1 = d := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
                exact ⟨hNeG, hGe1,
                  by rw [hp2Len g.1, hp2H, ite_eq_left h1In, h1]; omega,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_left h2In, h2]; omega⟩
              · rw [ite_eq_right hPair] at h3
                obtain ⟨h1c, h1d, h2c, h2d, hkEq⟩ := h3
                have h1Not : ¬ (g.1 = c ∨ g.1 = d) := by rintro (h | h); exact h1c h; exact h1d h
                have h2Not : ¬ (g.2.1 = c ∨ g.2.1 = d) := by rintro (h | h); exact h2c h; exact h2d h
                exact ⟨hNeG, hGe1,
                  by rw [hp2Len g.1, hp2H, ite_eq_right h1Not, h1, hkEq]; exact hFit1,
                  by rw [hp2Len g.2.1, hp2H, ite_eq_right h2Not, h2, hkEq]; exact hFit2⟩
            · intro j; rw [hStEq j, hp2H]; exact inv.evenRem j
            · intro j
              rw [hStEq j, hp2H]
              have hWSub : ∀ col r, (oddRepWhiteMask p col).testBit r = true →
                  (oddRepWhiteMask p2 col).testBit r = true := by
                intro col r hr
                obtain ⟨hlt, hw⟩ := (oddRepWhiteMask_bit p col r).mp hr
                exact (oddRepWhiteMask_bit p2 col r).mpr
                  ⟨by rw [hp2Len col]; split <;> omega, hWMono col r hlt hw⟩
              rcases inv.capOk j with hEq | ⟨hGe, hLt, hPar, hM⟩
              · exact Or.inl hEq
              · exact Or.inr ⟨hGe, hLt, hPar, maskFour_mono (fun col r hr => by
                  rcases (addBit_bit _ _ _ _ _).mp hr with h1 | h2
                  · exact (addBit_bit _ _ _ _ _).mpr (Or.inl (hWSub col r h1))
                  · exact (addBit_bit _ _ _ _ _).mpr (Or.inr h2)) hM⟩
            · intro w hw
              rcases inv.killed w hw with ⟨i, hForb⟩ | ⟨a, b, gk, m, hMem, hmk, ⟨i, hci, hri⟩, ⟨j, hcj, hrj⟩⟩
              · left; refine ⟨i, ?_⟩
                rcases hForb with ⟨hlt, hW⟩ | hCap | hVert
                · left; exact ⟨by rw [hp2Len _]; split <;> omega, hWMono _ _ hlt hW⟩
                · right; left; exact hCap
                · right; right; rw [hStEq _]; exact hVert
              · rcases hMemS a b gk m hMem hmk with ⟨hPair, rfl⟩ | ⟨k', hMem', hCond⟩
                · left
                  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨j, Or.inl ⟨by rw [hcj, hp2Len b, ite_eq_left (Or.inr rfl)]; omega,
                      by rw [hcj, hrj, Nat.add_zero]; exact hNewW⟩⟩
                  · exact ⟨i, Or.inl ⟨by rw [hci, hp2Len a, ite_eq_left (Or.inr rfl)]; omega,
                      by rw [hci, hri, Nat.add_zero]; exact hNewW⟩⟩
                · right
                  by_cases hPair : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
                  · rw [ite_eq_left hPair] at hCond
                    have haCD : a = c ∨ a = d := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                    have hbCD : b = c ∨ b = d := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
                    exact ⟨a, b, k', m - 1, hMem', hCond.2,
                      ⟨i, hci, by rw [hp2Len a, ite_eq_left haCD]; omega⟩,
                      ⟨j, hcj, by rw [hp2Len b, ite_eq_left hbCD]; omega⟩⟩
                  · rw [ite_eq_right hPair] at hCond
                    obtain ⟨hac, had, hbc, hbd, hmk'⟩ := hCond
                    have haNot : ¬ (a = c ∨ a = d) := by rintro (h | h); exact hac h; exact had h
                    have hbNot : ¬ (b = c ∨ b = d) := by rintro (h | h); exact hbc h; exact hbd h
                    exact ⟨a, b, k', m, hMem', hmk',
                      ⟨i, hci, by rw [hp2Len a, ite_eq_right haNot]; exact hri⟩,
                      ⟨j, hcj, by rw [hp2Len b, ite_eq_right hbNot]; exact hrj⟩⟩
          have hDec1 := holes_play hFree false
          have hDec2 := holes_play hFreeW true
          exact ih _ (by rw [hp2Pos]; omega) p2 groups2 caps rfl hInv2 hChild2

/-- Exact Soundness of `capDefense`: if the decidable checker returns `true`,
    Black has NO forced win at `p.pos` (`¬ BWin false p.pos`). -/
theorem capDefense_sound {p : OddRep} {groups : List (Col × Col × Nat)}
    (hok : capDefense p groups = true) : ¬ BWin false p.pos := by
  unfold capDefense at hok
  simp only [six_eta] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, allCols_iff, List.all_eq_true, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hFit, hGValid⟩, hCntEven⟩, hWinAll⟩ := hok
  let caps := defWCapCol p (oddRepWhiteMask p) groups
  let forb := defForbiddenMask p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h) groups caps
  let allow := defAllowCol p (oddRepWhiteMask p) (evenBits p.h) (oddBits p.h) (lowBits p.h) groups caps
  apply not_bwin_of_genPairInv (holes p.pos) p groups caps rfl
  refine ⟨hFit, ?_, fun c => (hCntEven c).1, fun c => (hCntEven c).2, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hGValid g hg
    exact ⟨bne_iff_ne.mp h1, h2, h3, h4⟩
  · intro c
    exact findWCapAux_spec p.h (oddRepWhiteMask p) c (defStartG p groups c) p.h
      (defStartG p groups c + 1) (Nat.le_refl _) (by omega)
  · intro w hw
    by_cases hForbEx : ∃ i : Fin 4, (forb (w.col i)).testBit (w.row i) = true
    · left
      obtain ⟨i, hi⟩ := hForbEx
      refine ⟨i, ?_⟩
      simp only [forb, defForbiddenMask, Nat.testBit_or, Nat.testBit_and, bandBits_bit,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with (hW | ⟨hCap, _⟩) | ⟨⟨hSt, _⟩, hPar⟩
      · exact Or.inl ((oddRepWhiteMask_bit p (w.col i) (w.row i)).mp hW)
      · exact Or.inr (Or.inl hCap)
      · right; right
        by_cases hEv : defStartG p groups (w.col i) % 2 = 0
        · simp only [hEv, beq_self_eq_true, ↓reduceIte, oddBits_bit, decide_eq_true_eq] at hPar
          exact ⟨hSt, by omega⟩
        · have hEvF : (defStartG p groups (w.col i) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hEv
          simp only [hEvF, Bool.false_eq_true, ↓reduceIte, evenBits_bit, decide_eq_true_eq] at hPar
          exact ⟨hSt, by omega⟩
    · -- No cell of `w` is in `forb`, so every cell of `w` is in `allow`!
      have hAllowAll : ∀ i : Fin 4, (allow (w.col i)).testBit (w.row i) = true := by
        intro i
        have hNotF : (forb (w.col i)).testBit (w.row i) = false :=
          Bool.eq_false_iff.mpr fun h => hForbEx ⟨i, h⟩
        simp only [allow, defAllowCol, lowBits, Nat.testBit_xor, Nat.testBit_and,
          Nat.testBit_two_pow_sub_one, hw i, decide_true]
        change (true ^^ ((forb (w.col i)).testBit (w.row i) && true)) = true
        rw [hNotF]; rfl
      have hMAllow : maskFour allow = true := by
        rw [maskFour_spec, hasFour_window]; exact ⟨w, hAllowAll⟩
      have hWinCheck : (Encoding.lines.xs.all fun a =>
          let lm := lineMaskP allow a
          if lm = 0 then true
          else (List.range p.h).all fun baseY =>
            if lm.testBit baseY then groups.any (windowHitsGroup p a baseY) else true) = true := by
        change (if (!maskFour allow) = true then true else _) = true at hWinAll
        simp only [hMAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWinAll
        exact hWinAll
      obtain ⟨a, baseY, rfl⟩ := Encoding.covers_window w
      have hBaseLt : baseY < p.h := by
        obtain ⟨i0, hi0⟩ := line_has_zero_dy a
        have := hw i0
        simpa only [Encoding.win_row, hi0, Nat.add_zero] using this
      have hLM : (lineMaskP allow a).testBit baseY = true := by
        rw [lineMaskP_bit, List.all_eq_true]
        intro i _
        simpa only [Encoding.win_col, Encoding.win_row] using hAllowAll i
      have hLMNe : lineMaskP allow a ≠ 0 := by
        intro h0; rw [testBit_zero_of_eq_zero _ h0] at hLM; cases hLM
      have hA := (List.all_eq_true.mp hWinCheck) a (Encoding.lines.mem a)
      dsimp only at hA
      rw [ite_eq_right hLMNe] at hA
      have hHit := (List.all_eq_true.mp hA) baseY (List.mem_range.mpr hBaseLt)
      rw [ite_eq_left hLM] at hHit
      right
      obtain ⟨⟨ca, cb, gk⟩, hMem, hHitG⟩ := List.any_eq_true.mp hHit
      unfold windowHitsGroup at hHitG
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hHitG
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hi
      obtain ⟨⟨hci, hri1, hri2⟩, j, _, hcj, hrj1, hrjEq⟩ := hi
      let d := baseY + a.dy i - (p.cols ca).len
      refine ⟨ca, cb, gk, d, hMem, by omega,
        ⟨i, by simpa only [Encoding.win_col] using hci,
          by simp only [Encoding.win_row]; omega⟩,
        ⟨j, by simpa only [Encoding.win_col] using hcj,
          by simp only [Encoding.win_row]; omega⟩⟩

end C4W6OddWin.H5

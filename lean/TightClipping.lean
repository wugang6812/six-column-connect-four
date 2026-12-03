/-
  TightClipping.lean
  Lean 4 (v4.34.0-rc2) formalization of Per-Coordinate Tight Clipping
  (`tightK g r = (upperAt g r - lowerAt g r + 11) / 2`) for `PairLeaf_M`
  via Anchor-Range Bounds and Asymmetric Polarity-Aware Quantifier Elimination.

  Downstream additive module: imports `PairLeafEncoding` without modifying
  `ClippingTheorem.lean`, `PairLeafEncoding.lean`, or `SWTableChecker.lean`.
-/

import PairLeafEncoding

namespace PairLeaf180
namespace TightClipping

open PairLeaf180.Encoding

-- ============================================================================
-- 1. Per-Coordinate Clipping, Prefix Sums, and Anchor-Range Preservation
-- ============================================================================

def clipVecPer (K : Nat → Nat) (n : Nat → Nat) : Nat → Nat :=
  fun i => min (n i) (K i)

theorem sumPrefix_clipPer_eq {K n : Nat → Nat} {i j : Nat} (hij : i ≤ j)
    (hNoClip : ∀ r, i ≤ r → r < j → n r ≤ K r) :
    sumPrefix (clipVecPer K n) j - sumPrefix (clipVecPer K n) i =
      sumPrefix n j - sumPrefix n i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; simp
  | succ m ih =>
    by_cases him : i ≤ m
    · have h1 := ih him (fun r hr1 hr2 => hNoClip r hr1 (Nat.lt_succ_of_lt hr2))
      have hm_le : sumPrefix n i ≤ sumPrefix n m := sumPrefix_mono n him
      have hmc_le : sumPrefix (clipVecPer K n) i ≤ sumPrefix (clipVecPer K n) m :=
        sumPrefix_mono _ him
      have hnClip : clipVecPer K n m = n m :=
        Nat.min_eq_left (hNoClip m him (Nat.lt_succ_self m))
      simp only [sumPrefix, hnClip]
      omega
    · have hi : i = m + 1 := by omega
      subst hi; simp

theorem sumPrefix_diff_ge_of_gt_per {K n : Nat → Nat} {i j : Nat} (hij : i ≤ j)
    {r : Nat} (hr1 : i ≤ r) (hr2 : r < j) (hGt : K r < n r) :
    K r ≤ sumPrefix n j - sumPrefix n i ∧
    K r ≤ sumPrefix (clipVecPer K n) j - sumPrefix (clipVecPer K n) i := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hle1 := sumPrefix_mono n (show i ≤ m by omega)
    have hle2 := sumPrefix_mono (clipVecPer K n) (show i ≤ m by omega)
    by_cases hrm : r < m
    · have ⟨ha, hb⟩ := ih (by omega) hrm
      simp only [sumPrefix]
      omega
    · have hreq : r = m := by omega
      subst hreq
      have hmin : clipVecPer K n r = K r := Nat.min_eq_right (Nat.le_of_lt hGt)
      simp only [sumPrefix, hmin]
      omega

theorem clipping_preserves_anchor_mod2_per {h k : Nat} (K n : Nat → Nat) (α : Anchor h k) :
    evalAnchor (clipVecPer K n) α % 2 = evalAnchor n α % 2 := by
  unfold evalAnchor
  omega

def AnchorRange {h k : Nat} (lo hi : Nat → Nat) (α : Anchor h k) : Prop :=
  (∀ r, α.idx ≤ r → r < k → α.a ≤ hi r) ∧
  (∀ r, r < α.idx → lo r ≤ α.a)

theorem clipping_preserves_anchor_diff_per {h k C_lo C_hi : Nat}
    {lo hi K : Nat → Nat} (n : Nat → Nat) (α β : Anchor h k) {c : Int}
    (hα : AnchorRange lo hi α) (hβ : AnchorRange lo hi β)
    (hc : -(C_lo : Int) ≤ c ∧ c ≤ (C_hi : Int))
    (hK : ∀ r < k,
      (hi r : Int) - (lo r : Int) + (C_lo : Int) ≤ 2 * (K r : Int) ∧
      (hi r : Int) - (lo r : Int) + (C_hi : Int) + 1 ≤ 2 * (K r : Int)) :
    (evalAnchor n α - evalAnchor n β ≤ c) ↔
    (evalAnchor (clipVecPer K n) α - evalAnchor (clipVecPer K n) β ≤ c) := by
  unfold evalAnchor
  by_cases hidx : α.idx ≤ β.idx
  · by_cases hEx : ∃ r, α.idx ≤ r ∧ r < β.idx ∧ K r < n r
    · rcases hEx with ⟨r, hr1, hr2, hgt⟩
      have hrk : r < k := Nat.lt_of_lt_of_le hr2 β.hidx
      have hhi : (α.a : Int) ≤ (hi r : Int) := Int.ofNat_le.mpr (hα.1 r hr1 hrk)
      have hlo : (lo r : Int) ≤ (β.a : Int) := Int.ofNat_le.mpr (hβ.2 r hr2)
      have hKr := (hK r hrk).1
      have ⟨hd1, hd2⟩ := sumPrefix_diff_ge_of_gt_per hidx hr1 hr2 hgt
      have hle1 := sumPrefix_mono n hidx
      have hle2 := sumPrefix_mono (clipVecPer K n) hidx
      omega
    · have hNo : ∀ r, α.idx ≤ r → r < β.idx → n r ≤ K r := fun r hr1 hr2 =>
        Nat.le_of_not_lt fun hlt => hEx ⟨r, hr1, hr2, hlt⟩
      have heq := sumPrefix_clipPer_eq hidx hNo
      have hle1 := sumPrefix_mono n hidx
      have hle2 := sumPrefix_mono (clipVecPer K n) hidx
      omega
  · have hidx2 : β.idx ≤ α.idx := by omega
    by_cases hEx : ∃ r, β.idx ≤ r ∧ r < α.idx ∧ K r < n r
    · rcases hEx with ⟨r, hr1, hr2, hgt⟩
      have hrk : r < k := Nat.lt_of_lt_of_le hr2 α.hidx
      have hlo : (lo r : Int) ≤ (α.a : Int) := Int.ofNat_le.mpr (hα.2 r hr2)
      have hhi : (β.a : Int) ≤ (hi r : Int) := Int.ofNat_le.mpr (hβ.1 r hr1 hrk)
      have hKr := (hK r hrk).2
      have ⟨hd1, hd2⟩ := sumPrefix_diff_ge_of_gt_per hidx2 hr1 hr2 hgt
      have hle1 := sumPrefix_mono n hidx2
      have hle2 := sumPrefix_mono (clipVecPer K n) hidx2
      omega
    · have hNo : ∀ r, β.idx ≤ r → r < α.idx → n r ≤ K r := fun r hr1 hr2 =>
        Nat.le_of_not_lt fun hlt => hEx ⟨r, hr1, hr2, hlt⟩
      have heq := sumPrefix_clipPer_eq hidx2 hNo
      have hle1 := sumPrefix_mono n hidx2
      have hle2 := sumPrefix_mono (clipVecPer K n) hidx2
      omega

-- ============================================================================
-- 2. Generic DNF Property Propagation & Tight Asymmetric QE Bounds [-10, +8]
-- ============================================================================

def DNFProp {h k : Nat} (P : DiffAtom h k → Prop)
    (d : List (List (DiffAtom h k))) : Prop :=
  ∀ cl ∈ d, ∀ a ∈ cl, P a

theorem dnfProp_disj {h k : Nat} {P : DiffAtom h k → Prop}
    {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFProp P d1) (h2 : DNFProp P d2) : DNFProp P (disjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_append.mp hcl with hm | hm
  · exact h1 cl hm a ha
  · exact h2 cl hm a ha

theorem dnfProp_conj {h k : Nat} {P : DiffAtom h k → Prop}
    {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFProp P d1) (h2 : DNFProp P d2) : DNFProp P (conjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_flatMap.mp hcl with ⟨c1, hc1, hm⟩
  rcases List.mem_map.mp hm with ⟨c2, hc2, rfl⟩
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact h1 c1 hc1 a ha1
  · exact h2 c2 hc2 a ha2

theorem dnfProp_mono {h k : Nat} {P Q : DiffAtom h k → Prop}
    (hImpl : ∀ a, P a → Q a) {d : List (List (DiffAtom h k))}
    (hd : DNFProp P d) : DNFProp Q d :=
  fun cl hcl a ha => hImpl a (hd cl hcl a ha)

def ExprDNFProp {h k : Nat} (P : DiffAtom h k → Prop) (pos : Bool) :
    BExpr h k → Prop
  | .tt => True
  | .ff => True
  | .atom a => if pos then P a else P (negAtom a)
  | .neg e => ExprDNFProp P (!pos) e
  | .conj e1 e2 => ExprDNFProp P pos e1 ∧ ExprDNFProp P pos e2
  | .disj e1 e2 => ExprDNFProp P pos e1 ∧ ExprDNFProp P pos e2

theorem exprDNFProp_mono {h k : Nat} {P Q : DiffAtom h k → Prop}
    (hImpl : ∀ a, P a → Q a) {pos : Bool} {e : BExpr h k}
    (he : ExprDNFProp P pos e) : ExprDNFProp Q pos e := by
  induction e generalizing pos with
  | tt | ff => trivial
  | atom a =>
    cases pos <;> simp only [ExprDNFProp, Bool.false_eq_true, ↓reduceIte] at he ⊢
    · exact hImpl _ he
    · exact hImpl _ he
  | neg e ih => exact ih he
  | conj e1 e2 ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | disj e1 e2 ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩

theorem dnfProp_toDNF_both {h k : Nat} {P : DiffAtom h k → Prop} {e : BExpr h k} :
    (ExprDNFProp P true e → DNFProp P (toDNFPos e)) ∧
    (ExprDNFProp P false e → DNFProp P (toDNFPos.toDNFNeg e)) := by
  induction e with
  | tt => simp [toDNFPos, toDNFPos.toDNFNeg, DNFProp]
  | ff => simp [toDNFPos, toDNFPos.toDNFNeg, DNFProp]
  | atom a =>
    refine ⟨?_, ?_⟩
    · intro hP cl hcl x hx
      simp only [toDNFPos, List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at hx; subst hx
      exact hP
    · intro hP cl hcl x hx
      simp only [toDNFPos.toDNFNeg, List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at hx; subst hx
      exact hP
  | neg e ih =>
    exact ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | conj e1 e2 ih1 ih2 =>
    exact ⟨fun ⟨h1, h2⟩ => dnfProp_conj (ih1.1 h1) (ih2.1 h2),
           fun ⟨h1, h2⟩ => dnfProp_disj (ih1.2 h1) (ih2.2 h2)⟩
  | disj e1 e2 ih1 ih2 =>
    exact ⟨fun ⟨h1, h2⟩ => dnfProp_disj (ih1.1 h1) (ih2.1 h2),
           fun ⟨h1, h2⟩ => dnfProp_conj (ih1.2 h1) (ih2.2 h2)⟩

theorem exprDNFProp_dnfToBExpr_neg {h k : Nat} {P : DiffAtom h k → Prop}
    {d : List (List (DiffAtom h k))}
    (hd : DNFProp (fun a => P (negAtom a)) d) :
    ExprDNFProp P false (dnfToBExpr d) := by
  have hCl : ∀ cl : List (DiffAtom h k), (∀ a ∈ cl, P (negAtom a)) →
      ExprDNFProp P false (clauseToBExpr cl) := by
    intro cl hcl
    induction cl with
    | nil => trivial
    | cons a xs ih =>
      exact ⟨hcl a (by simp), ih (fun x hx => hcl x (by simp [hx]))⟩
  induction d with
  | nil => trivial
  | cons cl cls ih =>
    exact ⟨hCl cl (fun a ha => hd cl (by simp) a ha), ih (fun c hc => hd c (by simp [hc]))⟩

-- Anchor-range propagation through DNF and QE

def TermAnchors {h k : Nat} (lo hi : Nat → Nat) : Term h k → Prop
  | .anchor α => AnchorRange lo hi α
  | .varY => True
  | .varZ => True

def AtomAnchors {h k : Nat} (lo hi : Nat → Nat) : DiffAtom h k → Prop
  | .diff t1 t2 _ => TermAnchors lo hi t1 ∧ TermAnchors lo hi t2
  | .mod2 t _ => TermAnchors lo hi t

theorem atomAnchors_negAtom {h k : Nat} {lo hi : Nat → Nat} {a : DiffAtom h k}
    (ha : AtomAnchors lo hi a) : AtomAnchors lo hi (negAtom a) := by
  cases a with
  | diff _ _ _ => exact ⟨ha.2, ha.1⟩
  | mod2 _ _ => exact ha

private theorem splitClause_anchors {h k : Nat} {lo hi : Nat → Nat}
    (v : Term h k) (p : Bool) :
    ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
      (∀ x ∈ rest, AtomAnchors lo hi x) →
      (∀ x ∈ lbs0, TermAnchors lo hi x.1) →
      (∀ x ∈ ubs0, TermAnchors lo hi x.1) →
      (∀ x ∈ indep0, AtomAnchors lo hi x) →
      ∀ lbs ubs indep, splitClause v p rest lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
        (∀ x ∈ lbs, TermAnchors lo hi x.1) ∧
        (∀ x ∈ ubs, TermAnchors lo hi x.1) ∧
        (∀ x ∈ indep, AtomAnchors lo hi x) := by
  intro rest
  induction rest with
  | nil =>
    intro lbs0 ubs0 indep0 _ hl hu hi' lbs ubs indep hs
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨hl, hu, hi'⟩
  | cons x xs ih =>
    intro lbs0 ubs0 indep0 hrest hl hu hi' lbs ubs indep hs
    have hx := hrest x (by simp)
    have hxs : ∀ z ∈ xs, AtomAnchors lo hi z := fun z hz => hrest z (by simp [hz])
    cases x with
    | mod2 t q =>
      simp only [splitClause] at hs
      by_cases htv : t == v
      · simp only [htv, ↓reduceIte] at hs
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
      · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hs
        exact ih _ _ _ hxs hl hu
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx; exact hi' z hr)
          _ _ _ hs
    | diff t1 t2 c =>
      simp only [splitClause] at hs
      by_cases hBoth : t1 == v && t2 == v
      · simp only [hBoth, ↓reduceIte] at hs
        by_cases h0 : 0 ≤ c
        · simp only [h0, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [h0, ↓reduceIte] at hs; contradiction
      · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hs
        by_cases h2 : t2 == v
        · simp only [h2, ↓reduceIte] at hs
          exact ih _ _ _ hxs
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx.1; exact hl z hr)
            hu hi' _ _ _ hs
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hs
          by_cases h1 : t1 == v
          · simp only [h1, ↓reduceIte] at hs
            exact ih _ _ _ hxs hl
              (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx.2; exact hu z hr)
              hi' _ _ _ hs
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
            exact ih _ _ _ hxs hl hu
              (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx; exact hi' z hr)
              _ _ _ hs

private theorem expandLBBranches_anchors {h k : Nat} {lo hi : Nat → Nat} (p : Bool)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, TermAnchors lo hi x.1)
    (hUbs : ∀ x ∈ ubs, TermAnchors lo hi x.1)
    (hIndep : ∀ a ∈ indep, AtomAnchors lo hi a) :
    DNFProp (AtomAnchors lo hi) (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, TermAnchors lo hi x.1) →
        DNFProp (AtomAnchors lo hi) cls →
        DNFProp (AtomAnchors lo hi) (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hcls
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        intro cl hcl a ha
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hx
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              exact ⟨hx, hUbs ub hub⟩
            · exact hcls cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hx
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              exact ⟨hx, hUbs ub hub⟩
            · exact hcls cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

theorem elimVarDNF_keeps_anchors {h k : Nat} {lo hi : Nat → Nat} (v : Term h k)
    {d : List (List (DiffAtom h k))} (hd : DNFProp (AtomAnchors lo hi) d) :
    DNFProp (AtomAnchors lo hi) (elimVarDNF v d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause v p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have hInv := splitClause_anchors v p cl [] [] [] (hd cl hcl)
      (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_anchors p hInv.1 hInv.2.1 hInv.2.2 cl' hmem2 a ha

-- Asymmetric 5-stage constant-bound predicates

def AtomPhi {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) .varY c => 0 ≤ c ∧ c ≤ 3
  | .diff .varY (.anchor _) c => -4 ≤ c ∧ c ≤ 1
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

def AtomPsi {h k : Nat} : DiffAtom h k → Prop
  | .mod2 _ _ => True
  | .diff (.anchor _) .varZ c => -1 ≤ c ∧ c ≤ 3
  | .diff .varZ (.anchor _) c => -4 ≤ c ∧ c ≤ 1
  | .diff .varZ .varY c => -4 ≤ c ∧ c ≤ 4
  | .diff (.anchor _) .varY c => -1 ≤ c ∧ c ≤ 3
  | .diff .varY (.anchor _) c => -3 ≤ c ∧ c ≤ 0
  | .diff .varY .varY _ => True
  | .diff .varZ .varZ _ => True
  | .diff _ _ _ => False

def AtomDZ {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) (.anchor _) c => -6 ≤ c ∧ c ≤ 4
  | .diff (.anchor _) .varY c => -6 ≤ c ∧ c ≤ 7
  | .diff .varY (.anchor _) c => -3 ≤ c ∧ c ≤ 0
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

def AtomBad {h k : Nat} : DiffAtom h k → Prop
  | .mod2 t _ => t ≠ .varZ
  | .diff (.anchor _) (.anchor _) c => -5 ≤ c ∧ c ≤ 5
  | .diff (.anchor _) .varY c => -1 ≤ c ∧ c ≤ 3
  | .diff .varY (.anchor _) c => -8 ≤ c ∧ c ≤ 5
  | .diff .varY .varY _ => True
  | .diff _ _ _ => False

def AtomGround {h k : Nat} : DiffAtom h k → Prop
  | .mod2 (.anchor _) _ => True
  | .diff (.anchor _) (.anchor _) c => -10 ≤ c ∧ c ≤ 8
  | _ => False

theorem atomBad_of_phi {h k : Nat} {a : DiffAtom h k} (ha : AtomPhi a) : AtomBad a := by
  cases a with
  | mod2 t q => exact ha
  | diff t1 t2 c =>
    cases t1 <;> cases t2 <;> simp only [AtomPhi, AtomBad] at ha ⊢ <;> first | exact ha | omega

theorem atomBad_of_neg_dz {h k : Nat} {a : DiffAtom h k} (ha : AtomDZ a) :
    AtomBad (negAtom a) := by
  cases a with
  | mod2 t q => exact ha
  | diff t1 t2 c =>
    cases t1 <;> cases t2 <;> simp only [AtomDZ, negAtom, AtomBad] at ha ⊢ <;> first | exact ha | omega

def IsAnchor {h k : Nat} : Term h k → Prop
  | .anchor _ => True
  | _ => False

private def PsiLB {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 3

private def PsiUB {h k : Nat} (x : Term h k × Int) : Prop :=
  (IsAnchor x.1 ∧ -4 ≤ x.2 ∧ x.2 ≤ 1) ∨ (x.1 = .varY ∧ -4 ≤ x.2 ∧ x.2 ≤ 4)

private theorem splitClause_varZ_psi {h k : Nat} (p : Bool) :
    ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
      (∀ x ∈ rest, AtomPsi x) →
      (∀ x ∈ lbs0, PsiLB x) →
      (∀ x ∈ ubs0, PsiUB x) →
      (∀ x ∈ indep0, AtomDZ x) →
      ∀ lbs ubs indep, splitClause .varZ p rest lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
        (∀ x ∈ lbs, PsiLB x) ∧ (∀ x ∈ ubs, PsiUB x) ∧ (∀ x ∈ indep, AtomDZ x) := by
  intro rest
  induction rest with
  | nil =>
    intro lbs0 ubs0 indep0 _ hl hu hi' lbs ubs indep hs
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨hl, hu, hi'⟩
  | cons x xs ih =>
    intro lbs0 ubs0 indep0 hrest hl hu hi' lbs ubs indep hs
    have hx := hrest x (by simp)
    have hxs : ∀ z ∈ xs, AtomPsi z := fun z hz => hrest z (by simp [hz])
    cases x with
    | mod2 t q =>
      simp only [splitClause] at hs
      by_cases htv : t == .varZ
      · simp only [htv, ↓reduceIte] at hs
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
      · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hs
        have hNe : t ≠ .varZ := fun h => htv (beq_iff_eq.mpr h)
        exact ih _ _ _ hxs hl hu
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hNe; exact hi' z hr)
          _ _ _ hs
    | diff t1 t2 c =>
      simp only [splitClause] at hs
      cases t1 with
      | varZ =>
        cases t2 with
        | varZ =>
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hs
          split at hs
          · exact ih _ _ _ hxs hl hu hi' _ _ _ hs
          · contradiction
        | anchor β =>
          simp only [AtomPsi] at hx
          have hxub : PsiUB (Term.anchor β, c) := Or.inl ⟨trivial, hx⟩
          have hf2 : (Term.anchor β == (.varZ : Term h k)) = false := rfl
          have ht1 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
        | varY =>
          simp only [AtomPsi] at hx
          have hxub : PsiUB ((Term.varY : Term h k), c) := Or.inr ⟨rfl, hx⟩
          have hf2 : (Term.varY == (.varZ : Term h k)) = false := rfl
          have ht1 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
      | anchor α =>
        cases t2 with
        | varZ =>
          simp only [AtomPsi] at hx
          have hxlb : PsiLB (Term.anchor α, c) := ⟨trivial, hx⟩
          have ht2 : ((.varZ : Term h k) == .varZ) = true := rfl
          simp only [↓reduceIte, ht2] at hs
          exact ih _ _ _ hxs
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxlb; exact hl z hr)
            hu hi' _ _ _ hs
        | anchor β => simp [AtomPsi] at hx
        | varY =>
          simp only [AtomPsi] at hx
          have hdz : AtomDZ (DiffAtom.diff (Term.anchor α) .varY c) := by
            simp only [AtomDZ]; omega
          have hf2 : (Term.varY == (.varZ : Term h k)) = false := rfl
          have hf3 : (Term.anchor α == (.varZ : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs
      | varY =>
        cases t2 with
        | varZ => simp [AtomPsi] at hx
        | anchor β =>
          simp only [AtomPsi] at hx
          have hdz : AtomDZ (DiffAtom.diff .varY (Term.anchor β) c) := hx
          have hf2 : (Term.anchor β == (.varZ : Term h k)) = false := rfl
          have hf3 : (Term.varY == (.varZ : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs
        | varY =>
          have hdz : AtomDZ (DiffAtom.diff .varY (.varY : Term h k) c) := trivial
          have hf2 : ((.varY : Term h k) == .varZ) = false := rfl
          simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hdz; exact hi' z hr)
            _ _ _ hs

private theorem expandLBBranches_varZ_psi {h k : Nat} (p : Bool)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, PsiLB x) (hUbs : ∀ x ∈ ubs, PsiUB x)
    (hIndep : ∀ a ∈ indep, AtomDZ a) :
    DNFProp AtomDZ (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have pair_ok : ∀ (lb ub : Term h k × Int) (d : Int),
        PsiLB lb → PsiUB ub → (-1 ≤ d ∧ d ≤ 0) →
        AtomDZ (DiffAtom.diff lb.1 ub.1 (lb.2 + ub.2 + d)) := by
      rintro ⟨t1, c1⟩ ⟨t2, c2⟩ d ⟨ht1, hc1⟩ h2 hd
      cases t1 with
      | varY | varZ => simp [IsAnchor] at ht1
      | anchor α =>
        rcases h2 with ⟨ht2, hc2⟩ | ⟨rfl, hc2⟩
        · cases t2 with
          | varY | varZ => simp [IsAnchor] at ht2
          | anchor β => simp only [AtomDZ]; omega
        · simp only [AtomDZ]; omega
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, PsiLB x) → DNFProp AtomDZ cls →
        DNFProp AtomDZ (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hcls
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        have hmod : ∀ q, AtomDZ (DiffAtom.mod2 x.1 q) := by
          intro q
          cases hx1 : x.1 with
          | anchor _ => simp [AtomDZ]
          | varY => simp [AtomDZ]
          | varZ => simp [PsiLB, IsAnchor, hx1] at hx
        intro cl hcl a ha
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa using pair_ok x ub 0 hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa [Int.sub_eq_add_neg] using pair_ok x ub (-1) hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

theorem elimVarDNF_varZ_psi {h k : Nat} {d : List (List (DiffAtom h k))}
    (hd : DNFProp AtomPsi d) : DNFProp AtomDZ (elimVarDNF Term.varZ d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause Term.varZ p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have hInv := splitClause_varZ_psi p cl [] [] [] (hd cl hcl)
      (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_varZ_psi p hInv.1 hInv.2.1 hInv.2.2 cl' hmem2 a ha

private def BadLB {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 3

private def BadUB {h k : Nat} (x : Term h k × Int) : Prop :=
  IsAnchor x.1 ∧ -8 ≤ x.2 ∧ x.2 ≤ 5

private theorem splitClause_varY_bad {h k : Nat} (p : Bool) :
    ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
      (∀ x ∈ rest, AtomBad x) →
      (∀ x ∈ lbs0, BadLB x) →
      (∀ x ∈ ubs0, BadUB x) →
      (∀ x ∈ indep0, AtomGround x) →
      ∀ lbs ubs indep, splitClause .varY p rest lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
        (∀ x ∈ lbs, BadLB x) ∧ (∀ x ∈ ubs, BadUB x) ∧ (∀ x ∈ indep, AtomGround x) := by
  intro rest
  induction rest with
  | nil =>
    intro lbs0 ubs0 indep0 _ hl hu hi' lbs ubs indep hs
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨hl, hu, hi'⟩
  | cons x xs ih =>
    intro lbs0 ubs0 indep0 hrest hl hu hi' lbs ubs indep hs
    have hx := hrest x (by simp)
    have hxs : ∀ z ∈ xs, AtomBad z := fun z hz => hrest z (by simp [hz])
    cases x with
    | mod2 t q =>
      simp only [splitClause] at hs
      cases t with
      | anchor α =>
        have hf : (Term.anchor α == (.varY : Term h k)) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs
        exact ih _ _ _ hxs hl hu
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; trivial; exact hi' z hr)
          _ _ _ hs
      | varZ => exact False.elim (hx rfl)
      | varY =>
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu hi' _ _ _ hs
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
    | diff t1 t2 c =>
      simp only [splitClause] at hs
      cases t1 with
      | varZ =>
        cases t2 <;> simp [AtomBad] at hx
      | varY =>
        cases t2 with
        | varZ => simp [AtomBad] at hx
        | varY =>
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hs
          split at hs
          · exact ih _ _ _ hxs hl hu hi' _ _ _ hs
          · contradiction
        | anchor β =>
          simp only [AtomBad] at hx
          have hxub : BadUB (Term.anchor β, c) := ⟨trivial, hx⟩
          have hf2 : (Term.anchor β == (.varY : Term h k)) = false := rfl
          have ht1 : ((.varY : Term h k) == .varY) = true := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hf2, ht1] at hs
          exact ih _ _ _ hxs hl
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxub; exact hu z hr)
            hi' _ _ _ hs
      | anchor α =>
        cases t2 with
        | varZ => simp [AtomBad] at hx
        | varY =>
          simp only [AtomBad] at hx
          have hxlb : BadLB (Term.anchor α, c) := ⟨trivial, hx⟩
          have ht2 : ((.varY : Term h k) == .varY) = true := rfl
          simp only [↓reduceIte, ht2] at hs
          exact ih _ _ _ hxs
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hxlb; exact hl z hr)
            hu hi' _ _ _ hs
        | anchor β =>
          simp only [AtomBad] at hx
          have hg : AtomGround (DiffAtom.diff (Term.anchor α) (Term.anchor β) c) := by
            simp only [AtomGround]; omega
          have hf2 : (Term.anchor β == (.varY : Term h k)) = false := rfl
          have hf3 : (Term.anchor α == (.varY : Term h k)) = false := rfl
          simp only [hf2, hf3, Bool.false_eq_true, ↓reduceIte] at hs
          exact ih _ _ _ hxs hl hu
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hg; exact hi' z hr)
            _ _ _ hs

private theorem expandLBBranches_varY_bad {h k : Nat} (p : Bool)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, BadLB x) (hUbs : ∀ x ∈ ubs, BadUB x)
    (hIndep : ∀ a ∈ indep, AtomGround a) :
    DNFProp AtomGround (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have pair_ok : ∀ (lb ub : Term h k × Int) (d : Int),
        BadLB lb → BadUB ub → (-1 ≤ d ∧ d ≤ 0) →
        AtomGround (DiffAtom.diff lb.1 ub.1 (lb.2 + ub.2 + d)) := by
      rintro ⟨t1, c1⟩ ⟨t2, c2⟩ d ⟨ht1, hc1⟩ ⟨ht2, hc2⟩ hd
      cases t1 with
      | varY | varZ => simp [IsAnchor] at ht1
      | anchor α =>
        cases t2 with
        | varY | varZ => simp [IsAnchor] at ht2
        | anchor β => simp only [AtomGround]; omega
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, BadLB x) → DNFProp AtomGround cls →
        DNFProp AtomGround (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hcls
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        have hmod : ∀ q, AtomGround (DiffAtom.mod2 x.1 q) := by
          intro q
          cases hx1 : x.1 with
          | anchor _ => trivial
          | varY => simp [BadLB, IsAnchor, hx1] at hx
          | varZ => simp [BadLB, IsAnchor, hx1] at hx
        intro cl hcl a ha
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa using pair_ok x ub 0 hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hmod _
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              simpa [Int.sub_eq_add_neg] using pair_ok x ub (-1) hx (hUbs ub hub) (by omega)
            · exact hcls cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

theorem elimVarDNF_varY_bad {h k : Nat} {d : List (List (DiffAtom h k))}
    (hd : DNFProp AtomBad d) : DNFProp AtomGround (elimVarDNF Term.varY d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause Term.varY p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have hInv := splitClause_varY_bad p cl [] [] [] (hd cl hcl)
      (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_varY_bad p hInv.1 hInv.2.1 hInv.2.2 cl' hmem2 a ha

theorem clipping_preserves_anchor_atom_per {h k : Nat}
    {lo hi K : Nat → Nat} (n : Nat → Nat) {a : DiffAtom h k}
    (hAnch : AtomAnchors lo hi a) (hG : AtomGround a)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 10 ≤ 2 * (K r : Int)) :
    evalAtom n 0 0 a ↔ evalAtom (clipVecPer K n) 0 0 a := by
  cases a with
  | diff t1 t2 c =>
    cases t1 with
    | anchor α =>
      cases t2 with
      | anchor β =>
        simp only [evalAtom, evalTerm]
        simp only [AtomAnchors, TermAnchors] at hAnch
        simp only [AtomGround] at hG
        exact clipping_preserves_anchor_diff_per (C_lo := 10) (C_hi := 8)
          n α β hAnch.1 hAnch.2 hG
          (fun r hr => ⟨(hK r hr), by have := hK r hr; omega⟩)
      | varY => simp [AtomGround] at hG
      | varZ => simp [AtomGround] at hG
    | varY => simp [AtomGround] at hG
    | varZ => simp [AtomGround] at hG
  | mod2 t p =>
    cases t with
    | anchor α =>
      simp only [evalAtom, evalTerm, clipping_preserves_anchor_mod2_per K n α]
    | varY => simp [AtomGround] at hG
    | varZ => simp [AtomGround] at hG

theorem clipping_preserves_ground_dnf_per {h k : Nat}
    {lo hi K : Nat → Nat} (n : Nat → Nat) {d : List (List (DiffAtom h k))}
    (hAnch : DNFProp (AtomAnchors lo hi) d) (hG : DNFProp AtomGround d)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 10 ≤ 2 * (K r : Int)) :
    evalDNF n 0 0 d ↔ evalDNF (clipVecPer K n) 0 0 d := by
  constructor
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h =>
      (clipping_preserves_anchor_atom_per n (hAnch cl hcl a h) (hG cl hcl a h) hK).mp (ha a h)⟩
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h =>
      (clipping_preserves_anchor_atom_per n (hAnch cl hcl a h) (hG cl hcl a h) hK).mpr (ha a h)⟩

theorem clipping_forall_exists_per_iff {h k : Nat} {lo hi K : Nat → Nat}
    (n : Nat → Nat) (Phi Psi : BExpr h k)
    (hPhiAnch : ExprDNFProp (AtomAnchors lo hi) true Phi)
    (hPsiAnch : ExprDNFProp (AtomAnchors lo hi) true Psi)
    (hPhiGood : ExprDNFProp AtomPhi true Phi)
    (hPsiGood : ExprDNFProp AtomPsi true Psi)
    (hK : ∀ r < k, (hi r : Int) - (lo r : Int) + 10 ≤ 2 * (K r : Int)) :
    (∀ y : Int, evalBExpr n y 0 Phi → ∃ z : Int, evalBExpr n y z Psi) ↔
    (∀ y : Int, evalBExpr (clipVecPer K n) y 0 Phi →
      ∃ z : Int, evalBExpr (clipVecPer K n) y z Psi) := by
  let dZ := elimVarDNF Term.varZ (toDNFPos Psi)
  have hdZ_anch : DNFProp (AtomAnchors lo hi) dZ :=
    elimVarDNF_keeps_anchors Term.varZ (dnfProp_toDNF_both.1 hPsiAnch)
  have hdZ_good : DNFProp AtomDZ dZ :=
    elimVarDNF_varZ_psi (dnfProp_toDNF_both.1 hPsiGood)
  have hdZ_eval : ∀ (m : Nat → Nat) (y : Int),
      (∃ z : Int, evalBExpr m y z Psi) ↔ evalDNF m y 0 dZ := by
    intro m y
    calc
      (∃ z : Int, evalBExpr m y z Psi) ↔ (∃ z : Int, evalDNF m y z (toDNFPos Psi)) := by
        constructor <;> rintro ⟨z, hz⟩
        · exact ⟨z, (eval_toDNF_both m y z Psi).1.mpr hz⟩
        · exact ⟨z, (eval_toDNF_both m y z Psi).1.mp hz⟩
      _ ↔ evalDNF m y 0 dZ := elimVarDNF_varZ_sound m y (toDNFPos Psi)
  let badExpr : BExpr h k := .conj Phi (.neg (dnfToBExpr dZ))
  have hBadAnch : ExprDNFProp (AtomAnchors lo hi) true badExpr := by
    refine ⟨hPhiAnch, ?_⟩
    exact exprDNFProp_dnfToBExpr_neg (dnfProp_mono (fun _ => atomAnchors_negAtom) hdZ_anch)
  have hBadGood : ExprDNFProp AtomBad true badExpr := by
    refine ⟨exprDNFProp_mono (fun _ => atomBad_of_phi) hPhiGood, ?_⟩
    exact exprDNFProp_dnfToBExpr_neg (dnfProp_mono (fun _ => atomBad_of_neg_dz) hdZ_good)
  let dBad := toDNFPos badExpr
  let dGround := elimVarDNF Term.varY dBad
  have hdGroundAnch : DNFProp (AtomAnchors lo hi) dGround :=
    elimVarDNF_keeps_anchors Term.varY (dnfProp_toDNF_both.1 hBadAnch)
  have hdGroundGood : DNFProp AtomGround dGround :=
    elimVarDNF_varY_bad (dnfProp_toDNF_both.1 hBadGood)
  have hEquiv : ∀ (m : Nat → Nat),
      (∀ y : Int, evalBExpr m y 0 Phi → ∃ z : Int, evalBExpr m y z Psi) ↔
      ¬ evalDNF m 0 0 dGround := by
    intro m
    calc
      (∀ y : Int, evalBExpr m y 0 Phi → ∃ z : Int, evalBExpr m y z Psi)
          ↔ ¬ (∃ y : Int, evalBExpr m y 0 Phi ∧ ¬ ∃ z : Int, evalBExpr m y z Psi) := by
            constructor
            · rintro h ⟨y, h1, h2⟩; exact h2 (h y h1)
            · intro hn y h1
              exact Classical.byContradiction fun h2 => hn ⟨y, h1, h2⟩
      _ ↔ ¬ (∃ y : Int, evalBExpr m y 0 badExpr) := by
            apply not_congr
            apply exists_congr
            intro y
            simp only [badExpr, evalBExpr, hdZ_eval m y, eval_dnfToBExpr]
      _ ↔ ¬ (∃ y : Int, evalDNF m y 0 dBad) := by
            apply not_congr
            apply exists_congr
            intro y
            exact (eval_toDNF_both m y 0 badExpr).1.symm
      _ ↔ ¬ evalDNF m 0 0 dGround := by
            apply not_congr
            exact elimVarDNF_varY_sound m dBad
  rw [hEquiv n, hEquiv (clipVecPer K n)]
  exact not_congr (clipping_preserves_ground_dnf_per n hdGroundAnch hdGroundGood hK)

-- ============================================================================
-- 3. Frame Coordinate Spread `upperAt`, `lowerAt`, `tightK` & Anchor Ranges
-- ============================================================================

def upperCol {h k : Nat} (g : Frame h k) (r : Nat) (c : Fin 6) : Nat :=
  if hr : r < k then
    min ((g.chain.shape ⟨r, hr⟩).level c) (g.base.ht c + g.base.ht c % 2)
  else 0

def upperAt {h k : Nat} (g : Frame h k) (r : Nat) : Nat :=
  (fins 6).xs.foldl (fun acc c => max acc (upperCol g r c)) 0

def lowerCol {h k : Nat} (g : Frame h k) (r : Nat) (c : Fin 6) : Nat :=
  if hr : r < k then
    if (g.chain.shape ⟨r, hr⟩).level c ≤ g.base.ht c then
      (g.chain.shape ⟨r, hr⟩).level c
    else h
  else h

def lowerAt {h k : Nat} (g : Frame h k) (r : Nat) : Nat :=
  (fins 6).xs.foldl (fun acc c => min acc (lowerCol g r c)) h

def tightK {h k : Nat} (g : Frame h k) (r : Nat) : Nat :=
  (upperAt g r - lowerAt g r + 11) / 2

private theorem foldl_max_spec {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ hx => by cases hx⟩
  | cons y ys ih =>
    have hys := ih (max init (f y))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hys.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right _ _) hys.1
    · exact hys.2 x hx'

private theorem foldl_min_spec {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => min acc (f x)) init ≤ init ∧
    ∀ x ∈ xs, xs.foldl (fun acc x => min acc (f x)) init ≤ f x := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ hx => by cases hx⟩
  | cons y ys ih =>
    have hys := ih (min init (f y))
    refine ⟨Nat.le_trans hys.1 (Nat.min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans hys.1 (Nat.min_le_right _ _)
    · exact hys.2 x hx'

theorem upperCol_le_upperAt {h k : Nat} (g : Frame h k) (r : Nat) (c : Fin 6) :
    upperCol g r c ≤ upperAt g r :=
  (foldl_max_spec (upperCol g r) (fins 6).xs 0).2 c ((fins 6).mem c)

theorem lowerAt_le_h {h k : Nat} (g : Frame h k) (r : Nat) :
    lowerAt g r ≤ h :=
  (foldl_min_spec (lowerCol g r) (fins 6).xs h).1

theorem lowerAt_le_lowerCol {h k : Nat} (g : Frame h k) (r : Nat) (c : Fin 6) :
    lowerAt g r ≤ lowerCol g r c :=
  (foldl_min_spec (lowerCol g r) (fins 6).xs h).2 c ((fins 6).mem c)

theorem tightK_bound {h k : Nat} (g : Frame h k) (r : Nat) :
    (upperAt g r : Int) - (lowerAt g r : Int) + 10 ≤ 2 * (tightK g r : Int) := by
  unfold tightK
  omega

theorem anchorRange_zero {h k : Nat} (g : Frame h k) :
    AnchorRange (lowerAt g) (upperAt g) (⟨0, 0, Nat.zero_le h, Nat.zero_le k⟩ : Anchor h k) := by
  refine ⟨fun _ _ _ => Nat.zero_le _, fun r hr => ?_⟩
  change r < 0 at hr
  omega

theorem anchorRange_cap {h k : Nat} (g : Frame h k) :
    AnchorRange (lowerAt g) (upperAt g) (⟨h, k, Nat.le_refl h, Nat.le_refl k⟩ : Anchor h k) := by
  refine ⟨fun r hr1 hr2 => ?_, fun r _ => lowerAt_le_h g r⟩
  change k ≤ r at hr1
  omega

theorem anchorRange_old {h k : Nat} (g : Frame h k) (c : Fin 6) (x : Nat)
    (hx : x ≤ g.base.ht c) (hxH : x ≤ h) :
    AnchorRange (lowerAt g) (upperAt g)
      ⟨x, cutN (levelAt g.chain c) x k, hxH, cutN_le _ _ _⟩ := by
  refine ⟨?_, ?_⟩
  · intro r hr1 hr2
    change cutN (levelAt g.chain c) x k ≤ r at hr1
    have hnot : ¬ (g.chain.shape ⟨r, hr2⟩).level c ≤ x := by
      have hiff := stone_gap_prefix g.chain c x ⟨r, hr2⟩
      intro hle
      have hlt : r < cutN (levelAt g.chain c) x k := hiff.mpr hle
      omega
    have hup : x ≤ upperCol g r c := by
      unfold upperCol
      rw [dite_eq_left hr2]
      exact Nat.le_min.mpr ⟨by omega, Nat.le_trans hx (by omega)⟩
    exact Nat.le_trans hup (upperCol_le_upperAt g r c)
  · intro r hr
    change r < cutN (levelAt g.chain c) x k at hr
    have hrk : r < k := Nat.lt_of_lt_of_le hr (cutN_le _ _ _)
    have hle : (g.chain.shape ⟨r, hrk⟩).level c ≤ x :=
      (stone_gap_prefix g.chain c x ⟨r, hrk⟩).mp hr
    have hlo : lowerCol g r c ≤ x := by
      unfold lowerCol
      rw [dite_eq_left hrk, ite_eq_left (Nat.le_trans hle hx)]
      exact hle
    exact Nat.le_trans (lowerAt_le_lowerCol g r c) hlo

theorem anchorRange_round {h k : Nat} (g : Frame h k) (c : Fin 6)
    (hrH : g.base.ht c + g.base.ht c % 2 ≤ h) :
    AnchorRange (lowerAt g) (upperAt g)
      ⟨g.base.ht c + g.base.ht c % 2, cutN (levelAt g.chain c) (g.base.ht c) k,
       hrH, cutN_le _ _ _⟩ := by
  refine ⟨?_, ?_⟩
  · intro r hr1 hr2
    change cutN (levelAt g.chain c) (g.base.ht c) k ≤ r at hr1
    have hnot : ¬ (g.chain.shape ⟨r, hr2⟩).level c ≤ g.base.ht c := by
      have hiff := stone_gap_prefix g.chain c (g.base.ht c) ⟨r, hr2⟩
      intro hle
      have hlt : r < cutN (levelAt g.chain c) (g.base.ht c) k := hiff.mpr hle
      omega
    have hval := (g.chain.shape ⟨r, hr2⟩).valid c
    have heq : (g.chain.shape ⟨r, hr2⟩).level c = g.base.ht c + 2 := by
      rcases hval with h1 | h2
      · exact False.elim (hnot h1)
      · exact h2
    have hup : g.base.ht c + g.base.ht c % 2 ≤ upperCol g r c := by
      unfold upperCol
      rw [dite_eq_left hr2, heq]
      have hmod : g.base.ht c % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    exact Nat.le_trans hup (upperCol_le_upperAt g r c)
  · intro r hr
    change r < cutN (levelAt g.chain c) (g.base.ht c) k at hr
    have hrk : r < k := Nat.lt_of_lt_of_le hr (cutN_le _ _ _)
    have hle : (g.chain.shape ⟨r, hrk⟩).level c ≤ g.base.ht c :=
      (stone_gap_prefix g.chain c (g.base.ht c) ⟨r, hrk⟩).mp hr
    have hlo : lowerCol g r c ≤ g.base.ht c + g.base.ht c % 2 := by
      unfold lowerCol
      rw [dite_eq_left hrk, ite_eq_left hle]
      omega
    exact Nat.le_trans (lowerAt_le_lowerCol g r c) hlo

theorem anchorRange_edge {h k : Nat} (g : Frame h k) (c : Fin 6) (j : Fin k)
    (t : Nat) (ht : t ≤ k)
    (hAct : (g.chain.shape j).level c ≤ g.base.ht c)
    (htRange : t = j.val ∨ t = j.val + 1) :
    AnchorRange (lowerAt g) (upperAt g)
      ⟨gapBase g.chain c j, t,
       Nat.le_trans (Nat.min_le_right _ _) (g.fits c), ht⟩ := by
  have hgb : gapBase g.chain c j = (g.chain.shape j).level c :=
    Nat.min_eq_left hAct
  refine ⟨?_, ?_⟩
  · intro r hr1 hr2
    change t ≤ r at hr1
    have hjr : j.val ≤ r := by rcases htRange with rfl | rfl <;> omega
    have hsort := g.chain.sorted j ⟨r, hr2⟩ hjr c
    have hup : gapBase g.chain c j ≤ upperCol g r c := by
      unfold upperCol
      rw [dite_eq_left hr2, hgb]
      exact Nat.le_min.mpr ⟨hsort, Nat.le_trans hAct (by omega)⟩
    exact Nat.le_trans hup (upperCol_le_upperAt g r c)
  · intro r hr
    change r < t at hr
    have hrk : r < k := Nat.lt_of_lt_of_le hr ht
    have hrj : r ≤ j.val := by rcases htRange with rfl | rfl <;> omega
    have hsort := g.chain.sorted ⟨r, hrk⟩ j hrj c
    have hlo : lowerCol g r c ≤ gapBase g.chain c j := by
      unfold lowerCol
      rw [dite_eq_left hrk, ite_eq_left (Nat.le_trans hsort hAct), hgb]
      exact hsort
    exact Nat.le_trans (lowerAt_le_lowerCol g r c) hlo

-- ============================================================================
-- 4. Guarded Tight Encoding `encoding_tight` & Equivalence + Invariants
-- ============================================================================

noncomputable section

def inkE_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) (r : Loc h k u) :
    F h k u := by
  classical
  exact eitherF
    (anyC (fins (g.base.ht c)) fun i =>
      both (flag (g.base.stoneB c i.val = true))
        (eqF r (oldL g c i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits c)))))
    (anyC (fins k) fun j =>
      if (g.chain.shape j).level c ≤ g.base.ht c then
        both (leF (edgeL g c j j.val (Nat.le_of_lt j.isLt)) r)
          (both (ltF r (edgeL g c j (j.val + 1) j.isLt))
            (eitherF
              (both (oddF r) (flag ((g.chain.shape j).oddBlack c = true)))
              (both (negF (oddF r)) (flag ((g.chain.shape j).evenBlack c = true)))))
      else flag False)

theorem sat_ink_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6)
    (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (inkE_tight g c r) ↔ Sat n y z (inkE g c r) := by
  classical
  simp only [inkE_tight, inkE, sat_either, sat_anyC]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  by_cases hj : (g.chain.shape j).level c ≤ g.base.ht c
  · simp [hj]
  · simp [hj]

def blackE_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) (r : Loc h k u) :=
  both (ltF r (topL g c)) (inkE_tight g c r)

def whiteE_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) (r : Loc h k u) :=
  both (ltF r (topL g c)) (negF (inkE_tight g c r))

def fullE_tight {h k : Nat} {u : Bool} (g : Frame h k) (e : Fin 2) (o : Orient)
    (c : Fin 6) (r : Loc h k u) :=
  eitherF (whiteE_tight g c r)
    (eitherF (upperE g e c r) (both (crossE g c r) (flag (o c = true))))

def candE_tight {h k : Nat} {u : Bool} (g : Frame h k) (e : Fin 2) (o : Orient)
    (c : Fin 6) (r : Loc h k u) :=
  eitherF (blackE_tight g c r)
    (eitherF (lowerE g e c r) (both (crossE g c r) (flag (o c = false))))

def forcedE_tight {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (last : Fin 4) (c : Fin 6)
    (r : Loc h k true) : F h k true :=
  let verticallyForced := anyC (fins 4) fun i =>
    both (flag (a.col i = c))
      (both (leF (topL g c) (byRow a i))
        (eitherF (ltF r (byRow a i))
          (both (flag (i ≠ last))
            (both (leF (roundL g c) (byRow a i)) (leF r (byNext a i))))))
  let crossForced := anyC (fins 4) fun i =>
    let d := a.col i
    both (flag (d = c ∨ d = M.partner c))
      (eitherF (ltF (topL g d) (byRow a i))
        (both (eqF (byRow a i) (topL g d))
          (both (flag (g.base.ht d % 2 = 1)) (flag (i ≠ last)))))
  eitherF (whiteE_tight g c r)
    (eitherF (both (upperE g e c r) verticallyForced)
      (both (crossE g c r) (both (flag (o c = true)) crossForced)))

def candAll_tight {h k : Nat} (g : Frame h k) (e : Fin 2) (o : Orient) (a : Line) :
    F h k false :=
  allC (fins 4) fun i => candE_tight g e o (a.col i) (byRow a i)

def preE_tight {h k : Nat} (g : Frame h k) (e : Fin 2) (o : Orient)
    (a : Line) (m : Mask) :=
  both (maskE g a m) (candAll_tight g e o a)

def fullS_tight {h k : Nat} (g : Frame h k) (e : Fin 2) (o : Orient) :
    ValidSentence5 h k :=
  natS (flag True) (witnessE (fullE_tight g e o))

def emptyS_tight {h k : Nat} (g : Frame h k) (e : Fin 2) (o : Orient)
    (a : Line) (m : Mask) : ValidSentence5 h k :=
  natS (preE_tight g e o a m) (flag (∃ i, m i = true))

def forceS_tight {h k : Nat} (g : Frame h k) (M : CrossPairing g.base) (e : Fin 2)
    (o : Orient) (a : Line) (m : Mask) (last : Fin 4) : ValidSentence5 h k :=
  natS (both (preE_tight g e o a m) (gravityE g a last))
    (witnessE (forcedE_tight g M e o a last))

def orientPack_tight {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) : List (ValidSentence5 h k) :=
  fullS_tight g e o :: gather lines fun a =>
    gather (tables bits 4) fun m =>
      emptyS_tight g e o a m :: gather (fins 4) fun last => [forceS_tight g M e o a m last]

def encoding_tight {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) : List (ValidSentence5 h k) := by
  classical
  exact gather (tables bits 6) fun o =>
    if ValidOrient g.base M o then orientPack_tight g M e o else []

private theorem sat_black_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6)
    (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (blackE_tight g c r) ↔ Sat n y z (blackE g c r) := by
  simp only [blackE_tight, blackE, sat_both, sat_ink_tight]

private theorem sat_white_tight {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6)
    (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (whiteE_tight g c r) ↔ Sat n y z (whiteE g c r) := by
  simp only [whiteE_tight, whiteE, sat_both, sat_neg, sat_ink_tight]

private theorem sat_full_tight {h k : Nat} {u : Bool} (g : Frame h k) (e : Fin 2)
    (o : Orient) (c : Fin 6) (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (fullE_tight g e o c r) ↔ Sat n y z (fullE g e o c r) := by
  simp only [fullE_tight, fullE, sat_either, sat_white_tight]

private theorem sat_cand_tight {h k : Nat} {u : Bool} (g : Frame h k) (e : Fin 2)
    (o : Orient) (c : Fin 6) (r : Loc h k u) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (candE_tight g e o c r) ↔ Sat n y z (candE g e o c r) := by
  simp only [candE_tight, candE, sat_either, sat_black_tight]

private theorem sat_forced_tight {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (last : Fin 4) (c : Fin 6)
    (r : Loc h k true) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (forcedE_tight g M e o a last c r) ↔
      Sat n y z (forcedE g M e o a last c r) := by
  simp only [forcedE_tight, forcedE, sat_either, sat_white_tight]

private theorem sat_candAll_tight {h k : Nat} (g : Frame h k) (e : Fin 2)
    (o : Orient) (a : Line) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (candAll_tight g e o a) ↔ Sat n y z (candAll g e o a) := by
  simp only [candAll_tight, candAll, sat_allC, sat_cand_tight]

private theorem sat_pre_tight {h k : Nat} (g : Frame h k) (e : Fin 2)
    (o : Orient) (a : Line) (m : Mask) (n : Nat → Nat) (y z : Nat) :
    Sat n y z (preE_tight g e o a m) ↔ Sat n y z (preE g e o a m) := by
  simp only [preE_tight, preE, sat_both, sat_candAll_tight]

private theorem fullS_tight_holds {h k : Nat} (g : Frame h k) (e : Fin 2)
    (o : Orient) (n : Nat → Nat) :
    (fullS_tight g e o).Holds n ↔ (fullS g e o).Holds n := by
  simp only [fullS_tight, fullS, natS_ok, witnessE, sat_anyC, sat_allC, sat_full_tight]

private theorem emptyS_tight_holds {h k : Nat} (g : Frame h k) (e : Fin 2)
    (o : Orient) (a : Line) (m : Mask) (n : Nat → Nat) :
    (emptyS_tight g e o a m).Holds n ↔ (emptyS g e o a m).Holds n := by
  simp only [emptyS_tight, emptyS, natS_ok, sat_pre_tight]

private theorem forceS_tight_holds {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (a : Line) (m : Mask) (last : Fin 4) (n : Nat → Nat) :
    (forceS_tight g M e o a m last).Holds n ↔ (forceS g M e o a m last).Holds n := by
  simp only [forceS_tight, forceS, natS_ok, witnessE, sat_both, sat_pre_tight,
    sat_anyC, sat_allC, sat_forced_tight]

theorem pairleaf_encoding_tight_iff {h k : Nat} (g : Frame h k)
    (M : CrossPairing g.base) (e : Fin 2) (n : Nat → Nat) :
    PairLeafProp (ceiling h k n e.val) (g.board n) (g.matching n M) ↔
      Runs (encoding_tight g M e) n := by
  classical
  rw [pairleaf_encoding_iff g M e n]
  have runs_gather' : ∀ {α : Type} (c : Cover α) (f : α → List (ValidSentence5 h k)),
      Runs (gather c f) n ↔ ∀ a, Runs (f a) n := by
    intro α c f
    constructor
    · intro hh a s hs; exact hh s (List.mem_flatMap.mpr ⟨a, c.mem a, hs⟩)
    · intro hh s hs; obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hs; exact hh a s ha
  have runs_cons' : ∀ (s : ValidSentence5 h k) (xs : List (ValidSentence5 h k)),
      Runs (s :: xs) n ↔ s.Holds n ∧ Runs xs n := by
    intro s xs
    constructor
    · intro hh; exact ⟨hh s (List.mem_cons.mpr (Or.inl rfl)),
        fun t ht => hh t (List.mem_cons.mpr (Or.inr ht))⟩
    · rintro ⟨hs, hx⟩ t ht
      rcases List.mem_cons.mp ht with rfl | hr
      · exact hs
      · exact hx t hr
  have runs_nil' : Runs ([] : List (ValidSentence5 h k)) n ↔ True := by simp [Runs]
  have hPack : ∀ o, Runs (orientPack_tight g M e o) n ↔ Runs (orientPack g M e o) n := by
    intro o
    simp only [orientPack_tight, orientPack, runs_cons', runs_gather', runs_nil', and_true,
      fullS_tight_holds, emptyS_tight_holds, forceS_tight_holds]
  simp only [encoding, encoding_tight, runs_gather']
  apply forall_congr'
  intro o
  by_cases ho : ValidOrient g.base M o
  · simp only [ho, ↓reduceIte]
    exact (hPack o).symm
  · simp [ho, Runs]

-- Helpers for proving `ExprDNFProp` on `F h k u` combinators

private theorem edp_flag {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    (Q : Prop) : ExprDNFProp P pos (flag Q : F h k u).raw := by
  classical
  by_cases hq : Q <;> simp [flag, hq, ExprDNFProp]

private theorem edp_both {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    {p q : F h k u} (hp : ExprDNFProp P pos p.raw) (hq : ExprDNFProp P pos q.raw) :
    ExprDNFProp P pos (both p q).raw := ⟨hp, hq⟩

private theorem edp_either {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    {p q : F h k u} (hp : ExprDNFProp P pos p.raw) (hq : ExprDNFProp P pos q.raw) :
    ExprDNFProp P pos (eitherF p q).raw := ⟨hp, hq⟩

private theorem edp_neg {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    {p : F h k u} (hp : ExprDNFProp P (!pos) p.raw) :
    ExprDNFProp P pos (negF p).raw := hp

private theorem edp_imp {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    {p q : F h k u} (hp : ExprDNFProp P (!pos) p.raw) (hq : ExprDNFProp P pos q.raw) :
    ExprDNFProp P pos (impF p q).raw := ⟨hp, hq⟩

private theorem edp_equiv {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop} {pos : Bool}
    {p q : F h k u} (hp1 : ExprDNFProp P (!pos) p.raw) (hp2 : ExprDNFProp P pos p.raw)
    (hq1 : ExprDNFProp P (!pos) q.raw) (hq2 : ExprDNFProp P pos q.raw) :
    ExprDNFProp P pos (equivF p q).raw :=
  edp_both (edp_imp hp1 hq2) (edp_imp hq1 hp2)

private theorem edp_anyList {α : Type} {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop}
    {pos : Bool} (f : α → F h k u) (xs : List α)
    (hf : ∀ x ∈ xs, ExprDNFProp P pos (f x).raw) :
    ExprDNFProp P pos (anyList f xs).raw := by
  induction xs with
  | nil => exact edp_flag False
  | cons a rest ih =>
    exact edp_either (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))

private theorem edp_anyC {α : Type} {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop}
    {pos : Bool} (s : Cover α) (f : α → F h k u)
    (hf : ∀ x, ExprDNFProp P pos (f x).raw) :
    ExprDNFProp P pos (anyC s f).raw :=
  edp_anyList f s.xs (fun x _ => hf x)

private theorem edp_allC {α : Type} {h k : Nat} {u : Bool} {P : DiffAtom h k → Prop}
    {pos : Bool} (s : Cover α) (f : α → F h k u)
    (hf : ∀ x, ExprDNFProp P pos (f x).raw) :
    ExprDNFProp P pos (allC s f).raw :=
  edp_neg (edp_anyC s (fun x => negF (f x)) (fun x => by
    simp only [negF, ExprDNFProp, Bool.not_not]; exact hf x))

-- Proof that `encoding_tight` satisfies `AtomAnchors (lowerAt g) (upperAt g)`

private theorem edp_anchors_leF {h k : Nat} {u : Bool} {lo hi : Nat → Nat}
    {pos : Bool} {a b : Loc h k u}
    (ha : TermAnchors lo hi a.t) (hb : TermAnchors lo hi b.t) :
    ExprDNFProp (AtomAnchors lo hi) pos (leF a b).raw := by
  cases pos <;> simp only [leF, ExprDNFProp, negAtom, AtomAnchors, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hb, ha⟩
  · exact ⟨ha, hb⟩

private theorem edp_anchors_ltF {h k : Nat} {u : Bool} {lo hi : Nat → Nat}
    {pos : Bool} {a b : Loc h k u}
    (ha : TermAnchors lo hi a.t) (hb : TermAnchors lo hi b.t) :
    ExprDNFProp (AtomAnchors lo hi) pos (ltF a b).raw :=
  edp_neg (edp_anchors_leF hb ha)

private theorem edp_anchors_eqF {h k : Nat} {u : Bool} {lo hi : Nat → Nat}
    {pos : Bool} {a b : Loc h k u}
    (ha : TermAnchors lo hi a.t) (hb : TermAnchors lo hi b.t) :
    ExprDNFProp (AtomAnchors lo hi) pos (eqF a b).raw :=
  edp_both (edp_anchors_leF ha hb) (edp_anchors_leF hb ha)

private theorem edp_anchors_oddF {h k : Nat} {u : Bool} {lo hi : Nat → Nat}
    {pos : Bool} {a : Loc h k u} (ha : TermAnchors lo hi a.t) :
    ExprDNFProp (AtomAnchors lo hi) pos (oddF a).raw := by
  cases pos <;> simp only [oddF, ExprDNFProp, negAtom, AtomAnchors, Bool.false_eq_true, ↓reduceIte] <;>
    exact ha

private theorem termAnchors_ink_r {h k : Nat} {u : Bool} (g : Frame h k)
    (c : Fin 6) (r : Loc h k u) (hr : TermAnchors (lowerAt g) (upperAt g) r.t)
    (pos : Bool) :
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (inkE_tight g c r).raw := by
  classical
  refine edp_either ?_ ?_
  · refine edp_anyC _ _ fun i => edp_both (edp_flag _) ?_
    exact edp_anchors_eqF hr (anchorRange_old g c i.val (Nat.le_of_lt i.isLt)
      (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits c)))
  · refine edp_anyC _ _ fun j => ?_
    split
    · rename_i hAct
      refine edp_both (edp_anchors_leF (anchorRange_edge g c j j.val (Nat.le_of_lt j.isLt) hAct (Or.inl rfl)) hr)
        (edp_both (edp_anchors_ltF hr (anchorRange_edge g c j (j.val + 1) j.isLt hAct (Or.inr rfl)))
          (edp_either (edp_both (edp_anchors_oddF hr) (edp_flag _))
            (edp_both (edp_neg (edp_anchors_oddF hr)) (edp_flag _))))
    · exact edp_flag False

private theorem termAnchors_black_white {h k : Nat} {u : Bool} (g : Frame h k)
    (c : Fin 6) (r : Loc h k u) (hr : TermAnchors (lowerAt g) (upperAt g) r.t)
    (pos : Bool) :
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (blackE_tight g c r).raw ∧
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (whiteE_tight g c r).raw := by
  have htop : TermAnchors (lowerAt g) (upperAt g) (topL g c : Loc h k u).t :=
    anchorRange_old g c (g.base.ht c) (Nat.le_refl _) (g.fits c)
  refine ⟨edp_both (edp_anchors_ltF hr htop) (termAnchors_ink_r g c r hr pos),
          edp_both (edp_anchors_ltF hr htop) (edp_neg (termAnchors_ink_r g c r hr (!pos)))⟩

private theorem termAnchors_ulc {h k : Nat} {u : Bool} (g : Frame h k) (e : Fin 2)
    (c : Fin 6) (r : Loc h k u) (hr : TermAnchors (lowerAt g) (upperAt g) r.t)
    (pos : Bool) :
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (upperE g e c r).raw ∧
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (lowerE g e c r).raw ∧
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) pos (crossE g c r).raw := by
  have hround : TermAnchors (lowerAt g) (upperAt g) (roundL g c : Loc h k u).t :=
    anchorRange_round g c (by have := g.fits c; have := g.even; omega)
  have hcap : TermAnchors (lowerAt g) (upperAt g) (capL h k e : Loc h k u).t :=
    anchorRange_cap g
  have htop : TermAnchors (lowerAt g) (upperAt g) (topL g c : Loc h k u).t :=
    anchorRange_old g c (g.base.ht c) (Nat.le_refl _) (g.fits c)
  refine ⟨edp_both (edp_anchors_leF hround hr) (edp_both (edp_anchors_ltF hr hcap) (edp_anchors_oddF hr)),
          edp_both (edp_anchors_leF hround hr) (edp_both (edp_anchors_ltF hr hcap) (edp_neg (edp_anchors_oddF hr))),
          edp_both (edp_flag _) (edp_anchors_eqF hr htop)⟩

-- Proof that every `s ∈ encoding_tight g M e` satisfies `AtomPhi` (on `s.phi`),
-- `AtomPsi` (on `s.psi`), and `AtomAnchors (lowerAt g) (upperAt g)` (on both).

private def PhiRowLoc {h k : Nat} {u : Bool} (l : Loc h k u) : Prop :=
  l.t = .varY ∧ l.d ≤ 3

private theorem phiRowLoc_byRow {h k : Nat} {u : Bool} (a : Line) (i : Fin 4) :
    PhiRowLoc (byRow a i : Loc h k u) :=
  ⟨rfl, dy_le a i⟩

private def AnchorZeroLoc {h k : Nat} {u : Bool} (l : Loc h k u) : Prop :=
  IsAnchor l.t ∧ l.d = 0

private theorem az_old {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) (x : Nat)
    (hx : x ≤ h) : AnchorZeroLoc (oldL g c x hx : Loc h k u) := ⟨trivial, rfl⟩

private theorem az_top {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) :
    AnchorZeroLoc (topL g c : Loc h k u) := ⟨trivial, rfl⟩

private theorem az_round {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) :
    AnchorZeroLoc (roundL g c : Loc h k u) := ⟨trivial, rfl⟩

private theorem az_edge {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6) (j : Fin k)
    (t : Nat) (ht : t ≤ k) : AnchorZeroLoc (edgeL g c j t ht : Loc h k u) := ⟨trivial, rfl⟩

private theorem edp_phi_le_az_row {h k : Nat} {u : Bool} {a b : Loc h k u}
    (ha : AnchorZeroLoc a) (hb : PhiRowLoc b) :
    ExprDNFProp AtomPhi true (leF a b).raw ∧
    ExprDNFProp AtomPhi true (ltF b a).raw := by
  rcases ha with ⟨haA, haD⟩
  rcases hb with ⟨hbT, hbD⟩
  cases haT : a.t with
  | varY | varZ => simp [IsAnchor, haT] at haA
  | anchor α =>
    refine ⟨?_, ?_⟩
    · simp only [leF, ExprDNFProp, hbT, haT, AtomPhi, ↓reduceIte]; omega
    · simp only [ltF, negF, leF, ExprDNFProp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        negAtom, hbT, haT, AtomPhi]
      omega

private theorem edp_phi_le_row_az {h k : Nat} {u : Bool} {a b : Loc h k u}
    (ha : PhiRowLoc a) (hb : AnchorZeroLoc b) :
    ExprDNFProp AtomPhi true (leF a b).raw ∧
    ExprDNFProp AtomPhi false (leF b a).raw := by
  rcases ha with ⟨haT, haD⟩
  rcases hb with ⟨hbA, hbD⟩
  cases hbT : b.t with
  | varY | varZ => simp [IsAnchor, hbT] at hbA
  | anchor β =>
    refine ⟨?_, ?_⟩
    · simp only [leF, ExprDNFProp, haT, hbT, AtomPhi, ↓reduceIte]; omega
    · simp only [leF, ExprDNFProp, Bool.false_eq_true, ↓reduceIte, negAtom, haT, hbT, AtomPhi]
      omega

private theorem edp_phi_lt_row_cap {h k : Nat} {u : Bool} (e : Fin 2) {r : Loc h k u}
    (hr : PhiRowLoc r) :
    ExprDNFProp AtomPhi true (ltF r (capL h k e)).raw := by
  rcases hr with ⟨hrT, hrD⟩
  simp only [ltF, negF, leF, capL, aLoc, ExprDNFProp, negAtom, AtomPhi, hrT, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  omega

private theorem edp_phi_odd_row {h k : Nat} {u : Bool} {r : Loc h k u} (hr : PhiRowLoc r)
    (pos : Bool) : ExprDNFProp AtomPhi pos (oddF r).raw := by
  cases pos <;> simp only [oddF, ExprDNFProp, negAtom, AtomPhi, hr.1, Bool.false_eq_true, ↓reduceIte] <;>
    intro h0 <;> cases h0

private theorem edp_phi_ink {h k : Nat} {u : Bool} (g : Frame h k) (c : Fin 6)
    (r : Loc h k u) (hr : PhiRowLoc r) :
    ExprDNFProp AtomPhi true (inkE_tight g c r).raw := by
  classical
  refine edp_either ?_ ?_
  · refine edp_anyC _ _ fun i => edp_both (edp_flag _) ?_
    have ho : AnchorZeroLoc (oldL g c i.val (Nat.le_trans (Nat.le_of_lt i.isLt) (g.fits c)) : Loc h k u) :=
      az_old g c i.val _
    exact edp_both (edp_phi_le_row_az hr ho).1 (edp_phi_le_az_row ho hr).1
  · refine edp_anyC _ _ fun j => ?_
    split
    · refine edp_both (edp_phi_le_az_row (az_edge g c j j.val (Nat.le_of_lt j.isLt)) hr).1
        (edp_both (edp_phi_le_az_row (az_edge g c j (j.val + 1) j.isLt) hr).2
          (edp_either (edp_both (edp_phi_odd_row hr true) (edp_flag _))
            (edp_both (edp_neg (edp_phi_odd_row hr false)) (edp_flag _))))
    · exact edp_flag False

private theorem edp_phi_pre {h k : Nat} (g : Frame h k) (e : Fin 2) (o : Orient)
    (a : Line) (m : Mask) :
    ExprDNFProp AtomPhi true (preE_tight g e o a m).raw := by
  refine edp_both ?_ ?_
  · refine edp_allC _ _ fun i => ?_
    have hTop : AnchorZeroLoc (topL g (a.col i) : Loc h k false) := az_top g (a.col i)
    have hRow : PhiRowLoc (byRow a i : Loc h k false) := phiRowLoc_byRow a i
    exact edp_equiv (edp_flag _) (edp_flag _) (edp_phi_le_row_az hRow hTop).2 (edp_phi_le_az_row hTop hRow).1
  · refine edp_allC _ _ fun i => ?_
    let r := (byRow a i : Loc h k false)
    have hr := phiRowLoc_byRow (h := h) (k := k) (u := false) a i
    have hTop : AnchorZeroLoc (topL g (a.col i) : Loc h k false) := az_top g (a.col i)
    have hBlack : ExprDNFProp AtomPhi true (blackE_tight g (a.col i) r).raw :=
      edp_both (edp_phi_le_az_row hTop hr).2 (edp_phi_ink g (a.col i) r hr)
    have hLower : ExprDNFProp AtomPhi true (lowerE g e (a.col i) r).raw :=
      edp_both (edp_phi_le_az_row (az_round g (a.col i)) hr).1
        (edp_both (edp_phi_lt_row_cap e hr) (edp_neg (edp_phi_odd_row hr false)))
    have hCross : ExprDNFProp AtomPhi true (crossE g (a.col i) r).raw :=
      edp_both (edp_flag _) (edp_both (edp_phi_le_row_az hr hTop).1 (edp_phi_le_az_row hTop hr).1)
    exact edp_either hBlack (edp_either hLower (edp_both hCross (edp_flag _)))

private theorem edp_phi_gravity {h k : Nat} (g : Frame h k) (a : Line) (last : Fin 4) :
    ExprDNFProp AtomPhi true (gravityE g a last).raw := by
  refine edp_both (edp_phi_le_az_row (az_top g (a.col last)) (phiRowLoc_byRow a last)).1 ?_
  refine edp_allC _ _ fun i => ?_
  refine edp_imp (edp_phi_le_row_az (phiRowLoc_byRow a i) (az_top g (a.col i))).2 ?_
  refine edp_imp (edp_flag _) ?_
  simp only [leF, byRow, yLoc, ExprDNFProp, AtomPhi]
  trivial

private theorem edp_phi_nonneg_varY {h k : Nat} :
    ExprDNFProp (AtomPhi (h := h) (k := k)) true (nonnegE .varY) := by
  change AtomPhi (.diff (.anchor (⟨0, 0, Nat.zero_le h, Nat.zero_le k⟩ : Anchor h k)) .varY 0)
  simp [AtomPhi]

-- Psi invariants (`AtomPsi`)

private theorem edp_psi_white_wz {h k : Nat} (g : Frame h k) (c : Fin 6) (a : Line)
    (i : Fin 4) :
    ExprDNFProp AtomPsi true (whiteE_tight g c (wzRow a i)).raw := by
  classical
  have hd : a.dy i ≤ 3 := dy_le a i
  have hLtTop : ExprDNFProp AtomPsi true (ltF (wzRow a i) (topL g c)).raw := by
    simp only [ltF, negF, leF, topL, oldL, aLoc, wzRow, zLoc, ExprDNFProp,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, negAtom, AtomPsi]
    omega
  refine edp_both hLtTop (edp_neg ?_)
  change ExprDNFProp AtomPsi false (inkE_tight g c (wzRow a i)).raw
  refine edp_either ?_ ?_
  · refine edp_anyC _ _ fun idx => edp_both (edp_flag _) ?_
    refine edp_both ?_ ?_
    · simp only [leF, oldL, aLoc, wzRow, zLoc, ExprDNFProp, Bool.false_eq_true, ↓reduceIte,
        negAtom, AtomPsi]
      omega
    · simp only [leF, oldL, aLoc, wzRow, zLoc, ExprDNFProp, Bool.false_eq_true, ↓reduceIte,
        negAtom, AtomPsi]
      omega
  · refine edp_anyC _ _ fun j => ?_
    split
    · refine edp_both ?_ (edp_both ?_ (edp_either (edp_both ?_ (edp_flag _))
        (edp_both (edp_neg ?_) (edp_flag _))))
      · simp only [leF, edgeL, aLoc, wzRow, zLoc, ExprDNFProp, Bool.false_eq_true, ↓reduceIte,
          negAtom, AtomPsi]
        omega
      · simp only [ltF, negF, leF, edgeL, aLoc, wzRow, zLoc, ExprDNFProp,
          Bool.not_false, ↓reduceIte, AtomPsi]
        omega
      · simp [oddF, ExprDNFProp, negAtom, AtomPsi]
      · simp [oddF, ExprDNFProp, AtomPsi]
    · exact edp_flag False

private theorem edp_psi_upper_wz {h k : Nat} (g : Frame h k) (e : Fin 2) (c : Fin 6)
    (a : Line) (i : Fin 4) :
    ExprDNFProp AtomPsi true (upperE g e c (wzRow a i)).raw := by
  have hd : a.dy i ≤ 3 := dy_le a i
  refine edp_both ?_ (edp_both ?_ (by simp [oddF, ExprDNFProp, AtomPsi]))
  · simp only [leF, roundL, aLoc, wzRow, zLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
  · simp only [ltF, negF, leF, capL, aLoc, wzRow, zLoc, ExprDNFProp,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, negAtom, AtomPsi]
    omega

private theorem edp_psi_cross_wz {h k : Nat} (g : Frame h k) (c : Fin 6) (a : Line)
    (i : Fin 4) :
    ExprDNFProp AtomPsi true (crossE g c (wzRow a i)).raw := by
  have hd : a.dy i ≤ 3 := dy_le a i
  refine edp_both (edp_flag _) (edp_both ?_ ?_)
  · simp only [leF, topL, oldL, aLoc, wzRow, zLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
  · simp only [leF, topL, oldL, aLoc, wzRow, zLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega

private theorem edp_psi_forced_wz {h k : Nat} (g : Frame h k) (M : CrossPairing g.base)
    (e : Fin 2) (o : Orient) (lin : Line) (last : Fin 4) (c : Fin 6)
    (a : Line) (i : Fin 4) :
    ExprDNFProp AtomPsi true (forcedE_tight g M e o lin last c (wzRow a i)).raw := by
  have hda : a.dy i ≤ 3 := dy_le a i
  refine edp_either (edp_psi_white_wz g c a i) (edp_either ?_ ?_)
  · refine edp_both (edp_psi_upper_wz g e c a i) ?_
    refine edp_anyC _ _ fun idx => ?_
    have hdl : lin.dy idx ≤ 3 := dy_le lin idx
    refine edp_both (edp_flag _) (edp_both ?_ (edp_either ?_ (edp_both (edp_flag _) (edp_both ?_ ?_))))
    · simp only [leF, topL, oldL, aLoc, byRow, yLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
    · simp only [ltF, negF, leF, wzRow, zLoc, byRow, yLoc, ExprDNFProp,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, negAtom, AtomPsi]
      omega
    · simp only [leF, roundL, aLoc, byRow, yLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
    · simp only [leF, wzRow, zLoc, byNext, yLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
  · refine edp_both (edp_psi_cross_wz g c a i) (edp_both (edp_flag _) ?_)
    refine edp_anyC _ _ fun idx => ?_
    have hdl : lin.dy idx ≤ 3 := dy_le lin idx
    refine edp_both (edp_flag _) (edp_either ?_ (edp_both ?_ (edp_both (edp_flag _) (edp_flag _))))
    · simp only [ltF, negF, leF, topL, oldL, aLoc, byRow, yLoc, ExprDNFProp,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, negAtom, AtomPsi]
      omega
    · refine edp_both ?_ ?_
      · simp only [leF, topL, oldL, aLoc, byRow, yLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega
      · simp only [leF, topL, oldL, aLoc, byRow, yLoc, ExprDNFProp, ↓reduceIte, AtomPsi]; omega

private theorem edp_psi_nonneg_varZ {h k : Nat} :
    ExprDNFProp (AtomPsi (h := h) (k := k)) true (nonnegE .varZ) := by
  change AtomPsi (.diff (.anchor (⟨0, 0, Nat.zero_le h, Nat.zero_le k⟩ : Anchor h k)) .varZ 0)
  simp [AtomPsi]

private theorem mem_orientPack_tight_good {h k : Nat} (g : Frame h k)
    (M : CrossPairing g.base) (e : Fin 2) (o : Orient)
    {s : ValidSentence5 h k} (hs : s ∈ orientPack_tight g M e o) :
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true s.phi ∧
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true s.psi ∧
    ExprDNFProp AtomPhi true s.phi ∧
    ExprDNFProp AtomPsi true s.psi := by
  have anch_nat : ∀ {p : F h k false} {q : F h k true},
      ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true p.raw →
      ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true q.raw →
      ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true (natS p q).phi ∧
      ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true (natS p q).psi := by
    intro p q hp hq
    exact ⟨⟨⟨anchorRange_zero g, trivial⟩, hp⟩, ⟨⟨anchorRange_zero g, trivial⟩, hq⟩⟩
  have anch_pre : ∀ a m,
      ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true (preE_tight g e o a m).raw := by
    intro a m
    refine edp_both ?_ ?_
    · refine edp_allC _ _ fun i => ?_
      have htop : TermAnchors (lowerAt g) (upperAt g) (topL g (a.col i) : Loc h k false).t :=
        anchorRange_old g (a.col i) (g.base.ht (a.col i)) (Nat.le_refl _) (g.fits _)
      have hrow : TermAnchors (lowerAt g) (upperAt g) (byRow a i : Loc h k false).t := trivial
      exact edp_equiv (edp_flag _) (edp_flag _) (edp_anchors_leF htop hrow) (edp_anchors_leF htop hrow)
    · refine edp_allC _ _ fun i => ?_
      have hrow : TermAnchors (lowerAt g) (upperAt g) (byRow a i : Loc h k false).t := trivial
      have hbw := termAnchors_black_white g (a.col i) (byRow a i : Loc h k false) hrow true
      have hulc := termAnchors_ulc g e (a.col i) (byRow a i : Loc h k false) hrow true
      exact edp_either hbw.1 (edp_either hulc.2.1 (edp_both hulc.2.2 (edp_flag _)))
  simp only [orientPack_tight, gather, List.mem_cons, List.mem_flatMap] at hs
  rcases hs with rfl | ⟨a, _, m, _, hmem⟩
  · -- fullS_tight
    have hFullAnch : ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true
        (witnessE (fullE_tight g e o)).raw := by
      refine edp_anyC _ _ fun lin => edp_allC _ _ fun i => ?_
      have hbw := termAnchors_black_white g (lin.col i) (wzRow lin i) trivial true
      have hulc := termAnchors_ulc g e (lin.col i) (wzRow lin i) trivial true
      exact edp_either hbw.2 (edp_either hulc.1 (edp_both hulc.2.2 (edp_flag _)))
    have ha := anch_nat (edp_flag True) hFullAnch
    refine ⟨ha.1, ha.2, ⟨edp_phi_nonneg_varY, edp_flag _⟩, ⟨edp_psi_nonneg_varZ, ?_⟩⟩
    refine edp_anyC _ _ fun lin => edp_allC _ _ fun i => ?_
    exact edp_either (edp_psi_white_wz g (lin.col i) lin i)
      (edp_either (edp_psi_upper_wz g e (lin.col i) lin i)
        (edp_both (edp_psi_cross_wz g (lin.col i) lin i) (edp_flag _)))
  · rcases hmem with rfl | ⟨last, _, hsForce⟩
    · -- emptyS_tight
      have ha := anch_nat (anch_pre a m) (edp_flag (∃ i, m i = true))
      exact ⟨ha.1, ha.2, ⟨edp_phi_nonneg_varY, edp_phi_pre g e o a m⟩, ⟨edp_psi_nonneg_varZ, edp_flag _⟩⟩
    · -- forceS_tight
      have hForceEq : s = forceS_tight g M e o a m last := by
        rcases hsForce with rfl | hNil
        · rfl
        · cases hNil
      subst hForceEq
      have hGravAnch : ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true (gravityE g a last).raw := by
        have htopLast : TermAnchors (lowerAt g) (upperAt g) (topL g (a.col last) : Loc h k false).t :=
          anchorRange_old g (a.col last) (g.base.ht _) (Nat.le_refl _) (g.fits _)
        refine edp_both (edp_anchors_leF htopLast trivial) ?_
        refine edp_allC _ _ fun i => edp_imp
          (edp_anchors_leF (anchorRange_old g (a.col i) (g.base.ht _) (Nat.le_refl _) (g.fits _)) trivial)
          (edp_imp (edp_flag _) (edp_anchors_leF trivial trivial))
      have hForcAnch : ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true
          (witnessE (forcedE_tight g M e o a last)).raw := by
        refine edp_anyC _ _ fun lin => edp_allC _ _ fun idx => ?_
        have hbw := termAnchors_black_white g (lin.col idx) (wzRow lin idx) trivial true
        have hulc := termAnchors_ulc g e (lin.col idx) (wzRow lin idx) trivial true
        refine edp_either hbw.2 (edp_either (edp_both hulc.1 ?_) (edp_both hulc.2.2 (edp_both (edp_flag _) ?_)))
        · refine edp_anyC _ _ fun i => edp_both (edp_flag _) (edp_both
            (edp_anchors_leF (anchorRange_old g (lin.col idx) (g.base.ht _) (Nat.le_refl _) (g.fits _)) trivial)
            (edp_either (edp_anchors_ltF trivial trivial)
              (edp_both (edp_flag _) (edp_both
                (edp_anchors_leF (anchorRange_round g (lin.col idx)
                  (by have := g.fits (lin.col idx); have := g.even; omega)) trivial)
                (edp_anchors_leF trivial trivial)))))
        · refine edp_anyC _ _ fun i => edp_both (edp_flag _) (edp_either
            (edp_anchors_ltF (anchorRange_old g (a.col i) (g.base.ht _) (Nat.le_refl _) (g.fits _)) trivial)
            (edp_both (edp_anchors_eqF trivial
                (anchorRange_old g (a.col i) (g.base.ht _) (Nat.le_refl _) (g.fits _)))
              (edp_both (edp_flag _) (edp_flag _))))
      have ha := anch_nat (edp_both (anch_pre a m) hGravAnch) hForcAnch
      refine ⟨ha.1, ha.2, ⟨edp_phi_nonneg_varY, edp_both (edp_phi_pre g e o a m) (edp_phi_gravity g a last)⟩,
              ⟨edp_psi_nonneg_varZ, edp_anyC _ _ fun lin => edp_allC _ _ fun idx =>
                edp_psi_forced_wz g M e o a last (lin.col idx) lin idx⟩⟩

private theorem mem_encoding_tight_good {h k : Nat} (g : Frame h k)
    (M : CrossPairing g.base) (e : Fin 2) {s : ValidSentence5 h k}
    (hs : s ∈ encoding_tight g M e) :
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true s.phi ∧
    ExprDNFProp (AtomAnchors (lowerAt g) (upperAt g)) true s.psi ∧
    ExprDNFProp AtomPhi true s.phi ∧
    ExprDNFProp AtomPsi true s.psi := by
  classical
  simp only [encoding_tight, gather, List.mem_flatMap] at hs
  rcases hs with ⟨o, _, hmem⟩
  by_cases ho : ValidOrient g.base M o
  · rw [ite_eq_left ho] at hmem
    exact mem_orientPack_tight_good g M e o hmem
  · rw [ite_eq_right ho] at hmem
    cases hmem

-- ============================================================================
-- 5. Top-Level Soundness Theorems for Per-Coordinate `tightK`
-- ============================================================================

theorem pool_tight_iff {h k : Nat} (g : Frame h k) (pool : List (CrossPairing g.base))
    (n : Nat → Nat) (e : Fin 2) :
    InPool g pool n e.val ↔ InPool g pool (clipVecPer (tightK g) n) e.val := by
  apply exists_matching_clipping_iff
  intro M _
  rw [pairleaf_encoding_tight_iff g M e n, pairleaf_encoding_tight_iff g M e (clipVecPer (tightK g) n)]
  constructor <;> intro hRuns s hs
  · have hg := mem_encoding_tight_good g M e hs
    exact (clipping_forall_exists_per_iff n s.phi s.psi hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      (fun r _ => tightK_bound g r)).mp (hRuns s hs)
  · have hg := mem_encoding_tight_good g M e hs
    exact (clipping_forall_exists_per_iff n s.phi s.psi hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      (fun r _ => tightK_bound g r)).mpr (hRuns s hs)

def BoxPer {h k : Nat} (g : Frame h k) (K : Nat → Nat) : Prop :=
  ∀ (v : Fin k → Nat), (∀ i : Fin k, v i ≤ K i.val) → ∀ (e : Fin 2), Possible g (pad v) e.val

private theorem cone_of_clip_per {h k : Nat} (g : Frame h k) (K : Nat → Nat)
    (hc : ∀ (n : Nat → Nat) (e : Fin 2),
      InPool g (matchings g.base) n e.val ↔
      InPool g (matchings g.base) (clipVecPer K n) e.val)
    (box : BoxPer g K) (v : Fin k → Nat) (air : Nat) :
    Possible g (pad v) air := by
  let w : Fin k → Nat := fun i => min (v i) (K i.val)
  have hw : ∀ i : Fin k, w i ≤ K i.val := fun i => Nat.min_le_right _ _
  have hv : clipVecPer K (pad v) = pad w := by
    funext i
    by_cases hi : i < k <;> simp [clipVecPer, pad, hi, w]
  have seed (e : Fin 2) : Possible g (pad v) e.val := by
    apply (possible_pool g (pad v) e.val).mpr
    apply (hc (pad v) e).mpr
    rw [hv]
    exact (possible_pool g _ e.val).mp (box w hw e)
  cases air with
  | zero => exact seed 0
  | succ d =>
    obtain ⟨M, hM⟩ := seed 1
    refine ⟨M, ?_⟩
    induction d with
    | zero => exact hM
    | succ d ih =>
      have step :
          ceiling h k (pad v) (d + 1 + 1) = ceiling h k (pad v) (d + 1) + 2 := by
        unfold ceiling
        omega
      rw [step]
      apply air_monotonicity (M := M) (H := ceiling h k (pad v) (d + 1)) _ ih
      intro c
      have hf := board_fits g (pad v) 0 c
      unfold ceiling at hf ⊢
      omega

theorem full_cone_pairleaf_soundness_per {h k : Nat} (g : Frame h k)
    (box : BoxPer g (tightK g)) (v : Fin k → Nat) (air : Nat) :
    Possible g (pad v) air :=
  cone_of_clip_per g (tightK g) (pool_tight_iff g (matchings g.base)) box v air

private theorem frame_room_tight {h k : Nat} (g : Frame h k) (n : Nat → Nat)
    (room : ∀ c, g.base.ht c + 2 ≤ h) :
    ∀ c, (g.board n).ht c + 2 ≤ ceiling h k n 0 := by
  intro c
  change rowOf g.chain n c (g.base.ht c) + 2 ≤ _
  rw [rowOf_anchor]
  have hs := sumPrefix_mono n (cutN_le (levelAt g.chain c) (g.base.ht c) k)
  have hr := room c
  unfold ceiling
  omega

/-- Drop-in replacement for `SWTableChecker.checked_frame` using `tightK`:
    given only zero-air verification inside the tightened per-coordinate box,
    proves `Possible g (pad v) air` for arbitrary `(v, air)` (using `room` only when `0 < air`). -/
theorem possible_of_zero_box_tight {h k : Nat} (g : Frame h k)
    (box0 : ∀ v : Fin k → Nat, (∀ i : Fin k, v i ≤ tightK g i.val) → Possible g (pad v) 0)
    (v : Fin k → Nat) (air : Nat) (room : 0 < air → ∀ c, g.base.ht c + 2 ≤ h) :
    Possible g (pad v) air := by
  let w : Fin k → Nat := fun i => min (v i) (tightK g i.val)
  have hw : ∀ i : Fin k, w i ≤ tightK g i.val := fun i => Nat.min_le_right _ _
  have hv : clipVecPer (tightK g) (pad v) = pad w := by
    funext i
    by_cases hi : i < k <;> simp [clipVecPer, pad, hi, w]
  cases air with
  | zero =>
    apply (possible_pool g (pad v) 0).mpr
    apply (pool_tight_iff g (matchings g.base) (pad v) 0).mpr
    rw [hv]
    exact (possible_pool g _ 0).mp (box0 w hw)
  | succ d =>
    have box : BoxPer g (tightK g) := by
      intro u hu e
      obtain ⟨M, hBase⟩ := box0 u hu
      by_cases z : e.val = 0
      · exact z ▸ ⟨M, hBase⟩
      · have e1 : e.val = 1 := by omega
        rw [e1]
        exact ⟨M, air_monotonicity (frame_room_tight g _ (room (Nat.zero_lt_succ d))) hBase⟩
    exact full_cone_pairleaf_soundness_per g box v (d + 1)

end

end TightClipping

export TightClipping (clipVecPer upperAt lowerAt tightK BoxPer
  pool_tight_iff full_cone_pairleaf_soundness_per possible_of_zero_box_tight)

end PairLeaf180

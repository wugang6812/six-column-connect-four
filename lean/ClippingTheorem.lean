/-
  ClippingTheorem.lean
  Lean 4 (v4.34.0-rc2) formalization of the Finite-Box Clipping Theorem (`H/2 + 16` & `H + 16`)
  for `PairLeaf_M` via Two-Variable Parity Difference Quantifier Elimination.
-/

namespace PairLeaf180

-- ============================================================================
-- 1. Prefix Sums, Clipping, Anchors, and Anchor-Difference Preservation
-- ============================================================================

def sumPrefix (n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sumPrefix n j + n j

def clipVec (K : Nat) (n : Nat → Nat) : Nat → Nat :=
  fun i => min (n i) K

structure Anchor (h k : Nat) where
  a : Nat
  idx : Nat
  ha : a ≤ h
  hidx : idx ≤ k
  deriving Repr, DecidableEq

def evalAnchor {h k : Nat} (n : Nat → Nat) (α : Anchor h k) : Int :=
  (α.a : Int) + 2 * (sumPrefix n α.idx : Int)

theorem sumPrefix_mono (n : Nat → Nat) {i j : Nat} (hij : i ≤ j) :
    sumPrefix n i ≤ sumPrefix n j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ m ih =>
    by_cases him : i ≤ m
    · have := ih him
      simp only [sumPrefix]
      omega
    · have hi : i = m + 1 := by omega
      subst hi; exact Nat.le_refl _

theorem sumPrefix_clip_eq {K : Nat} {n : Nat → Nat} {i j : Nat} (hij : i ≤ j)
    (hNoClip : ∀ r, i ≤ r → r < j → n r ≤ K) :
    sumPrefix (clipVec K n) j - sumPrefix (clipVec K n) i = sumPrefix n j - sumPrefix n i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; simp
  | succ m ih =>
    by_cases him : i ≤ m
    · have h1 := ih him (fun r hr1 hr2 => hNoClip r hr1 (Nat.lt_succ_of_lt hr2))
      have hm_le : sumPrefix n i ≤ sumPrefix n m := sumPrefix_mono n him
      have hmc_le : sumPrefix (clipVec K n) i ≤ sumPrefix (clipVec K n) m := sumPrefix_mono _ him
      have hnClip : clipVec K n m = n m := Nat.min_eq_left (hNoClip m him (Nat.lt_succ_self m))
      simp only [sumPrefix, hnClip]
      omega
    · have hi : i = m + 1 := by omega
      subst hi; simp

theorem sumPrefix_diff_ge_of_gt {K : Nat} {n : Nat → Nat} {i j : Nat} (hij : i ≤ j)
    {r : Nat} (hr1 : i ≤ r) (hr2 : r < j) (hGt : K < n r) :
    K ≤ sumPrefix n j - sumPrefix n i ∧ K ≤ sumPrefix (clipVec K n) j - sumPrefix (clipVec K n) i := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hle1 := sumPrefix_mono n (show i ≤ m by omega)
    have hle2 := sumPrefix_mono (clipVec K n) (show i ≤ m by omega)
    by_cases hrm : r < m
    · have ⟨ha, hb⟩ := ih (by omega) hrm
      simp only [sumPrefix]
      omega
    · have hreq : r = m := by omega
      subst hreq
      have hmin : clipVec K n r = K := Nat.min_eq_right (Nat.le_of_lt hGt)
      simp only [sumPrefix, hmin]
      omega

theorem clipping_preserves_anchor_mod2 {h k K : Nat} (n : Nat → Nat) (α : Anchor h k) :
    evalAnchor (clipVec K n) α % 2 = evalAnchor n α % 2 := by
  unfold evalAnchor
  omega

theorem clipping_preserves_anchor_diff {h k K C : Nat}
    (n : Nat → Nat) (α β : Anchor h k) {c : Int}
    (hK : h + C + 1 ≤ 2 * K) (hc : -(C : Int) ≤ c ∧ c ≤ (C : Int)) :
    (evalAnchor n α - evalAnchor n β ≤ c) ↔
    (evalAnchor (clipVec K n) α - evalAnchor (clipVec K n) β ≤ c) := by
  have ha1 : (α.a : Int) ≤ (h : Int) := Int.ofNat_le.mpr α.ha
  have hb1 : (β.a : Int) ≤ (h : Int) := Int.ofNat_le.mpr β.ha
  unfold evalAnchor
  by_cases hidx : α.idx ≤ β.idx
  · by_cases hEx : ∃ r, α.idx ≤ r ∧ r < β.idx ∧ K < n r
    · rcases hEx with ⟨r, hr1, hr2, hgt⟩
      have ⟨hd1, hd2⟩ := sumPrefix_diff_ge_of_gt hidx hr1 hr2 hgt
      have hle1 := sumPrefix_mono n hidx
      have hle2 := sumPrefix_mono (clipVec K n) hidx
      omega
    · have hNo : ∀ r, α.idx ≤ r → r < β.idx → n r ≤ K := fun r hr1 hr2 =>
        Nat.le_of_not_lt fun hlt => hEx ⟨r, hr1, hr2, hlt⟩
      have heq := sumPrefix_clip_eq hidx hNo
      have hle1 := sumPrefix_mono n hidx
      have hle2 := sumPrefix_mono (clipVec K n) hidx
      omega
  · have hidx2 : β.idx ≤ α.idx := by omega
    by_cases hEx : ∃ r, β.idx ≤ r ∧ r < α.idx ∧ K < n r
    · rcases hEx with ⟨r, hr1, hr2, hgt⟩
      have ⟨hd1, hd2⟩ := sumPrefix_diff_ge_of_gt hidx2 hr1 hr2 hgt
      have hle1 := sumPrefix_mono n hidx2
      have hle2 := sumPrefix_mono (clipVec K n) hidx2
      omega
    · have hNo : ∀ r, β.idx ≤ r → r < α.idx → n r ≤ K := fun r hr1 hr2 =>
        Nat.le_of_not_lt fun hlt => hEx ⟨r, hr1, hr2, hlt⟩
      have heq := sumPrefix_clip_eq hidx2 hNo
      have hle1 := sumPrefix_mono n hidx2
      have hle2 := sumPrefix_mono (clipVec K n) hidx2
      omega

-- ============================================================================
-- 2. Parity Difference Logic over Variables `{y, z}` + Anchors
-- ============================================================================

inductive Term (h k : Nat) where
  | anchor : Anchor h k → Term h k
  | varY : Term h k
  | varZ : Term h k
  deriving Repr, DecidableEq

inductive DiffAtom (h k : Nat) where
  | diff : Term h k → Term h k → Int → DiffAtom h k
  | mod2 : Term h k → Bool → DiffAtom h k
  deriving Repr, DecidableEq

inductive BExpr (h k : Nat) where
  | tt : BExpr h k
  | ff : BExpr h k
  | atom : DiffAtom h k → BExpr h k
  | neg : BExpr h k → BExpr h k
  | conj : BExpr h k → BExpr h k → BExpr h k
  | disj : BExpr h k → BExpr h k → BExpr h k
  deriving Repr

def evalTerm {h k : Nat} (n : Nat → Nat) (y z : Int) : Term h k → Int
  | .anchor α => evalAnchor n α
  | .varY => y
  | .varZ => z

def evalTermWith {h k : Nat} (n : Nat → Nat) (y z : Int) (v : Term h k) (w : Int)
    (t : Term h k) : Int :=
  if t == v then w else evalTerm n y z t

def evalAtom {h k : Nat} (n : Nat → Nat) (y z : Int) : DiffAtom h k → Prop
  | .diff t1 t2 c => evalTerm n y z t1 - evalTerm n y z t2 ≤ c
  | .mod2 t p => evalTerm n y z t % 2 = (if p then 1 else 0)

def evalAtomWith {h k : Nat} (n : Nat → Nat) (y z : Int) (v : Term h k) (w : Int) :
    DiffAtom h k → Prop
  | .diff t1 t2 c => evalTermWith n y z v w t1 - evalTermWith n y z v w t2 ≤ c
  | .mod2 t p => evalTermWith n y z v w t % 2 = (if p then 1 else 0)

def evalBExpr {h k : Nat} (n : Nat → Nat) (y z : Int) : BExpr h k → Prop
  | .tt => True
  | .ff => False
  | .atom a => evalAtom n y z a
  | .neg e => ¬ evalBExpr n y z e
  | .conj e1 e2 => evalBExpr n y z e1 ∧ evalBExpr n y z e2
  | .disj e1 e2 => evalBExpr n y z e1 ∨ evalBExpr n y z e2

def AtomBound {h k : Nat} (B : Nat) : DiffAtom h k → Prop
  | .diff _ _ c => -(B : Int) ≤ c ∧ c ≤ (B : Int)
  | .mod2 _ _ => True

def ExprBound {h k : Nat} (B : Nat) : BExpr h k → Prop
  | .tt => True
  | .ff => True
  | .atom a => AtomBound B a
  | .neg e => ExprBound B e
  | .conj e1 e2 => ExprBound B e1 ∧ ExprBound B e2
  | .disj e1 e2 => ExprBound B e1 ∧ ExprBound B e2

def AtomNoVar {h k : Nat} (v : Term h k) : DiffAtom h k → Prop
  | .diff t1 t2 _ => t1 ≠ v ∧ t2 ≠ v
  | .mod2 t _ => t ≠ v

def ExprNoVar {h k : Nat} (v : Term h k) : BExpr h k → Prop
  | .tt => True
  | .ff => True
  | .atom a => AtomNoVar v a
  | .neg e => ExprNoVar v e
  | .conj e1 e2 => ExprNoVar v e1 ∧ ExprNoVar v e2
  | .disj e1 e2 => ExprNoVar v e1 ∧ ExprNoVar v e2

def evalDNF {h k : Nat} (n : Nat → Nat) (y z : Int) (clauses : List (List (DiffAtom h k))) : Prop :=
  ∃ cl ∈ clauses, ∀ a ∈ cl, evalAtom n y z a

def DNFBound {h k : Nat} (B : Nat) (clauses : List (List (DiffAtom h k))) : Prop :=
  ∀ cl ∈ clauses, ∀ a ∈ cl, AtomBound B a

def DNFNoVar {h k : Nat} (v : Term h k) (clauses : List (List (DiffAtom h k))) : Prop :=
  ∀ cl ∈ clauses, ∀ a ∈ cl, AtomNoVar v a

theorem evalAtomWith_noVar {h k : Nat} (n : Nat → Nat) (y z : Int) {v : Term h k} (w : Int)
    {a : DiffAtom h k} (hNo : AtomNoVar v a) :
    evalAtomWith n y z v w a ↔ evalAtom n y z a := by
  cases a with
  | diff t1 t2 c =>
    rcases hNo with ⟨h1, h2⟩
    simp only [evalAtomWith, evalAtom, evalTermWith, beq_false_of_ne h1, beq_false_of_ne h2,
      Bool.false_eq_true, ↓reduceIte]
  | mod2 t p =>
    simp only [evalAtomWith, evalAtom, evalTermWith, beq_false_of_ne hNo,
      Bool.false_eq_true, ↓reduceIte]

theorem evalAtom_varZ_unused {h k : Nat} (n : Nat → Nat) (y z1 z2 : Int)
    {a : DiffAtom h k} (hNo : AtomNoVar Term.varZ a) :
    evalAtom n y z1 a ↔ evalAtom n y z2 a := by
  cases a with
  | diff t1 t2 c =>
    rcases hNo with ⟨h1, h2⟩
    cases t1 <;> cases t2 <;> simp_all [evalAtom, evalTerm]
  | mod2 t p =>
    cases t with
    | anchor _ => exact Iff.rfl
    | varY => exact Iff.rfl
    | varZ => exact False.elim (hNo rfl)

theorem evalBExpr_varZ_unused {h k : Nat} (n : Nat → Nat) (y z1 z2 : Int)
    {e : BExpr h k} (hNo : ExprNoVar Term.varZ e) :
    evalBExpr n y z1 e ↔ evalBExpr n y z2 e := by
  induction e with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | atom a => exact evalAtom_varZ_unused n y z1 z2 hNo
  | neg e ih => simp only [evalBExpr, ih hNo]
  | conj e1 e2 ih1 ih2 => simp only [evalBExpr, ih1 hNo.1, ih2 hNo.2]
  | disj e1 e2 ih1 ih2 => simp only [evalBExpr, ih1 hNo.1, ih2 hNo.2]

theorem evalDNF_varZ_unused {h k : Nat} (n : Nat → Nat) (y z1 z2 : Int)
    {d : List (List (DiffAtom h k))} (hNo : DNFNoVar Term.varZ d) :
    evalDNF n y z1 d ↔ evalDNF n y z2 d := by
  constructor
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h => (evalAtom_varZ_unused n y z1 z2 (hNo cl hcl a h)).mp (ha a h)⟩
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h => (evalAtom_varZ_unused n y z1 z2 (hNo cl hcl a h)).mpr (ha a h)⟩

def negAtom {h k : Nat} : DiffAtom h k → DiffAtom h k
  | .diff t1 t2 c => .diff t2 t1 (-c - 1)
  | .mod2 t p => .mod2 t (!p)

theorem evalAtom_negAtom {h k : Nat} (n : Nat → Nat) (y z : Int) (a : DiffAtom h k) :
    evalAtom n y z (negAtom a) ↔ ¬ evalAtom n y z a := by
  cases a with
  | diff t1 t2 c => simp only [negAtom, evalAtom]; omega
  | mod2 t p =>
    cases p <;>
      simp only [negAtom, evalAtom, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> intro h1 <;> omega

theorem atomBound_negAtom {h k B : Nat} {a : DiffAtom h k}
    (hb : AtomBound B a) : AtomBound (B + 1) (negAtom a) := by
  cases a with
  | diff _ _ _ => simp only [AtomBound, negAtom] at *; omega
  | mod2 _ _ => trivial

theorem atomNoVar_negAtom {h k : Nat} {v : Term h k} {a : DiffAtom h k}
    (hNo : AtomNoVar v a) : AtomNoVar v (negAtom a) := by
  cases a with
  | diff _ _ _ => exact ⟨hNo.2, hNo.1⟩
  | mod2 _ _ => exact hNo

def disjDNF {h k : Nat} (d1 d2 : List (List (DiffAtom h k))) : List (List (DiffAtom h k)) :=
  d1 ++ d2

def conjDNF {h k : Nat} (d1 d2 : List (List (DiffAtom h k))) : List (List (DiffAtom h k)) :=
  d1.flatMap fun c1 => d2.map fun c2 => c1 ++ c2

theorem evalDNF_disj {h k : Nat} (n : Nat → Nat) (y z : Int)
    (d1 d2 : List (List (DiffAtom h k))) :
    evalDNF n y z (disjDNF d1 d2) ↔ (evalDNF n y z d1 ∨ evalDNF n y z d2) := by
  simp only [evalDNF, disjDNF, List.mem_append]
  constructor
  · rintro ⟨cl, hcl | hcl, ha⟩
    · left; exact ⟨cl, hcl, ha⟩
    · right; exact ⟨cl, hcl, ha⟩
  · rintro (⟨cl, hcl, ha⟩ | ⟨cl, hcl, ha⟩)
    · exact ⟨cl, Or.inl hcl, ha⟩
    · exact ⟨cl, Or.inr hcl, ha⟩

theorem evalDNF_conj {h k : Nat} (n : Nat → Nat) (y z : Int)
    (d1 d2 : List (List (DiffAtom h k))) :
    evalDNF n y z (conjDNF d1 d2) ↔ (evalDNF n y z d1 ∧ evalDNF n y z d2) := by
  simp only [evalDNF, conjDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨cl, ⟨c1, hc1, c2, hc2, rfl⟩, ha⟩
    exact ⟨⟨c1, hc1, fun a h => ha a (List.mem_append_left _ h)⟩,
           ⟨c2, hc2, fun a h => ha a (List.mem_append_right _ h)⟩⟩
  · rintro ⟨⟨c1, hc1, ha1⟩, ⟨c2, hc2, ha2⟩⟩
    refine ⟨c1 ++ c2, ⟨c1, hc1, c2, hc2, rfl⟩, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact ha1 a h1
    · exact ha2 a h2

theorem dnfBound_disj {h k B : Nat} {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFBound B d1) (h2 : DNFBound B d2) : DNFBound B (disjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_append.mp hcl with hmem | hmem
  · exact h1 cl hmem a ha
  · exact h2 cl hmem a ha

theorem dnfBound_conj {h k B : Nat} {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFBound B d1) (h2 : DNFBound B d2) : DNFBound B (conjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_flatMap.mp hcl with ⟨c1, hc1, hmem⟩
  rcases List.mem_map.mp hmem with ⟨c2, hc2, rfl⟩
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact h1 c1 hc1 a ha1
  · exact h2 c2 hc2 a ha2

theorem dnfNoVar_disj {h k : Nat} {v : Term h k} {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFNoVar v d1) (h2 : DNFNoVar v d2) : DNFNoVar v (disjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_append.mp hcl with hmem | hmem
  · exact h1 cl hmem a ha
  · exact h2 cl hmem a ha

theorem dnfNoVar_conj {h k : Nat} {v : Term h k} {d1 d2 : List (List (DiffAtom h k))}
    (h1 : DNFNoVar v d1) (h2 : DNFNoVar v d2) : DNFNoVar v (conjDNF d1 d2) := by
  intro cl hcl a ha
  rcases List.mem_flatMap.mp hcl with ⟨c1, hc1, hmem⟩
  rcases List.mem_map.mp hmem with ⟨c2, hc2, rfl⟩
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact h1 c1 hc1 a ha1
  · exact h2 c2 hc2 a ha2

def toDNFPos {h k : Nat} : BExpr h k → List (List (DiffAtom h k))
  | .tt => [[]]
  | .ff => []
  | .atom a => [[a]]
  | .neg e => toDNFNeg e
  | .conj e1 e2 => conjDNF (toDNFPos e1) (toDNFPos e2)
  | .disj e1 e2 => disjDNF (toDNFPos e1) (toDNFPos e2)
where
  toDNFNeg {h k : Nat} : BExpr h k → List (List (DiffAtom h k))
  | .tt => []
  | .ff => [[]]
  | .atom a => [[negAtom a]]
  | .neg e => toDNFPos e
  | .conj e1 e2 => disjDNF (toDNFNeg e1) (toDNFNeg e2)
  | .disj e1 e2 => conjDNF (toDNFNeg e1) (toDNFNeg e2)

theorem eval_toDNF_both {h k : Nat} (n : Nat → Nat) (y z : Int) (e : BExpr h k) :
    (evalDNF n y z (toDNFPos e) ↔ evalBExpr n y z e) ∧
    (evalDNF n y z (toDNFPos.toDNFNeg e) ↔ ¬ evalBExpr n y z e) := by
  induction e with
  | tt => simp [toDNFPos, toDNFPos.toDNFNeg, evalDNF, evalBExpr]
  | ff => simp [toDNFPos, toDNFPos.toDNFNeg, evalDNF, evalBExpr]
  | atom a =>
    refine ⟨?_, ?_⟩
    · simp [toDNFPos, evalDNF, evalBExpr]
    · simp only [toDNFPos.toDNFNeg, evalDNF, evalBExpr, List.mem_singleton]
      constructor
      · rintro ⟨cl, rfl, ha⟩
        exact (evalAtom_negAtom n y z a).mp (ha (negAtom a) (by simp))
      · intro hnot
        refine ⟨[negAtom a], rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.mp hx]
        exact (evalAtom_negAtom n y z a).mpr hnot
  | neg e ih =>
    exact ⟨ih.2, by
      simp only [toDNFPos.toDNFNeg, evalBExpr]
      exact ⟨fun h hn => hn (ih.1.mp h), fun hnn => ih.1.mpr (Classical.not_not.mp hnn)⟩⟩
  | conj e1 e2 ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · simp only [toDNFPos, evalBExpr, evalDNF_conj]
      exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.1.mp h1, ih2.1.mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨ih1.1.mpr h1, ih2.1.mpr h2⟩⟩
    · simp only [toDNFPos.toDNFNeg, evalBExpr, evalDNF_disj]
      constructor
      · rintro (h1 | h2) ⟨a1, a2⟩
        · exact (ih1.2.mp h1) a1
        · exact (ih2.2.mp h2) a2
      · intro hn
        by_cases h1 : evalBExpr n y z e1
        · right; exact ih2.2.mpr fun h2 => hn ⟨h1, h2⟩
        · left; exact ih1.2.mpr h1
  | disj e1 e2 ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · simp only [toDNFPos, evalBExpr, evalDNF_disj]
      exact ⟨fun h => h.elim (fun h1 => Or.inl (ih1.1.mp h1)) (fun h2 => Or.inr (ih2.1.mp h2)),
             fun h => h.elim (fun h1 => Or.inl (ih1.1.mpr h1)) (fun h2 => Or.inr (ih2.1.mpr h2))⟩
    · simp only [toDNFPos.toDNFNeg, evalBExpr, evalDNF_conj]
      constructor
      · rintro ⟨h1, h2⟩ (a1 | a2)
        · exact (ih1.2.mp h1) a1
        · exact (ih2.2.mp h2) a2
      · intro hn
        exact ⟨ih1.2.mpr fun h1 => hn (Or.inl h1), ih2.2.mpr fun h2 => hn (Or.inr h2)⟩

theorem bound_toDNF_both {h k B : Nat} {e : BExpr h k} (hb : ExprBound B e) :
    DNFBound (B + 1) (toDNFPos e) ∧ DNFBound (B + 1) (toDNFPos.toDNFNeg e) := by
  induction e with
  | tt => simp [toDNFPos, toDNFPos.toDNFNeg, DNFBound]
  | ff => simp [toDNFPos, toDNFPos.toDNFNeg, DNFBound]
  | atom a =>
    refine ⟨?_, ?_⟩
    · intro cl hcl x hx
      rw [List.mem_singleton.mp hcl] at hx
      rw [List.mem_singleton.mp hx]
      cases a with
      | diff _ _ _ => simp only [ExprBound, AtomBound] at hb ⊢; omega
      | mod2 _ _ => trivial
    · intro cl hcl x hx
      rw [List.mem_singleton.mp hcl] at hx
      rw [List.mem_singleton.mp hx]
      exact atomBound_negAtom hb
  | neg e ih =>
    have ⟨h1, h2⟩ := ih hb
    exact ⟨h2, h1⟩
  | conj e1 e2 ih1 ih2 =>
    have ⟨p1, n1⟩ := ih1 hb.1
    have ⟨p2, n2⟩ := ih2 hb.2
    exact ⟨dnfBound_conj p1 p2, dnfBound_disj n1 n2⟩
  | disj e1 e2 ih1 ih2 =>
    have ⟨p1, n1⟩ := ih1 hb.1
    have ⟨p2, n2⟩ := ih2 hb.2
    exact ⟨dnfBound_disj p1 p2, dnfBound_conj n1 n2⟩

theorem noVar_toDNF_both {h k : Nat} {v : Term h k} {e : BExpr h k} (hNo : ExprNoVar v e) :
    DNFNoVar v (toDNFPos e) ∧ DNFNoVar v (toDNFPos.toDNFNeg e) := by
  induction e with
  | tt => simp [toDNFPos, toDNFPos.toDNFNeg, DNFNoVar]
  | ff => simp [toDNFPos, toDNFPos.toDNFNeg, DNFNoVar]
  | atom a =>
    refine ⟨?_, ?_⟩
    · intro cl hcl x hx
      simp only [toDNFPos, List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at hx; subst hx
      exact hNo
    · intro cl hcl x hx
      simp only [toDNFPos.toDNFNeg, List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at hx; subst hx
      exact atomNoVar_negAtom hNo
  | neg e ih =>
    have ⟨h1, h2⟩ := ih hNo
    exact ⟨h2, h1⟩
  | conj e1 e2 ih1 ih2 =>
    have ⟨p1, n1⟩ := ih1 hNo.1
    have ⟨p2, n2⟩ := ih2 hNo.2
    exact ⟨dnfNoVar_conj p1 p2, dnfNoVar_disj n1 n2⟩
  | disj e1 e2 ih1 ih2 =>
    have ⟨p1, n1⟩ := ih1 hNo.1
    have ⟨p2, n2⟩ := ih2 hNo.2
    exact ⟨dnfNoVar_disj p1 p2, dnfNoVar_conj n1 n2⟩

def clauseToBExpr {h k : Nat} : List (DiffAtom h k) → BExpr h k
  | [] => .tt
  | a :: xs => .conj (.atom a) (clauseToBExpr xs)

def dnfToBExpr {h k : Nat} : List (List (DiffAtom h k)) → BExpr h k
  | [] => .ff
  | cl :: cls => .disj (clauseToBExpr cl) (dnfToBExpr cls)

theorem eval_dnfToBExpr {h k : Nat} (n : Nat → Nat) (y z : Int) (d : List (List (DiffAtom h k))) :
    evalBExpr n y z (dnfToBExpr d) ↔ evalDNF n y z d := by
  have hCl : ∀ cl : List (DiffAtom h k), evalBExpr n y z (clauseToBExpr cl) ↔ ∀ a ∈ cl, evalAtom n y z a := by
    intro cl
    induction cl with
    | nil => simp [clauseToBExpr, evalBExpr]
    | cons a xs ih =>
      simp only [clauseToBExpr, evalBExpr, ih, List.mem_cons]
      constructor
      · rintro ⟨ha, hxs⟩ x (rfl | hx)
        · exact ha
        · exact hxs x hx
      · intro hall
        exact ⟨hall a (Or.inl rfl), fun x hx => hall x (Or.inr hx)⟩
  induction d with
  | nil => simp [dnfToBExpr, evalBExpr, evalDNF]
  | cons cl cls ih =>
    simp only [dnfToBExpr, evalBExpr, hCl, ih, evalDNF, List.mem_cons]
    constructor
    · rintro (hcl | ⟨cl', hcl', ha⟩)
      · exact ⟨cl, Or.inl rfl, hcl⟩
      · exact ⟨cl', Or.inr hcl', ha⟩
    · rintro ⟨cl', rfl | hcl', ha⟩
      · left; exact ha
      · right; exact ⟨cl', hcl', ha⟩

theorem bound_dnfToBExpr {h k B : Nat} {d : List (List (DiffAtom h k))}
    (hb : DNFBound B d) : ExprBound B (dnfToBExpr d) := by
  have hCl : ∀ cl : List (DiffAtom h k), (∀ a ∈ cl, AtomBound B a) → ExprBound B (clauseToBExpr cl) := by
    intro cl hcl
    induction cl with
    | nil => trivial
    | cons a xs ih => exact ⟨hcl a (by simp), ih (fun x hx => hcl x (by simp [hx]))⟩
  induction d with
  | nil => trivial
  | cons cl cls ih =>
    exact ⟨hCl cl (fun a ha => hb cl (by simp) a ha), ih (fun c hc => hb c (by simp [hc]))⟩

theorem noVar_dnfToBExpr {h k : Nat} {v : Term h k} {d : List (List (DiffAtom h k))}
    (hNo : DNFNoVar v d) : ExprNoVar v (dnfToBExpr d) := by
  have hCl : ∀ cl : List (DiffAtom h k), (∀ a ∈ cl, AtomNoVar v a) → ExprNoVar v (clauseToBExpr cl) := by
    intro cl hcl
    induction cl with
    | nil => trivial
    | cons a xs ih => exact ⟨hcl a (by simp), ih (fun x hx => hcl x (by simp [hx]))⟩
  induction d with
  | nil => trivial
  | cons cl cls ih =>
    exact ⟨hCl cl (fun a ha => hNo cl (by simp) a ha), ih (fun c hc => hNo c (by simp [hc]))⟩

-- ============================================================================
-- 3. Parity-Aware Fourier-Motzkin Elimination of a Variable `v : Term h k`
-- ============================================================================

private def maxAdjList (pt lFirst : Int) : List Int → Int
  | [] => if lFirst % 2 = pt then lFirst else lFirst + 1
  | x :: xs => max (if x % 2 = pt then x else x + 1) (maxAdjList pt lFirst xs)

private theorem maxAdjList_spec (pt : Int) : ∀ lFirst xs,
    ∃ lx ∈ (lFirst :: xs),
      maxAdjList pt lFirst xs = (if lx % 2 = pt then lx else lx + 1) ∧
      (∀ y ∈ (lFirst :: xs), (if y % 2 = pt then y else y + 1) ≤ maxAdjList pt lFirst xs) := by
  intro lFirst xs
  induction xs with
  | nil =>
    exact ⟨lFirst, by simp, rfl, fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; simp [maxAdjList]⟩
  | cons x rest ih =>
    rcases ih with ⟨lx, hlx, heq, hall⟩
    let ax : Int := if x % 2 = pt then x else x + 1
    by_cases hle : maxAdjList pt lFirst rest ≤ ax
    · refine ⟨x, by simp, ?_, ?_⟩
      · simp only [maxAdjList]; exact Int.max_eq_left hle
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact Int.le_trans (hall y (by simp)) (Int.le_max_right _ _)
        · rcases List.mem_cons.mp hy2 with rfl | hr
          · exact Int.le_max_left _ _
          · exact Int.le_trans (hall y (by simp [hr])) (Int.le_max_right _ _)
    · refine ⟨lx, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hlx with rfl | hr
        · simp
        · simp [hr]
      · simp only [maxAdjList, heq]; omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact Int.le_trans (hall y (by simp)) (Int.le_max_right _ _)
        · rcases List.mem_cons.mp hy2 with rfl | hr
          · simp only [maxAdjList]; omega
          · exact Int.le_trans (hall y (by simp [hr])) (Int.le_max_right _ _)

theorem exists_int_mod2_bounds (p : Bool) (Ls Us : List Int) :
    (∃ v : Int, v % 2 = (if p then 1 else 0) ∧ (∀ l ∈ Ls, l ≤ v) ∧ (∀ u ∈ Us, v ≤ u)) ↔
    (∀ l ∈ Ls, ∀ u ∈ Us, (if l % 2 = (if p then 1 else 0) then l else l + 1) ≤ u) := by
  constructor
  · rintro ⟨v, hv, hLs, hUs⟩ l hl u hu
    have hlv := hLs l hl
    have hvu := hUs u hu
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
      by_cases hmod : l % 2 = 0 <;> simp only [hmod, ↓reduceIte] <;> omega
    · simp only [↓reduceIte] at hv ⊢
      by_cases hmod : l % 2 = 1 <;> simp only [hmod, ↓reduceIte] <;> omega
  · intro hPairs
    cases Ls with
    | nil =>
      induction Us with
      | nil =>
        cases p
        · exact ⟨0, by simp, by simp, by simp⟩
        · exact ⟨1, by simp, by simp, by simp⟩
      | cons u rest ih =>
        rcases ih (fun l hl => False.elim (by simp at hl)) with ⟨v, hv, _, hrest⟩
        by_cases hvu : v ≤ u
        · exact ⟨v, hv, by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact hvu
            · exact hrest x hr⟩
        · let pt : Int := if p then 1 else 0
          let v' : Int := if u % 2 = pt then u else u - 1
          have hv'p : v' % 2 = pt := by
            by_cases h : u % 2 = pt
            · simp only [v', h, ↓reduceIte]
            · cases p <;> simp only [pt, v', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
                simp only [h, ↓reduceIte] <;> omega
          have hv'u : v' ≤ u := by simp only [v']; split <;> omega
          have hv'le : v' ≤ v := by simp only [v']; split <;> omega
          exact ⟨v', hv'p, by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact hv'u
            · exact Int.le_trans hv'le (hrest x hr)⟩
    | cons l0 restL =>
      let pt : Int := if p then 1 else 0
      rcases maxAdjList_spec pt l0 restL with ⟨lmax, hlmax, heq, hAdjLe⟩
      refine ⟨maxAdjList pt l0 restL, ?_, ?_, ?_⟩
      · rw [heq]
        by_cases h : lmax % 2 = pt
        · simp only [pt, h, ↓reduceIte]
        · cases p <;> simp only [pt, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
            simp only [h, ↓reduceIte] <;> omega
      · intro l hl
        have h1 := hAdjLe l hl
        by_cases hmod : l % 2 = pt <;> simp only [hmod, ↓reduceIte] at h1 <;> omega
      · intro u hu
        rw [heq]
        exact hPairs lmax hlmax u hu

def boolXor (a b : Bool) : Bool := if a == b then false else true

def lbParityFor (p : Bool) (c : Int) : Bool :=
  boolXor p (c % 2 == 1)

private theorem lbParityFor_iff (p : Bool) (tVal c : Int) :
    ((tVal - c) % 2 = (if p then 1 else 0)) ↔
    (tVal % 2 = (if lbParityFor p c then 1 else 0)) := by
  by_cases hc : c % 2 = 1
  · have hcb : (c % 2 == 1) = true := decide_eq_true hc
    cases p <;> simp [lbParityFor, boolXor, hcb] <;> omega
  · have hcb : (c % 2 == 1) = false := decide_eq_false hc
    cases p <;> simp [lbParityFor, boolXor, hcb] <;> omega

def splitClause {h k : Nat} (v : Term h k) (p : Bool) :
    List (DiffAtom h k) → List (Term h k × Int) → List (Term h k × Int) → List (DiffAtom h k) →
    Option (List (Term h k × Int) × List (Term h k × Int) × List (DiffAtom h k))
  | [], lbs, ubs, indep => some (lbs, ubs, indep)
  | a :: xs, lbs, ubs, indep =>
    match a with
    | .mod2 t q =>
      if t == v then
        if p == q then splitClause v p xs lbs ubs indep else none
      else splitClause v p xs lbs ubs (a :: indep)
    | .diff t1 t2 c =>
      if t1 == v && t2 == v then
        if 0 ≤ c then splitClause v p xs lbs ubs indep else none
      else if t2 == v then
        splitClause v p xs ((t1, c) :: lbs) ubs indep
      else if t1 == v then
        splitClause v p xs lbs ((t2, c) :: ubs) indep
      else
        splitClause v p xs lbs ubs (a :: indep)

theorem splitClause_invariants {h k B : Nat} {v : Term h k} (p : Bool)
    (cl : List (DiffAtom h k)) (lbs0 ubs0 : List (Term h k × Int)) (indep0 : List (DiffAtom h k))
    (hClB : ∀ a ∈ cl, AtomBound B a)
    (hLbs0B : ∀ x ∈ lbs0, -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int))
    (hUbs0B : ∀ x ∈ ubs0, -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int))
    (hInd0B : ∀ a ∈ indep0, AtomBound B a)
    (hLbs0V : ∀ x ∈ lbs0, x.1 ≠ v)
    (hUbs0V : ∀ x ∈ ubs0, x.1 ≠ v)
    (hInd0V : ∀ a ∈ indep0, AtomNoVar v a) :
    ∀ lbs ubs indep, splitClause v p cl lbs0 ubs0 indep0 = some (lbs, ubs, indep) →
      (∀ x ∈ lbs, x.1 ≠ v ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int)) ∧
      (∀ x ∈ ubs, x.1 ≠ v ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int)) ∧
      (∀ a ∈ indep, AtomNoVar v a ∧ AtomBound B a) := by
  induction cl generalizing lbs0 ubs0 indep0 with
  | nil =>
    intro lbs ubs indep hEq
    simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun x hx => ⟨hLbs0V x hx, hLbs0B x hx⟩,
            fun x hx => ⟨hUbs0V x hx, hUbs0B x hx⟩,
            fun a ha => ⟨hInd0V a ha, hInd0B a ha⟩⟩
  | cons a xs ih =>
    intro lbs ubs indep hEq
    have haB : AtomBound B a := hClB a (by simp)
    have hxsB : ∀ x ∈ xs, AtomBound B x := fun x hx => hClB x (by simp [hx])
    cases a with
    | mod2 t q =>
      simp only [splitClause] at hEq
      by_cases htv : t == v
      · simp only [htv, ↓reduceIte] at hEq
        by_cases hpq : p == q
        · simp only [hpq, ↓reduceIte] at hEq
          exact ih lbs0 ubs0 indep0 hxsB hLbs0B hUbs0B hInd0B hLbs0V hUbs0V hInd0V _ _ _ hEq
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hEq; contradiction
      · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hEq
        have hNe : t ≠ v := fun h => htv (beq_iff_eq.mpr h)
        exact ih lbs0 ubs0 (DiffAtom.mod2 t q :: indep0) hxsB hLbs0B hUbs0B
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact haB; exact hInd0B x hr)
          hLbs0V hUbs0V
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact hNe; exact hInd0V x hr)
          _ _ _ hEq
    | diff t1 t2 c =>
      simp only [splitClause] at hEq
      by_cases hBoth : t1 == v && t2 == v
      · simp only [hBoth, ↓reduceIte] at hEq
        by_cases h0 : 0 ≤ c
        · simp only [h0, ↓reduceIte] at hEq
          exact ih lbs0 ubs0 indep0 hxsB hLbs0B hUbs0B hInd0B hLbs0V hUbs0V hInd0V _ _ _ hEq
        · simp only [h0, ↓reduceIte] at hEq; contradiction
      · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hEq
        by_cases h2 : t2 == v
        · simp only [h2, ↓reduceIte] at hEq
          have ht1 : t1 ≠ v := fun heq => hBoth (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr heq, h2⟩)
          exact ih ((t1, c) :: lbs0) ubs0 indep0 hxsB
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact haB; exact hLbs0B x hr)
            hUbs0B hInd0B
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact ht1; exact hLbs0V x hr)
            hUbs0V hInd0V _ _ _ hEq
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hEq
          by_cases h1 : t1 == v
          · simp only [h1, ↓reduceIte] at hEq
            have ht2 : t2 ≠ v := fun h => h2 (beq_iff_eq.mpr h)
            exact ih lbs0 ((t2, c) :: ubs0) indep0 hxsB hLbs0B
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact haB; exact hUbs0B x hr)
              hInd0B hLbs0V
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact ht2; exact hUbs0V x hr)
              hInd0V _ _ _ hEq
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hEq
            have ht1 : t1 ≠ v := fun h => h1 (beq_iff_eq.mpr h)
            have ht2 : t2 ≠ v := fun h => h2 (beq_iff_eq.mpr h)
            exact ih lbs0 ubs0 (DiffAtom.diff t1 t2 c :: indep0) hxsB hLbs0B hUbs0B
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact haB; exact hInd0B x hr)
              hLbs0V hUbs0V
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact ⟨ht1, ht2⟩; exact hInd0V x hr)
              _ _ _ hEq

theorem splitClause_eval_iff {h k : Nat} (n : Nat → Nat) (y z : Int)
    (v : Term h k) (p : Bool) (w : Int)
    (cl : List (DiffAtom h k)) (lbs0 ubs0 : List (Term h k × Int)) (indep0 : List (DiffAtom h k))
    (hLbs0V : ∀ x ∈ lbs0, x.1 ≠ v) (hUbs0V : ∀ x ∈ ubs0, x.1 ≠ v)
    (hInd0V : ∀ a ∈ indep0, AtomNoVar v a) :
    (w % 2 = (if p then 1 else 0) ∧
      (∀ a ∈ cl, evalAtomWith n y z v w a) ∧
      (∀ x ∈ lbs0, evalTerm n y z x.1 - x.2 ≤ w) ∧
      (∀ x ∈ ubs0, w ≤ evalTerm n y z x.1 + x.2) ∧
      (∀ a ∈ indep0, evalAtom n y z a)) ↔
    ∃ lbs ubs indep, splitClause v p cl lbs0 ubs0 indep0 = some (lbs, ubs, indep) ∧
      (w % 2 = (if p then 1 else 0) ∧
       (∀ x ∈ lbs, evalTerm n y z x.1 - x.2 ≤ w) ∧
       (∀ x ∈ ubs, w ≤ evalTerm n y z x.1 + x.2) ∧
       (∀ a ∈ indep, evalAtom n y z a)) := by
  induction cl generalizing lbs0 ubs0 indep0 with
  | nil =>
    simp only [splitClause, List.not_mem_nil, false_implies, implies_true, true_and,
      Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro hAll; exact ⟨lbs0, ubs0, indep0, ⟨rfl, rfl, rfl⟩, hAll⟩
    · rintro ⟨lbs, ubs, indep, ⟨rfl, rfl, rfl⟩, hAll⟩; exact hAll
  | cons a xs ih =>
    cases a with
    | mod2 t q =>
      simp only [splitClause]
      by_cases htv : t == v
      · have htvEq : t = v := beq_iff_eq.mp htv
        subst htvEq
        simp only [htv, ↓reduceIte]
        by_cases hpq : p == q
        · have hpqEq : p = q := beq_iff_eq.mp hpq
          subst hpqEq
          simp only [hpq, ↓reduceIte]
          rw [← ih lbs0 ubs0 indep0 hLbs0V hUbs0V hInd0V]
          simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalTermWith,
            beq_self_eq_true, ↓reduceIte]
          constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
          · exact ⟨h1, h2.2, h3, h4, h5⟩
          · exact ⟨h1, ⟨h1, h2⟩, h3, h4, h5⟩
        · simp only [hpq, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨hw, ha, _, _, _⟩
            have hq := ha (.mod2 t q) List.mem_cons_self
            simp only [evalAtomWith, evalTermWith, beq_self_eq_true, ↓reduceIte] at hq
            cases p <;> cases q <;> simp_all <;> omega
          · rintro ⟨_, _, _, hNone, _⟩; contradiction
      · simp only [htv, Bool.false_eq_true, ↓reduceIte]
        have hNe : t ≠ v := fun h => htv (beq_iff_eq.mpr h)
        have hInd1 : ∀ x ∈ (DiffAtom.mod2 t q :: indep0), AtomNoVar v x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr; exact hNe; exact hInd0V x hr
        rw [← ih lbs0 ubs0 (DiffAtom.mod2 t q :: indep0) hLbs0V hUbs0V hInd1]
        simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalAtom, evalTermWith,
          htv, Bool.false_eq_true, ↓reduceIte]
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
        · exact ⟨h1, h2.2, h3, h4, h2.1, h5⟩
        · exact ⟨h1, ⟨h5.1, h2⟩, h3, h4, h5.2⟩
    | diff t1 t2 c =>
      simp only [splitClause]
      by_cases hBoth : t1 == v && t2 == v
      · simp only [hBoth, ↓reduceIte]
        rcases Bool.and_eq_true_iff.mp hBoth with ⟨h1, h2⟩
        have ht1 : t1 = v := beq_iff_eq.mp h1
        have ht2 : t2 = v := beq_iff_eq.mp h2
        subst ht1 ht2
        by_cases h0 : 0 ≤ c
        · simp only [h0, ↓reduceIte]
          rw [← ih lbs0 ubs0 indep0 hLbs0V hUbs0V hInd0V]
          simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalTermWith,
            beq_self_eq_true, ↓reduceIte]
          constructor <;> rintro ⟨hw, ha, h3, h4, h5⟩
          · exact ⟨hw, ha.2, h3, h4, h5⟩
          · exact ⟨hw, ⟨by omega, ha⟩, h3, h4, h5⟩
        · simp only [h0, ↓reduceIte]
          constructor
          · rintro ⟨_, ha, _, _, _⟩
            have hbad := ha _ List.mem_cons_self
            simp only [evalAtomWith, evalTermWith, beq_self_eq_true, ↓reduceIte] at hbad
            omega
          · rintro ⟨_, _, _, hNone, _⟩; contradiction
      · simp only [hBoth, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : t2 == v
        · simp only [h2, ↓reduceIte]
          have ht1 : t1 ≠ v := fun heq => hBoth (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr heq, h2⟩)
          have hLbs1 : ∀ x ∈ ((t1, c) :: lbs0), x.1 ≠ v := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr; exact ht1; exact hLbs0V x hr
          rw [← ih ((t1, c) :: lbs0) ubs0 indep0 hLbs1 hUbs0V hInd0V]
          simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalTermWith, h2, ↓reduceIte,
            beq_false_of_ne ht1, Bool.false_eq_true]
          constructor <;> rintro ⟨hw, ha, hL, hU, hI⟩
          · exact ⟨hw, ha.2, ⟨by omega, hL⟩, hU, hI⟩
          · exact ⟨hw, ⟨by omega, ha⟩, hL.2, hU, hI⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : t1 == v
          · simp only [h1, ↓reduceIte]
            have ht2 : t2 ≠ v := fun h => h2 (beq_iff_eq.mpr h)
            have hUbs1 : ∀ x ∈ ((t2, c) :: ubs0), x.1 ≠ v := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hr; exact ht2; exact hUbs0V x hr
            rw [← ih lbs0 ((t2, c) :: ubs0) indep0 hLbs0V hUbs1 hInd0V]
            simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalTermWith, h1, ↓reduceIte,
              h2, Bool.false_eq_true]
            constructor <;> rintro ⟨hw, ha, hL, hU, hI⟩
            · exact ⟨hw, ha.2, hL, ⟨by omega, hU⟩, hI⟩
            · exact ⟨hw, ⟨by omega, ha⟩, hL, hU.2, hI⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            have ht1 : t1 ≠ v := fun h => h1 (beq_iff_eq.mpr h)
            have ht2 : t2 ≠ v := fun h => h2 (beq_iff_eq.mpr h)
            have hInd1 : ∀ x ∈ (DiffAtom.diff t1 t2 c :: indep0), AtomNoVar v x := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hr; exact ⟨ht1, ht2⟩; exact hInd0V x hr
            rw [← ih lbs0 ubs0 (DiffAtom.diff t1 t2 c :: indep0) hLbs0V hUbs0V hInd1]
            simp only [List.mem_cons, forall_eq_or_imp, evalAtomWith, evalAtom, evalTermWith,
              h1, h2, Bool.false_eq_true, ↓reduceIte]
            constructor <;> rintro ⟨hw, ha, hL, hU, hI⟩
            · exact ⟨hw, ha.2, hL, hU, ha.1, hI⟩
            · exact ⟨hw, ⟨hI.1, ha⟩, hL, hU, hI.2⟩

def expandLBBranches {h k : Nat} (p : Bool)
    (lbs ubs : List (Term h k × Int)) (baseCl : List (DiffAtom h k)) :
    List (List (DiffAtom h k)) :=
  if ubs.isEmpty then [baseCl]
  else
    lbs.foldl
      (fun cls (t1, c1) =>
        let qMatch := lbParityFor p c1
        let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff t1 t2 (c1 + c2)
        let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff t1 t2 (c1 + c2 - 1)
        let br1 := cls.map fun cl => DiffAtom.mod2 t1 qMatch :: (matchPairs ++ cl)
        let br2 := cls.map fun cl => DiffAtom.mod2 t1 (!qMatch) :: (mismatchPairs ++ cl)
        br1 ++ br2)
      [baseCl]

private theorem expandLBBranches_sound {h k : Nat} (n : Nat → Nat) (y z : Int)
    (p : Bool) (lbs ubs : List (Term h k × Int)) (indep : List (DiffAtom h k)) :
    ((∀ a ∈ indep, evalAtom n y z a) ∧
     ∀ lb ∈ lbs, ∀ ub ∈ ubs,
       (if (evalTerm n y z lb.1 - lb.2) % 2 = (if p then 1 else 0)
        then evalTerm n y z lb.1 - lb.2
        else evalTerm n y z lb.1 - lb.2 + 1) ≤ evalTerm n y z ub.1 + ub.2) ↔
    (∃ cl ∈ expandLBBranches p lbs ubs indep, ∀ a ∈ cl, evalAtom n y z a) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte, List.mem_singleton, exists_eq_left]
    have hNil : ubs = [] := List.isEmpty_iff.mp hU
    subst hNil
    simp
  · simp only [hU]
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        ((∃ cl0 ∈ cls, ∀ a ∈ cl0, evalAtom n y z a) ∧
         ∀ lb ∈ xs, ∀ ub ∈ ubs,
           (if (evalTerm n y z lb.1 - lb.2) % 2 = (if p then 1 else 0)
            then evalTerm n y z lb.1 - lb.2
            else evalTerm n y z lb.1 - lb.2 + 1) ≤ evalTerm n y z ub.1 + ub.2) ↔
        (∃ cl ∈ xs.foldl (fun acc (lb : Term h k × Int) =>
            let qMatch := lbParityFor p lb.2
            let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
            let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
            (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
            (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls,
          ∀ a ∈ cl, evalAtom n y z a) := by
      intro xs
      induction xs with
      | nil =>
        intro cls
        simp only [List.foldl_nil, List.not_mem_nil, false_implies, implies_true, and_true]
      | cons x rest ih =>
        intro cls
        simp only [List.foldl_cons]
        rw [← ih]
        constructor
        · rintro ⟨⟨cl0, hcl0, hEvalCl0⟩, hPairs⟩
          have hxPairs := hPairs x (by simp)
          have hRestPairs : ∀ lb ∈ rest, ∀ ub ∈ ubs, _ := fun lb hlb => hPairs lb (by simp [hlb])
          refine ⟨?_, hRestPairs⟩
          by_cases hPar : (evalTerm n y z x.1 - x.2) % 2 = (if p then 1 else 0)
          · have hMod : evalTerm n y z x.1 % 2 = (if lbParityFor p x.2 then 1 else 0) :=
              (lbParityFor_iff p (evalTerm n y z x.1) x.2).mp hPar
            refine ⟨DiffAtom.mod2 x.1 (lbParityFor p x.2) ::
                (ubs.map (fun ub => DiffAtom.diff x.1 ub.1 (x.2 + ub.2)) ++ cl0),
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨cl0, hcl0, rfl⟩)), ?_⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl | haRest
            · exact hMod
            · rcases List.mem_append.mp haRest with haPairs | haCl
              · rcases List.mem_map.mp haPairs with ⟨ub, hub, rfl⟩
                have hLe := hxPairs ub hub
                simp only [hPar, ↓reduceIte] at hLe
                simp only [evalAtom]; omega
              · exact hEvalCl0 a haCl
          · have hModNeg : evalTerm n y z x.1 % 2 = (if !(lbParityFor p x.2) then 1 else 0) := by
              have hNot : evalTerm n y z x.1 % 2 ≠ (if lbParityFor p x.2 then 1 else 0) :=
                fun h => hPar ((lbParityFor_iff p (evalTerm n y z x.1) x.2).mpr h)
              cases hq : lbParityFor p x.2 <;> simp [hq] at hNot ⊢ <;> omega
            refine ⟨DiffAtom.mod2 x.1 (!(lbParityFor p x.2)) ::
                (ubs.map (fun ub => DiffAtom.diff x.1 ub.1 (x.2 + ub.2 - 1)) ++ cl0),
              List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨cl0, hcl0, rfl⟩)), ?_⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl | haRest
            · exact hModNeg
            · rcases List.mem_append.mp haRest with haPairs | haCl
              · rcases List.mem_map.mp haPairs with ⟨ub, hub, rfl⟩
                have hLe := hxPairs ub hub
                simp only [hPar, ↓reduceIte] at hLe
                simp only [evalAtom]; omega
              · exact hEvalCl0 a haCl
        · rintro ⟨⟨clNew, hMemNew, hEvalNew⟩, hRest⟩
          rcases List.mem_append.mp hMemNew with hBr1 | hBr2
          · rcases List.mem_map.mp hBr1 with ⟨cl0, hcl0, rfl⟩
            have hMod : evalAtom n y z (DiffAtom.mod2 x.1 (lbParityFor p x.2)) :=
              hEvalNew _ (by simp)
            have hPar : (evalTerm n y z x.1 - x.2) % 2 = (if p then 1 else 0) :=
              (lbParityFor_iff p (evalTerm n y z x.1) x.2).mpr hMod
            refine ⟨⟨cl0, hcl0, fun a ha => hEvalNew a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))⟩, ?_⟩
            intro lb hlb ub hub
            rcases List.mem_cons.mp hlb with rfl | hmem
            · simp only [hPar, ↓reduceIte]
              have ha := hEvalNew _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨ub, hub, rfl⟩)))
              simp only [evalAtom] at ha; omega
            · exact hRest lb hmem ub hub
          · rcases List.mem_map.mp hBr2 with ⟨cl0, hcl0, rfl⟩
            have hMod : evalAtom n y z (DiffAtom.mod2 x.1 (!(lbParityFor p x.2))) :=
              hEvalNew _ (by simp)
            have hPar : (evalTerm n y z x.1 - x.2) % 2 ≠ (if p then 1 else 0) := by
              intro hEq
              have hMod' := (lbParityFor_iff p (evalTerm n y z x.1) x.2).mp hEq
              simp only [evalAtom] at hMod
              cases hq : lbParityFor p x.2 <;> simp only [hq] at hMod hMod' <;> simp at hMod hMod' <;> omega
            refine ⟨⟨cl0, hcl0, fun a ha => hEvalNew a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))⟩, ?_⟩
            intro lb hlb ub hub
            rcases List.mem_cons.mp hlb with rfl | hmem
            · simp only [hPar, ↓reduceIte]
              have ha := hEvalNew _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨ub, hub, rfl⟩)))
              simp only [evalAtom] at ha; omega
            · exact hRest lb hmem ub hub
    have h0 := gen lbs [indep]
    simp only [List.mem_singleton, exists_eq_left] at h0
    exact h0

private theorem expandLBBranches_bound_and_noVar {h k B : Nat} (p : Bool) (v : Term h k)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, x.1 ≠ v ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int))
    (hUbs : ∀ x ∈ ubs, x.1 ≠ v ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int))
    (hIndep : ∀ a ∈ indep, AtomNoVar v a ∧ AtomBound B a) :
    DNFBound (2 * B + 1) (expandLBBranches p lbs ubs indep) ∧
    DNFNoVar v (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro cl hcl a ha
      simp only [List.mem_singleton] at hcl; subst hcl
      have := (hIndep a ha).2
      cases a <;> simp only [AtomBound] at * <;> omega
    · intro cl hcl a ha
      simp only [List.mem_singleton] at hcl; subst hcl
      exact (hIndep a ha).1
  · simp only [hU]
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, x.1 ≠ v ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int)) →
        (DNFBound (2 * B + 1) cls ∧ DNFNoVar v cls) →
        (DNFBound (2 * B + 1) (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) ∧
         DNFNoVar v (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls)) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs ⟨hclsB, hclsV⟩
        simp only [List.foldl_cons]
        apply ih _ (fun lb hlb => hxs lb (by simp [hlb]))
        have hx := hxs x (by simp)
        refine ⟨?_, ?_⟩
        · intro cl hcl a ha
          rcases List.mem_append.mp hcl with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
            rcases List.mem_cons.mp ha with rfl | haRest
            · trivial
            · rcases List.mem_append.mp haRest with haPair | ha0
              · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
                have hu := (hUbs ub hub).2
                simp only [AtomBound]; omega
              · exact hclsB cl0 hcl0 a ha0
          · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
            rcases List.mem_cons.mp ha with rfl | haRest
            · trivial
            · rcases List.mem_append.mp haRest with haPair | ha0
              · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
                have hu := (hUbs ub hub).2
                simp only [AtomBound]; omega
              · exact hclsB cl0 hcl0 a ha0
        · intro cl hcl a ha
          rcases List.mem_append.mp hcl with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨cl0, hcl0, rfl⟩
            rcases List.mem_cons.mp ha with rfl | haRest
            · exact hx.1
            · rcases List.mem_append.mp haRest with haPair | ha0
              · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
                exact ⟨hx.1, (hUbs ub hub).1⟩
              · exact hclsV cl0 hcl0 a ha0
          · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
            rcases List.mem_cons.mp ha with rfl | haRest
            · exact hx.1
            · rcases List.mem_append.mp haRest with haPair | ha0
              · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
                exact ⟨hx.1, (hUbs ub hub).1⟩
              · exact hclsV cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    refine ⟨?_, ?_⟩
    · intro cl hcl a ha
      simp only [List.mem_singleton] at hcl; subst hcl
      have := (hIndep a ha).2
      cases a <;> simp only [AtomBound] at * <;> omega
    · intro cl hcl a ha
      simp only [List.mem_singleton] at hcl; subst hcl
      exact (hIndep a ha).1

private theorem expandLBBranches_noVar {h k : Nat} (p : Bool) (u : Term h k)
    {lbs ubs : List (Term h k × Int)} {indep : List (DiffAtom h k)}
    (hLbs : ∀ x ∈ lbs, x.1 ≠ u)
    (hUbs : ∀ x ∈ ubs, x.1 ≠ u)
    (hIndep : ∀ a ∈ indep, AtomNoVar u a) :
    DNFNoVar u (expandLBBranches p lbs ubs indep) := by
  unfold expandLBBranches
  by_cases hU : ubs.isEmpty = true
  · simp only [hU, ↓reduceIte]
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha
  · simp only [hU]
    have gen : ∀ (xs : List (Term h k × Int)) (cls : List (List (DiffAtom h k))),
        (∀ x ∈ xs, x.1 ≠ u) →
        DNFNoVar u cls →
        DNFNoVar u (xs.foldl (fun acc (lb : Term h k × Int) =>
          let qMatch := lbParityFor p lb.2
          let matchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2)
          let mismatchPairs := ubs.map fun (t2, c2) => DiffAtom.diff lb.1 t2 (lb.2 + c2 - 1)
          (acc.map fun cl => DiffAtom.mod2 lb.1 qMatch :: (matchPairs ++ cl)) ++
          (acc.map fun cl => DiffAtom.mod2 lb.1 (!qMatch) :: (mismatchPairs ++ cl))) cls) := by
      intro xs
      induction xs with
      | nil => intro cls _ hcls; exact hcls
      | cons x rest ih =>
        intro cls hxs hclsV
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
            · exact hclsV cl0 hcl0 a ha0
        · rcases List.mem_map.mp h2 with ⟨cl0, hcl0, rfl⟩
          rcases List.mem_cons.mp ha with rfl | haRest
          · exact hx
          · rcases List.mem_append.mp haRest with haPair | ha0
            · rcases List.mem_map.mp haPair with ⟨ub, hub, rfl⟩
              exact ⟨hx, hUbs ub hub⟩
            · exact hclsV cl0 hcl0 a ha0
    apply gen lbs [indep] hLbs
    intro cl hcl a ha
    simp only [List.mem_singleton] at hcl; subst hcl
    exact hIndep a ha

def elimVarClause {h k : Nat} (v : Term h k) (cl : List (DiffAtom h k)) :
    List (List (DiffAtom h k)) :=
  [true, false].flatMap fun p =>
    match splitClause v p cl [] [] [] with
    | none => []
    | some (lbs, ubs, indep) => expandLBBranches p lbs ubs indep

def elimVarDNF {h k : Nat} (v : Term h k) (d : List (List (DiffAtom h k))) :
    List (List (DiffAtom h k)) :=
  d.flatMap (elimVarClause v)

theorem elimVarClause_sound {h k : Nat} (n : Nat → Nat) (y z : Int)
    (v : Term h k) (cl : List (DiffAtom h k)) :
    (∃ w : Int, ∀ a ∈ cl, evalAtomWith n y z v w a) ↔
    (∃ cl' ∈ elimVarClause v cl, ∀ a ∈ cl', evalAtom n y z a) := by
  constructor
  · rintro ⟨w, hw⟩
    let p : Bool := w % 2 == 1
    have hwp : w % 2 = (if p then 1 else 0) := by
      simp only [p]
      by_cases h1 : w % 2 = 1 <;> simp [h1] <;> omega
    have hSplit := (splitClause_eval_iff n y z v p w cl [] [] [] (by simp) (by simp) (by simp)).mp
      ⟨hwp, hw, by simp, by simp, by simp⟩
    rcases hSplit with ⟨lbs, ubs, indep, hEq, hwp', hL, hU, hI⟩
    have hPairs := (exists_int_mod2_bounds p
        (lbs.map fun lb => evalTerm n y z lb.1 - lb.2)
        (ubs.map fun ub => evalTerm n y z ub.1 + ub.2)).mp
      ⟨w, hwp',
        fun l hl => by rcases List.mem_map.mp hl with ⟨lb, hlb, rfl⟩; exact hL lb hlb,
        fun u hu => by rcases List.mem_map.mp hu with ⟨ub, hub, rfl⟩; exact hU ub hub⟩
    have hExp := (expandLBBranches_sound n y z p lbs ubs indep).mp
      ⟨hI, fun lb hlb ub hub =>
        hPairs _ (List.mem_map.mpr ⟨lb, hlb, rfl⟩) _ (List.mem_map.mpr ⟨ub, hub, rfl⟩)⟩
    rcases hExp with ⟨cl', hcl', heval⟩
    refine ⟨cl', List.mem_flatMap.mpr ⟨p, ?_, ?_⟩, heval⟩
    · cases p <;> simp
    · simp only [hEq]; exact hcl'
  · rintro ⟨cl', hcl', heval⟩
    rcases List.mem_flatMap.mp hcl' with ⟨p, _, hmem⟩
    cases hEq : splitClause v p cl [] [] [] with
    | none => rw [hEq] at hmem; simp at hmem
    | some val =>
      rcases val with ⟨lbs, ubs, indep⟩
      rw [hEq] at hmem
      have ⟨hI, hPairs⟩ := (expandLBBranches_sound n y z p lbs ubs indep).mpr ⟨cl', hmem, heval⟩
      have hExW := (exists_int_mod2_bounds p
          (lbs.map fun lb => evalTerm n y z lb.1 - lb.2)
          (ubs.map fun ub => evalTerm n y z ub.1 + ub.2)).mpr
        (fun l hl u hu => by
          rcases List.mem_map.mp hl with ⟨lb, hlb, rfl⟩
          rcases List.mem_map.mp hu with ⟨ub, hub, rfl⟩
          exact hPairs lb hlb ub hub)
      rcases hExW with ⟨w, hwp, hL, hU⟩
      have hBack := (splitClause_eval_iff n y z v p w cl [] [] [] (by simp) (by simp) (by simp)).mpr
        ⟨lbs, ubs, indep, hEq, hwp,
         fun lb hlb => hL _ (List.mem_map.mpr ⟨lb, hlb, rfl⟩),
         fun ub hub => hU _ (List.mem_map.mpr ⟨ub, hub, rfl⟩),
         hI⟩
      exact ⟨w, hBack.2.1⟩

theorem elimVarDNF_bound_and_noVar {h k B : Nat} (v : Term h k)
    {d : List (List (DiffAtom h k))} (hd : DNFBound B d) :
    DNFBound (2 * B + 1) (elimVarDNF v d) ∧ DNFNoVar v (elimVarDNF v d) := by
  refine ⟨?_, ?_⟩
  · intro cl' hcl' a ha
    rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
    rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
    cases hEq : splitClause v p cl [] [] [] with
    | none => rw [hEq] at hmem2; simp at hmem2
    | some val =>
      rcases val with ⟨lbs, ubs, indep⟩
      rw [hEq] at hmem2
      have hInv := splitClause_invariants p cl [] [] [] (hd cl hcl)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _ _ hEq
      exact (expandLBBranches_bound_and_noVar p v hInv.1 hInv.2.1 hInv.2.2).1 cl' hmem2 a ha
  · intro cl' hcl' a ha
    rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
    rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
    cases hEq : splitClause v p cl [] [] [] with
    | none => rw [hEq] at hmem2; simp at hmem2
    | some val =>
      rcases val with ⟨lbs, ubs, indep⟩
      rw [hEq] at hmem2
      have hInv := splitClause_invariants p cl [] [] [] (hd cl hcl)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _ _ hEq
      exact (expandLBBranches_bound_and_noVar p v hInv.1 hInv.2.1 hInv.2.2).2 cl' hmem2 a ha

theorem elimVarDNF_keeps_noVar {h k : Nat} {v u : Term h k}
    {d : List (List (DiffAtom h k))} (hu : DNFNoVar u d) :
    DNFNoVar u (elimVarDNF v d) := by
  intro cl' hcl' a ha
  rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hmem2⟩
  cases hEq : splitClause v p cl [] [] [] with
  | none => rw [hEq] at hmem2; simp at hmem2
  | some val =>
    rcases val with ⟨lbs, ubs, indep⟩
    rw [hEq] at hmem2
    have split_nv : ∀ (rest : List (DiffAtom h k)) lbs0 ubs0 indep0,
        (∀ x ∈ rest, AtomNoVar u x) →
        (∀ x ∈ lbs0, x.1 ≠ u) → (∀ x ∈ ubs0, x.1 ≠ u) → (∀ x ∈ indep0, AtomNoVar u x) →
        ∀ lbs' ubs' indep', splitClause v p rest lbs0 ubs0 indep0 = some (lbs', ubs', indep') →
          (∀ x ∈ lbs', x.1 ≠ u) ∧ (∀ x ∈ ubs', x.1 ≠ u) ∧ (∀ x ∈ indep', AtomNoVar u x) := by
      intro rest
      induction rest with
      | nil =>
        intro lbs0 ubs0 indep0 _ hl hu' hi lbs' ubs' indep' hs
        simp only [splitClause, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        exact ⟨hl, hu', hi⟩
      | cons x xs ih =>
        intro lbs0 ubs0 indep0 hrest hl hu' hi lbs' ubs' indep' hs
        have hx := hrest x (by simp)
        have hxs : ∀ z ∈ xs, AtomNoVar u z := fun z hz => hrest z (by simp [hz])
        cases x with
        | mod2 t q =>
          simp only [splitClause] at hs
          by_cases htv : t == v
          · simp only [htv, ↓reduceIte] at hs
            by_cases hpq : p == q
            · simp only [hpq, ↓reduceIte] at hs
              exact ih _ _ _ hxs hl hu' hi _ _ _ hs
            · simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hs; contradiction
          · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hs
            exact ih _ _ _ hxs hl hu'
              (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx; exact hi z hr) _ _ _ hs
        | diff t1 t2 c =>
          simp only [splitClause] at hs
          by_cases hBoth : t1 == v && t2 == v
          · simp only [hBoth, ↓reduceIte] at hs
            by_cases h0 : 0 ≤ c
            · simp only [h0, ↓reduceIte] at hs
              exact ih _ _ _ hxs hl hu' hi _ _ _ hs
            · simp only [h0, ↓reduceIte] at hs; contradiction
          · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h2 : t2 == v
            · simp only [h2, ↓reduceIte] at hs
              exact ih _ _ _ hxs
                (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx.1; exact hl z hr)
                hu' hi _ _ _ hs
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hs
              by_cases h1 : t1 == v
              · simp only [h1, ↓reduceIte] at hs
                exact ih _ _ _ hxs hl
                  (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx.2; exact hu' z hr)
                  hi _ _ _ hs
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
                exact ih _ _ _ hxs hl hu'
                  (fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hx; exact hi z hr)
                  _ _ _ hs
    have hnv := split_nv cl [] [] [] (hu cl hcl) (by simp) (by simp) (by simp) _ _ _ hEq
    exact expandLBBranches_noVar p u hnv.1 hnv.2.1 hnv.2.2 cl' hmem2 a ha

private theorem evalAtomWith_varZ {h k : Nat} (n : Nat → Nat) (y z w : Int) (a : DiffAtom h k) :
    evalAtomWith n y z Term.varZ w a ↔ evalAtom n y w a := by
  cases a with
  | diff t1 t2 c =>
    cases t1 <;> cases t2 <;> simp [evalAtomWith, evalAtom, evalTermWith, evalTerm]
  | mod2 t p =>
    cases t <;> simp [evalAtomWith, evalAtom, evalTermWith, evalTerm]

private theorem evalAtomWith_varY {h k : Nat} (n : Nat → Nat) (y z w : Int) (a : DiffAtom h k) :
    evalAtomWith n y z Term.varY w a ↔ evalAtom n w z a := by
  cases a with
  | diff t1 t2 c =>
    cases t1 <;> cases t2 <;> simp [evalAtomWith, evalAtom, evalTermWith, evalTerm]
  | mod2 t p =>
    cases t <;> simp [evalAtomWith, evalAtom, evalTermWith, evalTerm]

theorem elimVarDNF_varZ_sound {h k : Nat} (n : Nat → Nat) (y : Int)
    (d : List (List (DiffAtom h k))) :
    (∃ z : Int, evalDNF n y z d) ↔ evalDNF n y 0 (elimVarDNF Term.varZ d) := by
  constructor
  · rintro ⟨z, cl, hcl, ha⟩
    have ⟨cl', hcl', heval⟩ := (elimVarClause_sound n y 0 Term.varZ cl).mp
      ⟨z, fun a h => (evalAtomWith_varZ n y 0 z a).mpr (ha a h)⟩
    exact ⟨cl', List.mem_flatMap.mpr ⟨cl, hcl, hcl'⟩, heval⟩
  · rintro ⟨cl', hcl', heval⟩
    rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
    have ⟨z, hz⟩ := (elimVarClause_sound n y 0 Term.varZ cl).mpr ⟨cl', hmem, heval⟩
    exact ⟨z, cl, hcl, fun a ha => (evalAtomWith_varZ n y 0 z a).mp (hz a ha)⟩

theorem elimVarDNF_varY_sound {h k : Nat} (n : Nat → Nat)
    (d : List (List (DiffAtom h k))) :
    (∃ y : Int, evalDNF n y 0 d) ↔ evalDNF n 0 0 (elimVarDNF Term.varY d) := by
  constructor
  · rintro ⟨y, cl, hcl, ha⟩
    have ⟨cl', hcl', heval⟩ := (elimVarClause_sound n 0 0 Term.varY cl).mp
      ⟨y, fun a h => (evalAtomWith_varY n 0 0 y a).mpr (ha a h)⟩
    exact ⟨cl', List.mem_flatMap.mpr ⟨cl, hcl, hcl'⟩, heval⟩
  · rintro ⟨cl', hcl', heval⟩
    rcases List.mem_flatMap.mp hcl' with ⟨cl, hcl, hmem⟩
    have ⟨y, hy⟩ := (elimVarClause_sound n 0 0 Term.varY cl).mpr ⟨cl', hmem, heval⟩
    exact ⟨y, cl, hcl, fun a ha => (evalAtomWith_varY n 0 0 y a).mp (hy a ha)⟩

-- ============================================================================
-- 4. Clipping Invariance for Ground DNF and Full ∀y ∃z Theorem
-- ============================================================================

def HasOnlyAnchors {h k : Nat} : DiffAtom h k → Prop
  | .diff (.anchor _) (.anchor _) _ => True
  | .mod2 (.anchor _) _ => True
  | _ => False

def DNFOnlyAnchors {h k : Nat} (d : List (List (DiffAtom h k))) : Prop :=
  ∀ cl ∈ d, ∀ a ∈ cl, HasOnlyAnchors a

theorem onlyAnchors_of_noVarYZ {h k : Nat} {d : List (List (DiffAtom h k))}
    (hY : DNFNoVar Term.varY d) (hZ : DNFNoVar Term.varZ d) :
    DNFOnlyAnchors d := by
  intro cl hcl a ha
  have hy := hY cl hcl a ha
  have hz := hZ cl hcl a ha
  cases a with
  | diff t1 t2 c =>
    cases t1 <;> cases t2 <;> simp_all [AtomNoVar, HasOnlyAnchors]
  | mod2 t p =>
    cases t <;> simp_all [AtomNoVar, HasOnlyAnchors]

theorem clipping_preserves_anchor_atom {h k K C : Nat} (n : Nat → Nat)
    {a : DiffAtom h k} (hOnly : HasOnlyAnchors a) (hBound : AtomBound C a)
    (hK : h + C + 1 ≤ 2 * K) :
    evalAtom n 0 0 a ↔ evalAtom (clipVec K n) 0 0 a := by
  cases a with
  | diff t1 t2 c =>
    cases t1 with
    | anchor α =>
      cases t2 with
      | anchor β =>
        simp only [evalAtom, evalTerm]
        exact clipping_preserves_anchor_diff n α β hK hBound
      | varY => simp [HasOnlyAnchors] at hOnly
      | varZ => simp [HasOnlyAnchors] at hOnly
    | varY => simp [HasOnlyAnchors] at hOnly
    | varZ => simp [HasOnlyAnchors] at hOnly
  | mod2 t p =>
    cases t with
    | anchor α =>
      simp only [evalAtom, evalTerm, clipping_preserves_anchor_mod2 n α]
    | varY => simp [HasOnlyAnchors] at hOnly
    | varZ => simp [HasOnlyAnchors] at hOnly

theorem clipping_preserves_ground_dnf {h k K C : Nat} (n : Nat → Nat)
    {d : List (List (DiffAtom h k))}
    (hOnly : DNFOnlyAnchors d) (hBound : DNFBound C d) (hK : h + C + 1 ≤ 2 * K) :
    evalDNF n 0 0 d ↔ evalDNF (clipVec K n) 0 0 d := by
  constructor
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h => (clipping_preserves_anchor_atom n (hOnly cl hcl a h) (hBound cl hcl a h) hK).mp (ha a h)⟩
  · rintro ⟨cl, hcl, ha⟩
    exact ⟨cl, hcl, fun a h => (clipping_preserves_anchor_atom n (hOnly cl hcl a h) (hBound cl hcl a h) hK).mpr (ha a h)⟩

theorem clipping_forall_exists_iff {h k K : Nat} (n : Nat → Nat)
    (Phi Psi : BExpr h k)
    (hPhiNoZ : ExprNoVar Term.varZ Phi)
    (hPhiB : ExprBound 5 Phi)
    (hPsiB : ExprBound 5 Psi)
    (hK : h + 30 ≤ 2 * K) :
    (∀ y : Int, evalBExpr n y 0 Phi → ∃ z : Int, evalBExpr n y z Psi) ↔
    (∀ y : Int, evalBExpr (clipVec K n) y 0 Phi → ∃ z : Int, evalBExpr (clipVec K n) y z Psi) := by
  let dZ := elimVarDNF Term.varZ (toDNFPos Psi)
  have hdZ_b : DNFBound 13 dZ := by
    have h1 := (bound_toDNF_both hPsiB).1
    have h2 := (elimVarDNF_bound_and_noVar Term.varZ h1).1
    simpa using h2
  have hdZ_noZ : DNFNoVar Term.varZ dZ :=
    (elimVarDNF_bound_and_noVar Term.varZ (bound_toDNF_both hPsiB).1).2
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
  have hBadB : ExprBound 13 badExpr := by
    refine ⟨?_, bound_dnfToBExpr hdZ_b⟩
    have weaken : ∀ {B1 B2 : Nat} {e : BExpr h k}, B1 ≤ B2 → ExprBound B1 e → ExprBound B2 e := by
      intro B1 B2 e hle he
      induction e with
      | tt | ff => trivial
      | atom a => cases a with | diff _ _ _ => simp only [ExprBound, AtomBound] at he ⊢; omega | mod2 _ _ => exact he
      | neg e ih => exact ih he
      | conj e1 e2 ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
      | disj e1 e2 ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
    exact weaken (by omega) hPhiB
  have hBadNoZ : ExprNoVar Term.varZ badExpr := ⟨hPhiNoZ, noVar_dnfToBExpr hdZ_noZ⟩
  let dBad := toDNFPos badExpr
  have hdBadB : DNFBound 14 dBad := (bound_toDNF_both hBadB).1
  have hdBadNoZ : DNFNoVar Term.varZ dBad := (noVar_toDNF_both hBadNoZ).1
  let dGround := elimVarDNF Term.varY dBad
  have hdGroundB : DNFBound 29 dGround := by
    have h2 := (elimVarDNF_bound_and_noVar Term.varY hdBadB).1
    simpa using h2
  have hdGroundNoY : DNFNoVar Term.varY dGround :=
    (elimVarDNF_bound_and_noVar Term.varY hdBadB).2
  have hdGroundNoZ : DNFNoVar Term.varZ dGround :=
    elimVarDNF_keeps_noVar hdBadNoZ
  have hdGroundOnly : DNFOnlyAnchors dGround :=
    onlyAnchors_of_noVarYZ hdGroundNoY hdGroundNoZ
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
  rw [hEquiv n, hEquiv (clipVec K n)]
  exact not_congr (clipping_preserves_ground_dnf n hdGroundOnly hdGroundB hK)

/-- Corollary for `K = h / 2 + 16` when `h` is even (`2 * K = h + 32 >= h + 30`). -/
theorem clipping_half_plus_16_iff {h k : Nat} (n : Nat → Nat)
    (hEven : h % 2 = 0)
    (Phi Psi : BExpr h k)
    (hPhiNoZ : ExprNoVar Term.varZ Phi)
    (hPhiB : ExprBound 5 Phi)
    (hPsiB : ExprBound 5 Psi) :
    (∀ y : Int, evalBExpr n y 0 Phi → ∃ z : Int, evalBExpr n y z Psi) ↔
    (∀ y : Int, evalBExpr (clipVec (h / 2 + 16) n) y 0 Phi →
      ∃ z : Int, evalBExpr (clipVec (h / 2 + 16) n) y z Psi) :=
  clipping_forall_exists_iff n Phi Psi hPhiNoZ hPhiB hPsiB (by omega)

/-- Corollary for conservative `K = h + 16` (`2 * K = 2 * h + 32 >= h + 30`). -/
theorem clipping_full_plus_16_iff {h k : Nat} (n : Nat → Nat)
    (Phi Psi : BExpr h k)
    (hPhiNoZ : ExprNoVar Term.varZ Phi)
    (hPhiB : ExprBound 5 Phi)
    (hPsiB : ExprBound 5 Psi) :
    (∀ y : Int, evalBExpr n y 0 Phi → ∃ z : Int, evalBExpr n y z Psi) ↔
    (∀ y : Int, evalBExpr (clipVec (h + 16) n) y 0 Phi →
      ∃ z : Int, evalBExpr (clipVec (h + 16) n) y z Psi) :=
  clipping_forall_exists_iff n Phi Psi hPhiNoZ hPhiB hPsiB (by omega)

/-- Lifting through finite matching disjunction (`∃ M ∈ Matchings, ...`). -/
theorem exists_matching_clipping_iff {α : Type} (matchings : List α)
    (P Q : α → Prop)
    (hPres : ∀ M ∈ matchings, P M ↔ Q M) :
    (∃ M ∈ matchings, P M) ↔ (∃ M ∈ matchings, Q M) := by
  constructor <;> rintro ⟨M, hM, hPM⟩
  · exact ⟨M, hM, (hPres M hM).mp hPM⟩
  · exact ⟨M, hM, (hPres M hM).mpr hPM⟩

end PairLeaf180

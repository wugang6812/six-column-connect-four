/-
  OddHybridFast.lean
  Bitmask-accelerated kernel verifier for `OddHybridFile` (C-mode, G-mode, and Hybrid G+C
  witness graphs with `frozen`, `pureAir`, `stoneChains`, `gSingleton`, `gPureAir`, `gChain`,
  `castCToG`, and `extCert`).

  Swaps list-based `oddPairLeafCheck` inside `oddConeLeafCheckP` / `oddGLeafCheck` for
  bitmask-accelerated `oddPairLeafCheckPNoB` (~50x faster in the Lean 4 kernel!) and proves
  `OddHybridFile.checkOfBlocksFast → f.check = true`, feeding directly into `OddHybridFile.soundC`
  and `OddHybridFile.soundG` with zero re-proving.

  Includes `CompactHybrid` non-inlining constructors and zero-unfolding `checkBlockFast_join`.
  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddExitGlue

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW
open C4W6OddWin.Shadow

-- ============================================================================
-- 1. Bitmask Leaf Acceleration (`oddPairLeafCheckPNoB`, `oddBoxCheckFast`)
-- ============================================================================

/-- Bitmask-accelerated `OddPairLeaf` check that also enforces `!oddRepFour p false`
    so it unconditionally implies list-based `oddPairLeafCheck p.h p.colsList spec = true`. -/
def oddPairLeafCheckPNoB (p : OddRep) (spec : OddCertSpec) : Bool :=
  !oddRepFour p false && oddPairLeafCheckP p spec

theorem oddPairLeafCheckPNoB_implies_check {p : OddRep} {spec : OddCertSpec}
    (hFit : ∀ c, (p.cols c).len ≤ p.h)
    (hOk : oddPairLeafCheckPNoB p spec = true) :
    oddPairLeafCheck p.h p.colsList spec = true := by
  unfold oddPairLeafCheckPNoB at hOk
  obtain ⟨hNoB, hLeaf⟩ := Bool.and_eq_true_iff.mp hOk
  have hNoBF : oddRepFour p false = false := by
    cases h : oddRepFour p false <;> simp_all
  rcases oddPairLeafCheckP_implies_vblack_or_check hFit hLeaf with hVB | hChk
  · exfalso
    have h4 : Four p.pos false := by
      rw [p.pos_eq_colsToPos, four_window]
      rw [VBlack, hasFour_window] at hVB
      obtain ⟨w, hw⟩ := hVB
      refine ⟨w, fun i => ?_⟩
      obtain ⟨hlt, hst⟩ := (cellIsBlack_iff _ _ _).mp (hw i)
      have hfit := hFit (w.col i)
      simp only [OddRep.colsList, List.length_ofFn] at hlt
      refine ⟨by change w.row i < p.h; omega, ?_⟩
      simp only [colsToPos, colsToAxis, OddRep.colsList, List.length_ofFn, hlt, ↓reduceDIte,
        List.getElem_ofFn] at hst ⊢
      rw [hst]; rfl
    have hT := (oddRepFour_spec p false).mpr h4
    rw [hT] at hNoBF; cases hNoBF
  · exact hChk

/-- Pack a `Col → List Bool` board into `OddRep` via `six` + `listToPacked`. -/
def colsToOddRep (H : Nat) (cols : Col → List Bool) : OddRep :=
  ⟨H, six (listToPacked (cols 0)) (listToPacked (cols 1)) (listToPacked (cols 2))
          (listToPacked (cols 3)) (listToPacked (cols 4)) (listToPacked (cols 5))⟩

theorem colsToOddRep_colsList (H : Nat) (cols : Col → List Bool) :
    (colsToOddRep H cols).colsList = cols := by
  funext c
  have hsix : (colsToOddRep H cols).cols c = listToPacked (cols c) := by
    unfold colsToOddRep
    match c with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  apply List.ext_getElem
  · simp [OddRep.colsList, hsix, listToPacked]
  · intro i h1 h2
    simp only [OddRep.colsList, hsix, listToPacked, List.getElem_ofFn, maskRows_bit]
    have hi : i < (cols c).length := h2
    simp [hi]

private theorem tightVectors_imp {bnd : Nat → Nat} {k off : Nat} {pre : List Nat}
    {f g : (Fin k → Nat) → Bool}
    (hImp : ∀ v, f v = true → g v = true)
    (hOk : tightVectors bnd k off pre f = true) :
    tightVectors bnd k off pre g = true := by
  induction k generalizing off pre with
  | zero =>
    unfold tightVectors at hOk ⊢
    exact hImp _ hOk
  | succ k ih =>
    unfold tightVectors at hOk ⊢
    cases pre with
    | nil =>
      rw [List.all_eq_true] at hOk ⊢
      intro d hd
      exact ih (fun v hv => hImp _ hv) (hOk d hd)
    | cons p ps =>
      by_cases hp : p ≤ bnd off
      · simp only [hp, ↓reduceIte] at hOk ⊢
        exact ih (fun v hv => hImp _ hv) hOk
      · simp [hp]

/-- Fast bitmask-accelerated box check on tight-clipped vectors `[0..oddTightKP]`. -/
def oddBoxCheckFast (p : OddRep) (marks : List Rank) (specs : List OddCertSpec) : Bool :=
  tightVectors (oddTightKP p marks) marks.length 0 [] fun v =>
    let n := Encoding.pad v
    let H := Encoding.ceiling p.h marks.length n 0
    let q := colsToOddRep H (chartColsP p marks n)
    allCols (fun c => Nat.ble (q.cols c).len H) &&
    specs.any (oddPairLeafCheckPNoB q ·)

theorem oddBoxCheckFast_implies {p : OddRep} {marks : List Rank} {specs : List OddCertSpec}
    (hOk : oddBoxCheckFast p marks specs = true) :
    oddBoxCheck p marks specs = true := by
  unfold oddBoxCheckFast at hOk
  unfold oddBoxCheck oddBoxSlice
  refine tightVectors_imp (fun v hv => ?_) hOk
  simp only [Bool.and_eq_true, allCols_iff, Nat.ble_eq, List.any_eq_true] at hv ⊢
  obtain ⟨hFit, spec, hMem, hLeaf⟩ := hv
  refine ⟨spec, hMem, ?_⟩
  have hChk := oddPairLeafCheckPNoB_implies_check hFit hLeaf
  rwa [colsToOddRep_colsList] at hChk

private def rankEqBF (a b : Rank) : Bool := allCols fun c => Nat.beq (a c) (b c)

private def oddFitsPF (p : OddRep) : Bool :=
  (p.h % 2 == 1) && allCols fun c => Nat.ble (p.cols c).len p.h

/-- Fast bitmask-accelerated C-cone leaf checker (implies `oddConeLeafCheckP`). -/
def oddConeLeafCheckFast (p : OddRep) : OddConeCert → Bool
  | .frozen spec =>
    oddFitsPF p && (allowedRanksP p).isEmpty && oddPairLeafCheckPNoB p spec
  | .pureAir spec =>
    oddFitsPF p &&
    allCols (fun c => Nat.ble ((p.cols c).len + 4) p.h) &&
    ((allowedRanksP p).filter (fun z => !rankEqBF z (oddAirRank p.pos))).isEmpty &&
    oddPairLeafCheckPNoB p spec
  | .stoneChains hasAir chains =>
    let air := oddAirRank p.pos
    let stoneCands := (allowedRanksP p).filter (fun z => !rankEqBF z air)
    oddFitsPF p &&
    (hasAir || !allowedCheckP p air) &&
    allChainsCovered (chains.map Prod.fst) stoneCands &&
    chains.all fun (marks, specs) => chartValidP p marks && oddBoxCheckFast p marks specs

theorem oddConeLeafCheckFast_implies {p : OddRep} {cert : OddConeCert}
    (hOk : oddConeLeafCheckFast p cert = true) :
    oddConeLeafCheckP p cert = true := by
  cases cert with
  | frozen spec =>
    unfold oddConeLeafCheckFast at hOk
    unfold oddConeLeafCheckP
    simp only [Bool.and_eq_true] at hOk ⊢
    have hFit : ∀ c, (p.cols c).len ≤ p.h := by
      have hf := hOk.1.1
      unfold oddFitsPF at hf
      simp only [Bool.and_eq_true, allCols_iff, Nat.ble_eq] at hf
      exact hf.2
    exact ⟨hOk.1, oddPairLeafCheckPNoB_implies_check hFit hOk.2⟩
  | pureAir spec =>
    unfold oddConeLeafCheckFast at hOk
    unfold oddConeLeafCheckP
    simp only [Bool.and_eq_true] at hOk ⊢
    have hFit : ∀ c, (p.cols c).len ≤ p.h := by
      have hf := hOk.1.1.1
      unfold oddFitsPF at hf
      simp only [Bool.and_eq_true, allCols_iff, Nat.ble_eq] at hf
      exact hf.2
    exact ⟨hOk.1, oddPairLeafCheckPNoB_implies_check hFit hOk.2⟩
  | stoneChains hasAir chains =>
    unfold oddConeLeafCheckFast at hOk
    unfold oddConeLeafCheckP
    simp only [Bool.and_eq_true, List.all_eq_true] at hOk ⊢
    refine ⟨hOk.1, fun ch hch => ?_⟩
    have h1 := hOk.2 ch hch
    exact ⟨h1.1, oddBoxCheckFast_implies h1.2⟩

/-- Fast bitmask-accelerated G-mode leaf checker (implies `oddGLeafCheck`). -/
def oddGLeafCheckGFast (p : OddRep) (fit : p.GFits) : OddGLeafCert → Bool
  | .gSingleton spec =>
    let b := p.gBoard fit
    (p.h % 2 == 1) &&
    !(List.range (p.h + 1)).any (isClearGBool b) &&
    oddPairLeafCheckPNoB p spec
  | .gPureAir spec =>
    let b := p.gBoard fit
    (p.h % 2 == 1) &&
    allCols (fun c => Nat.ble ((p.cols c).len + 4) p.h) &&
    ((List.range (p.h + 1)).all fun r =>
      !isClearGBool b r || allCols fun c => Nat.ble (p.cols c).len r) &&
    oddPairLeafCheckPNoB p spec
  | .gChain hasAir specPool =>
    let b := p.gBoard fit
    let runs := gStoneRunStarts b
    let marks := runs.map (gCutRank b)
    (p.h % 2 == 1) &&
    (hasAir || ((List.range (p.h + 1)).all fun r =>
      !isClearGBool b r || anyCols fun c => Nat.ble (r + 1) (p.cols c).len)) &&
    chartValidP p marks &&
    oddBoxCheckFast p marks specPool
  | .cCone cert =>
    oddConeLeafCheckFast p cert

def oddGLeafCheckFast (p : OddRep) (cert : OddGLeafCert) : Bool :=
  if h : p.GFits then oddGLeafCheckGFast p h cert else false

theorem oddGLeafCheckFast_implies {p : OddRep} {cert : OddGLeafCert}
    (hOk : oddGLeafCheckFast p cert = true) :
    oddGLeafCheck p cert = true := by
  unfold oddGLeafCheckFast at hOk
  unfold oddGLeafCheck
  split at hOk
  · rename_i hFit
    rw [dite_eq_left hFit]
    cases cert with
    | gSingleton spec =>
      unfold oddGLeafCheckGFast at hOk; unfold oddGLeafCheckG
      simp only [Bool.and_eq_true] at hOk ⊢
      exact ⟨hOk.1, oddPairLeafCheckPNoB_implies_check hFit hOk.2⟩
    | gPureAir spec =>
      unfold oddGLeafCheckGFast at hOk; unfold oddGLeafCheckG
      simp only [Bool.and_eq_true] at hOk ⊢
      exact ⟨hOk.1, oddPairLeafCheckPNoB_implies_check hFit hOk.2⟩
    | gChain hasAir specPool =>
      unfold oddGLeafCheckGFast at hOk; unfold oddGLeafCheckG
      simp only [Bool.and_eq_true] at hOk ⊢
      exact ⟨hOk.1, oddBoxCheckFast_implies hOk.2⟩
    | cCone c =>
      exact oddConeLeafCheckFast_implies hOk
  · cases hOk

-- ============================================================================
-- 2. Fast Parallel Checker on Existing `OddHybridFile` (Zero Soundness Duplication!)
-- ============================================================================

def OddHybridFile.checkPayloadFast (f : OddHybridFile) (n : OddHybridNode) : OddHybridPayload → Bool
  | .oddLeaf cert =>
    n.whiteTurn && oddLiveCheck n.rep &&
    if n.isC then
      match cert with
      | .cCone c => oddConeLeafCheckFast n.rep c
      | _ => false
    else
      oddGLeafCheckFast n.rep cert
  | other => f.checkPayload n other

def OddHybridFile.checkNodeFast (f : OddHybridFile) (n : OddHybridNode) : Bool :=
  (n.isC || decide n.rep.GFits) && f.checkPayloadFast n n.payload

def OddHybridFile.checkRowFast (f : OddHybridFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNodeFast

def OddHybridFile.checkBlockFast (f : OddHybridFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRowFast

def OddHybridFile.BlocksOKFast (f : OddHybridFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlockFast first count = true ∧ f.BlocksOKFast (first + count) rest

private theorem OddHybridFile.checkNodeFast_implies {f : OddHybridFile} {n : OddHybridNode}
    (h : f.checkNodeFast n = true) : f.checkNode n = true := by
  unfold OddHybridFile.checkNodeFast at h
  unfold OddHybridFile.checkNode
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩
  cases hp : n.payload with
  | oddLeaf cert =>
    simp only [hp, OddHybridFile.checkPayloadFast, OddHybridFile.checkPayload, Bool.and_eq_true] at h2 ⊢
    refine ⟨h2.1, ?_⟩
    cases hc : n.isC
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact oddGLeafCheckFast_implies h2.2
    · simp only [hc, ↓reduceIte] at h2 ⊢
      cases cert with
      | cCone c => exact oddConeLeafCheckFast_implies h2.2
      | _ => simp at h2
  | _ =>
    simpa [hp, OddHybridFile.checkPayloadFast] using h2

private theorem OddHybridFile.checkRowFast_implies {f : OddHybridFile} {i : Nat}
    (h : f.checkRowFast i = true) : f.checkRow i = true := by
  obtain ⟨n, hLook, hOk⟩ := (Option.any_eq_true _ _).mp h
  exact (Option.any_eq_true _ _).mpr ⟨n, hLook, f.checkNodeFast_implies hOk⟩

theorem OddHybridFile.checkBlockFast_implies {f : OddHybridFile} {first count : Nat}
    (h : f.checkBlockFast first count = true) : f.checkBlock first count = true := by
  unfold OddHybridFile.checkBlockFast at h
  unfold OddHybridFile.checkBlock
  rw [List.all_eq_true] at h ⊢
  intro i hi
  exact f.checkRowFast_implies (h i hi)

theorem OddHybridFile.checkOfBlocksFast {f : OddHybridFile} (lengths : List Nat)
    (total : f.n ≤ lengths.sum) (parts : f.BlocksOKFast 0 lengths) :
    f.check = true := by
  have toStd : ∀ first ls, f.BlocksOKFast first ls → f.BlocksOK first ls := by
    intro first ls
    induction ls generalizing first with
    | nil => intro _; trivial
    | cons m ms ih =>
      intro ⟨h1, h2⟩
      exact ⟨f.checkBlockFast_implies h1, ih _ h2⟩
  exact f.checkOfBlocks lengths total (toStd 0 lengths parts)

-- ============================================================================
-- 3. Compact Non-Inlining Constructors & Zero-Unfolding `checkBlockFast_join`
-- ============================================================================

namespace CompactHybrid

def c0 : Col := 0
def c1 : Col := 1
def c2 : Col := 2
def c3 : Col := 3
def c4 : Col := 4
def c5 : Col := 5

def rk (r0 r1 r2 r3 r4 r5 : Nat) : Rank := six r0 r1 r2 r3 r4 r5

def sp10 (cs : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := false }
def sp11 (cs a1 b1 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := false }
def sp12 (cs a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def spt0 (cs : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [], allowTiming := true }
def spt1 (cs a1 b1 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1)], allowTiming := true }
def spt2 (cs a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .multiCap, cstar := cs, dcol := 0, pairs := [(a1, b1), (a2, b2)], allowTiming := true }

def sp2a0 (cs d : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def sp2a1 (cs d a1 b1 : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def sp2a2 (cs d a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .stacked2A, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def sp2b0 (cs d : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [], allowTiming := false }
def sp2b1 (cs d a1 b1 : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1)], allowTiming := false }
def sp2b2 (cs d a1 b1 a2 b2 : Col) : OddCertSpec :=
  { kind := .stacked2B, cstar := cs, dcol := d, pairs := [(a1, b1), (a2, b2)], allowTiming := false }

def e0 (m : Col) (vr dst : Nat) : OddHybridEdge := ⟨m, vr, dst, false, [], []⟩
def e1 (m : Col) (vr dst : Nat) : OddHybridEdge := ⟨m, vr, dst, true, [], []⟩
def ec (m : Col) (vr dst : Nat) (mir : Bool) (ms : List Rank) : OddHybridEdge := ⟨m, vr, dst, mir, ms, []⟩
def eg (m : Col) (vr dst : Nat) (mir : Bool) (gs : List Nat) : OddHybridEdge := ⟨m, vr, dst, mir, [], gs⟩

def mkRep (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) : OddRep :=
  ⟨h, six ⟨l0, b0⟩ ⟨l1, b1⟩ ⟨l2, b2⟩ ⟨l3, b3⟩ ⟨l4, b4⟩ ⟨l5, b5⟩⟩

def nT (isC wt : Bool) (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, isC, wt, .blackFour⟩

def nB (isC : Bool) (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (c : Col)
    (es : List OddHybridEdge) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, isC, false, .blackStep c es⟩

def nW (isC : Bool) (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (es : List OddHybridEdge) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, isC, true, .whiteStep es⟩

def nGS (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (sp : OddCertSpec) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, false, true, .oddLeaf (.gSingleton sp)⟩

def nGA (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (sp : OddCertSpec) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, false, true, .oddLeaf (.gPureAir sp)⟩

def nGC (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (hasAir : Bool)
    (sps : List OddCertSpec) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, false, true, .oddLeaf (.gChain hasAir sps)⟩

def nCF (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (sp : OddCertSpec) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, true, true, .oddLeaf (.cCone (.frozen sp))⟩

def nCA (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (sp : OddCertSpec) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, true, true, .oddLeaf (.cCone (.pureAir sp))⟩

def nCS (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat) (hasAir : Bool)
    (chs : List (List Rank × List OddCertSpec)) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, true, true, .oddLeaf (.cCone (.stoneChains hasAir chs))⟩

def nCast (wt : Bool) (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (dst : Nat) (mir : Bool) (gs : List Nat) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, true, wt, .castCToG dst mir gs⟩

def nExt (isC wt : Bool) (h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5 : Nat)
    (idx : Nat) (mir : Bool) : OddHybridNode :=
  ⟨mkRep h l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5, isC, wt, .extCert idx mir⟩

theorem checkBlockFast_append {f : OddHybridFile} {first m1 m2 : Nat}
    (h1 : f.checkBlockFast first m1 = true) (h2 : f.checkBlockFast (first + m1) m2 = true) :
    f.checkBlockFast first (m1 + m2) = true := by
  unfold OddHybridFile.checkBlockFast at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  have hlim := List.mem_range'_1.mp hi
  by_cases hlt : i < first + m1
  · exact h1 i (List.mem_range'_1.mpr ⟨hlim.1, hlt⟩)
  · exact h2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- Zero-unfolding fast block combiner for `OddHybridFile`. -/
theorem checkBlockFast_join {f : OddHybridFile} {first m1 m2 first2 m : Nat}
    (hfirst : first + m1 = first2) (hm : m1 + m2 = m)
    (h1 : f.checkBlockFast first m1 = true) (h2 : f.checkBlockFast first2 m2 = true) :
    f.checkBlockFast first m = true := by
  subst hfirst; subst hm; exact checkBlockFast_append h1 h2

end CompactHybrid

end C4W6OddWin

/-
  OddConeSoundness.lean
  Self-contained C-cone witness graph verifier and soundness proof for All-Odd-Heights
  6-Column Connect Four First-Player (Black) Forced Win (`BWin`).

  Features:
  - Reuses packed `OddRep`, `variantsListP`, `walkCheckP`, `oddRepFour`, `oddLiveCheck`,
    `oddFreeP`, `orientOddRep`, `sameOddRepP`, and `oddConeLeafCheckP` from `OddClipping.lean`.
  - Balanced binary `RowTree OddNode n` with `checkBlock` / `BlocksOK` / `checkOfBlocks`
    for parallel compilation across split witness files.
  - Supports all 5 node payloads:
      * `blackFour` (terminal Black 4-in-a-row without White 4-in-a-row)
      * `oddConeLeaf cert` (full SW C-cone leaf via `oddConeLeafCheckP`: frozen, pureAir, stoneChains)
      * `extCert idx mirrored` (modular stitching of separately proved C-cone subtrees)
      * `blackStep move edges` (`whiteTurn = false`, OR-node)
      * `whiteStep edges` (`whiteTurn = true`, AND-node)
  - Proves `OddConeFile.soundC` via strong induction on `holes r`, soundly allowing
    back-edges / cycles in the C-cone witness graph.
  - Includes a `decide +kernel` pilot test exercising direct edges, repaired (stretched) edges,
    a cyclic back-edge with non-empty `cMarks`, mirror flips, `oddConeLeaf`, `extCert`,
    and `checkBlock` / `checkOfBlocks`.

  Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

import OddClipping

namespace C4W6OddWin

open PairLeaf180
open PairLeaf180.SW

-- ============================================================================
-- 1. Balanced Binary Lookup Tree (`RowTree`)
-- ============================================================================

/-- Balanced binary lookup tree indexed by `0 .. n - 1` for `O(log n)` kernel lookup. -/
inductive RowTree (α : Type) : Nat → Type where
  | empty : RowTree α 0
  | single (x : α) : RowTree α 1
  | fork {l r : Nat} (left : RowTree α l) (right : RowTree α r) : RowTree α (l + r)

def RowTree.lookup {α : Type} : {n : Nat} → RowTree α n → Nat → Option α
  | _, .empty, _ => none
  | _, .single x, 0 => some x
  | _, .single _, _ + 1 => none
  | _, .fork (l := l) left right, i =>
    if i < l then left.lookup i else right.lookup (i - l)

theorem RowTree.lookup_lt {α : Type} : ∀ {n : Nat} {t : RowTree α n} {i : Nat} {x : α},
    t.lookup i = some x → i < n
  | _, .empty, _, _, h => by cases h
  | _, .single _, 0, _, _ => Nat.zero_lt_one
  | _, .single _, _ + 1, _, h => by cases h
  | _, .fork (l := l) left right, i, x, h => by
    unfold RowTree.lookup at h
    by_cases hi : i < l
    · rw [ite_eq_left hi] at h
      exact Nat.lt_of_lt_of_le (lookup_lt h) (Nat.le_add_right l _)
    · rw [ite_eq_right hi] at h
      have hr := lookup_lt h
      omega

-- ============================================================================
-- 2. C-Cone Witness Graph Data Structures
-- ============================================================================

/-- Edge from variant `vr` of playing column `move` to destination node `dst`,
    optionally mirrored, replaying SW cut ranks `cMarks` from `orientOddRep dst.rep mirrored`
    to the variant. -/
structure OddEdge where
  move : Col
  vr : Nat
  dst : Nat
  mirrored : Bool := false
  cMarks : List Rank := []

/-- Node payload in a C-cone witness graph for Black's forced win (`BWin`). -/
inductive OddPayload where
  | blackFour
  | oddConeLeaf (cert : OddConeCert)
  | extCert (idx : Nat) (mirrored : Bool)
  | blackStep (move : Col) (edges : List OddEdge)
  | whiteStep (edges : List OddEdge)

structure OddNode where
  rep : OddRep
  whiteTurn : Bool
  payload : OddPayload

structure OddConeFile where
  n : Nat
  nodes : RowTree OddNode n
  extCerts : Array (Bool × OddRep) := #[]

/-- Soundness assumption for externally certified C-cone subtrees stitched via `extCert`. -/
abbrev ExtOddCertsSound (xs : Array (Bool × OddRep)) : Prop :=
  ∀ (i : Nat) (e : Bool × OddRep), xs[i]? = some e → ∀ r, Cone e.2.pos r → BWin e.1 r

@[simp] theorem extOddCertsSound_empty : ExtOddCertsSound #[] := by
  intro i e h
  simp at h

-- ============================================================================
-- 3. Orientation & Cone Transport Helpers
-- ============================================================================

private theorem oriented_bwin (t : Bool) (p : Pos) (mir : Bool) :
    BWin t (oriented p mir) ↔ BWin t p := by
  cases mir
  · exact Iff.rfl
  · exact mirror_bwin t p

private theorem oriented_holes (p : Pos) (mir : Bool) : holes (oriented p mir) = holes p := by
  cases mir
  · rfl
  · let f (c : Col) := p.h + 1 - (p.col c).top
    change f 5 + f 4 + f 3 + f 2 + f 1 + f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    omega

private theorem oriented_cone_dest {p q r : Pos} {mir : Bool}
    (hWalk : Cone (oriented p mir) q) (hTail : Cone q r) :
    Cone p (oriented r mir) := by
  have hBoth := cone_trans hWalk hTail
  cases mir with
  | false => exact hBoth
  | true =>
    simpa only [oriented, ↓reduceIte, mirror_invol] using (mirror_cone _ _).mpr hBoth

-- ============================================================================
-- 4. Kernel-Computable Checker (`checkNode`, `checkRow`, `checkBlock`, `check`)
-- ============================================================================

def OddConeFile.edgeCheck (f : OddConeFile) (n : OddNode) (q : OddRep) (e : OddEdge) : Bool :=
  (f.nodes.lookup e.dst).any fun d =>
    (d.whiteTurn == !n.whiteTurn) && walkCheckP q (orientOddRep d.rep e.mirrored) e.cMarks

private def checkFan (test : OddRep → OddEdge → Bool) (c : Col) :
    Nat → List OddRep → List OddEdge → Bool
  | _, [], [] => true
  | vr, q :: qs, e :: es =>
    (e.move == c && e.vr == vr && test q e) && checkFan test c (vr + 1) qs es
  | _, _, _ => false

private theorem checkFan_covered {test c vr qs es} (ok : checkFan test c vr qs es = true) :
    ∀ q ∈ qs, ∃ e, test q e = true := by
  induction qs generalizing vr es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨e, (Bool.and_eq_true_iff.mp one).2⟩
      · exact ih rest q later

/-- Structural insertion keeps already-numbered edge lists linear in kernel replay. -/
private def insertEdge (e : OddEdge) : List OddEdge → List OddEdge
  | [] => [e]
  | a :: es => if e.vr ≤ a.vr then e :: a :: es else a :: insertEdge e es

def OddConeFile.checkMove (f : OddConeFile) (n : OddNode) (c : Col)
    (edges : List OddEdge) : Bool :=
  checkFan (f.edgeCheck n) c 0 (variantsListP n.rep c n.whiteTurn)
    (edges.foldr insertEdge [])

def OddConeFile.whiteColumn (f : OddConeFile) (n : OddNode)
    (edges : List OddEdge) (c : Col) : Bool :=
  let es := edges.filter (fun e => e.move == c)
  if oddFreeP n.rep c then f.checkMove n c es else es.isEmpty

def OddConeFile.checkPayload (f : OddConeFile) (n : OddNode) : OddPayload → Bool
  | .blackFour =>
    oddRepFour n.rep false && !oddRepFour n.rep true
  | .oddConeLeaf cert =>
    n.whiteTurn && oddLiveCheck n.rep && oddConeLeafCheckP n.rep cert
  | .extCert idx mir =>
    f.extCerts[idx]?.any fun e =>
      (n.whiteTurn == e.1) && sameOddRepP n.rep (orientOddRep e.2 mir)
  | .blackStep c edges =>
    !n.whiteTurn && oddLiveCheck n.rep && oddFreeP n.rep c && f.checkMove n c edges
  | .whiteStep edges =>
    n.whiteTurn && oddLiveCheck n.rep && allCols fun c => f.whiteColumn n edges c

def OddConeFile.checkNode (f : OddConeFile) (n : OddNode) : Bool :=
  f.checkPayload n n.payload

def OddConeFile.checkRow (f : OddConeFile) (i : Nat) : Bool :=
  (f.nodes.lookup i).any f.checkNode

def OddConeFile.checkBlock (f : OddConeFile) (first count : Nat) : Bool :=
  (List.range' first count).all f.checkRow

def OddConeFile.check (f : OddConeFile) : Bool :=
  f.checkBlock 0 f.n

/-- Right-nested conjunction of independently decided row-block proofs. -/
def OddConeFile.BlocksOK (f : OddConeFile) (first : Nat) : List Nat → Prop
  | [] => True
  | count :: rest => f.checkBlock first count = true ∧ f.BlocksOK (first + count) rest

theorem OddConeFile.block_checked {f : OddConeFile} (first count : Nat)
    (pass : f.checkBlock first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first + count) :
    f.checkRow i = true :=
  List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨lo, hi⟩)

theorem OddConeFile.checkOfBlocks {f : OddConeFile} (lengths : List Nat)
    (total : f.n ≤ lengths.sum) (parts : f.BlocksOK 0 lengths) :
    f.check = true := by
  have rows {first ns} (blocks : f.BlocksOK first ns) {i} (lo : first ≤ i) (hi : i < first + ns.sum) :
      f.checkRow i = true := by
    induction ns generalizing first with
    | nil => simp at hi; omega
    | cons m ms ih =>
      by_cases here : i < first + m
      · exact block_checked _ _ blocks.1 lo here
      · simp only [List.sum_cons] at hi
        exact ih blocks.2 (by omega) (by omega)
  apply List.all_eq_true.mpr
  intro i mem
  have limits := List.mem_range'_1.mp mem
  exact rows parts (by omega) (by omega)

-- ============================================================================
-- 5. Main Soundness Theorem (`OddConeFile.soundC`)
-- ============================================================================

private theorem OddConeFile.row_pass {f : OddConeFile} (ok : f.check = true) {i n}
    (row : f.nodes.lookup i = some n) : f.checkNode n = true := by
  have hi := RowTree.lookup_lt row
  have h := block_checked 0 f.n ok (i := i) (Nat.zero_le i) (by omega)
  simpa only [checkRow, row, Option.any_some] using h

private theorem OddConeFile.move_child {f : OddConeFile} {n c es r}
    (ok : f.checkMove n c es = true)
    (path : Cone n.rep.pos r) (legal : Free r c) :
    ∃ j d mir, f.nodes.lookup j = some d ∧ d.whiteTurn = !n.whiteTurn ∧
      Cone d.rep.pos (oriented (play r c n.whiteTurn) mir) := by
  obtain ⟨v, hv, hTail⟩ := move_transfer_bprime n.whiteTurn n.rep.pos_stacks path legal
  obtain ⟨q, hqMem, hqPos⟩ := mem_variantsListP.mpr hv
  obtain ⟨e, hEdge⟩ := checkFan_covered ok q hqMem
  obtain ⟨d, hRow, hBoth⟩ := (Option.any_eq_true _ _).mp hEdge
  obtain ⟨hTurn, hWalk⟩ := Bool.and_eq_true_iff.mp hBoth
  have hConeWalk : Cone (oriented d.rep.pos e.mirrored) v := by
    rw [← orientOddRep_pos, ← hqPos]
    exact walkCheckP_sound hWalk
  exact ⟨e.dst, d, e.mirrored, hRow, beq_iff_eq.mp hTurn, oriented_cone_dest hConeWalk hTail⟩

private theorem OddConeFile.winAt {f : OddConeFile} (ok : f.check = true)
    (ext : ExtOddCertsSound f.extCerts) (k : Nat) :
    ∀ i n, f.nodes.lookup i = some n → ∀ r, holes r = k →
      Cone n.rep.pos r → BWin n.whiteTurn r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i n row r hk path
    have payload : f.checkPayload n n.payload = true := row_pass ok row
    have child (c : Col) (es : List OddEdge) (passed : f.checkMove n c es = true)
        (legal : Free r c) : BWin (!n.whiteTurn) (play r c n.whiteTurn) := by
      obtain ⟨j, d, m, hj, turn, link⟩ := move_child passed path legal
      have hDec := holes_play legal n.whiteTurn
      have hSmaller : holes (oriented (play r c n.whiteTurn) m) < k := by
        rw [oriented_holes]; omega
      have win := ih _ hSmaller j d hj _ rfl link
      exact (oriented_bwin _ _ m).mp (turn ▸ win)
    cases kind : n.payload with
    | blackFour =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨hb, hw⟩ := payload
      exact .terminal ((four_cone path false).mpr ((oddRepFour_spec _ _).mp hb))
        (fun white => by simp [(oddRepFour_spec _ _).mpr ((four_cone path true).mp white)] at hw)
    | oddConeLeaf cert =>
      simp only [kind, checkPayload, Bool.and_eq_true] at payload
      obtain ⟨⟨hTurn, hLive⟩, hLeaf⟩ := payload
      rw [hTurn]
      exact oddConeLeafCheckP_sound ((oddLiveCheck_iff _).mp hLive) hLeaf r path
    | extCert idx mir =>
      simp only [kind, checkPayload] at payload
      obtain ⟨e, hFound, hBoth⟩ := (Option.any_eq_true _ _).mp payload
      obtain ⟨hTurn, hSame⟩ := Bool.and_eq_true_iff.mp hBoth
      have hPosEq : n.rep.pos = oriented e.2.pos mir :=
        (sameOddRepP_iff.mp hSame).trans (orientOddRep_pos e.2 mir)
      have hConeExt : Cone e.2.pos (oriented r mir) :=
        oriented_cone_dest (Cone.base (oriented e.2.pos mir)) (hPosEq ▸ path)
      have hWin := ext idx e hFound (oriented r mir) hConeExt
      rw [beq_iff_eq.mp hTurn]
      exact (oriented_bwin _ _ mir).mp hWin
    | blackStep c edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, Bool.not_eq_true'] at payload
      obtain ⟨⟨⟨hTurn, hLive⟩, hFree⟩, hEdgesOk⟩ := payload
      have hLegal : Free r c := (free_cone path c).mpr ((oddFreeP_iff _ _).mp hFree)
      rw [hTurn]
      apply BWin.black (live_cone path ((oddLiveCheck_iff _).mp hLive)) c hLegal
      simpa only [hTurn, Bool.not_false] using child c edges hEdgesOk hLegal
    | whiteStep edges =>
      simp only [kind, checkPayload, Bool.and_eq_true, allCols_iff] at payload
      obtain ⟨⟨hTurn, hLive⟩, hAllCols⟩ := payload
      rw [hTurn]
      apply BWin.white (live_cone path ((oddLiveCheck_iff _).mp hLive))
      intro c hLegal
      have hFree : oddFreeP n.rep c = true := (oddFreeP_iff _ _).mpr ((free_cone path c).mp hLegal)
      have hPassed := hAllCols c
      simp only [whiteColumn, hFree, ↓reduceIte] at hPassed
      simpa only [hTurn, Bool.not_true] using child c _ hPassed hLegal

/-- Main C-Cone Witness Graph Soundness Theorem for Black's Forced Win (`BWin`).
    Every node `n` in a checked `OddConeFile` certifies `BWin n.whiteTurn r` for ALL
    concrete positions `r` in the infinite SW cone `Cone n.rep.pos r`. -/
theorem OddConeFile.soundC {f : OddConeFile} (ok : f.check = true)
    (ext : ExtOddCertsSound f.extCerts) {i : Nat} {n : OddNode}
    (row : f.nodes.lookup i = some n) {r : Pos} (path : Cone n.rep.pos r) :
    BWin n.whiteTurn r :=
  winAt ok ext _ i n row r rfl path

-- ============================================================================
-- 6. Kernel-Verified Pilot Tests (`decide +kernel`)
-- ============================================================================

namespace OddConePilot

/-
  Pilot 1: Cyclic C-cone witness graph at odd height 13 exercising:
  - Direct move edges (`vr = 0`)
  - Repaired (stretched) move edges (`vr = 1`)
  - Genuine cyclic back-edge (`node 0 → node 2 → node 0`) with non-empty `cMarks = [[2,2,2,2,2,2]]`
  - Mirror flips (`mirrored = true`) on both the forward and back edges of the cycle
  - `checkBlock`, `BlocksOK`, and `checkOfBlocks`
-/

-- Alternating column bitmasks:
-- `bw13` = 0b1010101010101 = 5461 (len 13, B at even rows, W at odd rows)
-- `wb13` = 0b0101010101010 = 2730 (len 13, W at even rows, B at odd rows)
-- `wb12` = 0b101010101010  = 2730 (len 12, W at even rows, B at odd rows)
-- `wb8`  = 0b10101010      = 170  (len 8,  W at even rows, B at odd rows)
private def p0 : OddRep :=
  ⟨13, six ⟨8, 170⟩ ⟨13, 5461⟩ ⟨13, 5461⟩ ⟨13, 5461⟩ ⟨12, 2730⟩ ⟨13, 2730⟩⟩

private def kStone : Rank := six 2 2 2 2 2 2
private def kMix : Rank := six 10 2 2 2 2 2

private def p1 : OddRep := playOddRep p0 0 true
private def v1 : OddRep := playOddRep (stretchOddRep p0 kMix) 0 true
private def p4 : OddRep := playOddRep p0 4 true
private def p1Win : OddRep := playOddRep p1 4 false
private def p4Win0 : OddRep := playOddRep p4 0 false
private def p4Win1 : OddRep := playOddRep (stretchOddRep p4 kMix) 0 false

private def pilotFile : OddConeFile :=
  ⟨7,
    .fork
      (.fork
        (.fork (.single ⟨p0, true, .whiteStep [
            ⟨0, 0, 1, false, []⟩,
            ⟨0, 1, 2, true, []⟩,
            ⟨4, 0, 3, false, []⟩]⟩)
          (.single ⟨p1, false, .blackStep 4 [⟨4, 0, 4, false, []⟩]⟩))
        (.fork
          (.single ⟨mirrorOddRep v1, false, .blackStep 5 [⟨5, 0, 0, true, [kStone]⟩]⟩)
          (.single ⟨p4, false, .blackStep 0 [
            ⟨0, 0, 5, false, []⟩,
            ⟨0, 1, 6, false, []⟩]⟩)))
      (.fork
        (.single ⟨p1Win, true, .blackFour⟩)
        (.fork (.single ⟨p4Win0, true, .blackFour⟩)
          (.single ⟨p4Win1, true, .blackFour⟩))),
    #[]⟩

private theorem pilot_block0 : pilotFile.checkBlock 0 2 = true := by decide +kernel
private theorem pilot_block1 : pilotFile.checkBlock 2 2 = true := by decide +kernel
private theorem pilot_block2 : pilotFile.checkBlock 4 3 = true := by decide +kernel

theorem pilot_checked : pilotFile.check = true :=
  OddConeFile.checkOfBlocks [2, 2, 3] (by decide +kernel)
    ⟨pilot_block0, pilot_block1, pilot_block2, trivial⟩

theorem pilot_root_cone_bwin : ∀ r, Cone p0.pos r → BWin true r :=
  fun _ path => pilotFile.soundC pilot_checked extOddCertsSound_empty (i := 0) rfl path

theorem pilot_root_bwin : BWin true p0.pos :=
  pilot_root_cone_bwin p0.pos (Cone.base p0.pos)

/-
  Pilot 2: All 3 `oddConeLeaf` cone classes (`.frozen`, `.pureAir`, `.stoneChains`)
  + `extCert` modular stitching (mirrored!) verified via `decide +kernel`.
-/

private def leafSpec : OddCertSpec :=
  { kind := .multiCap, cstar := 0, pairs := [], dcol := 0, allowTiming := false }

-- Frozen leaf (height 7, `allowedRanksP = []`, `bstar = 5` in col 0, live):
-- col 0 = `W,B,W,B` (`len 4, 10`), cols 1..5 full of length 7 with `(1,5)=(2,5)=(3,5)=B`
-- and row 4 = `(_, B, B, W, W, B)`.
private def leafFrozen : OddRep :=
  ⟨7, six ⟨4, 10⟩ ⟨7, 53⟩ ⟨7, 53⟩ ⟨7, 42⟩ ⟨7, 74⟩ ⟨7, 85⟩⟩

-- Pure-Air leaf (height 7, only `oddAirRank` allowed, `len + 4 ≤ 7`, Kind 1 `cstar = 3`, `pairs = [(0,1),(2,5)]`):
private def leafPureAir : OddRep :=
  ⟨7, six ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 3⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩⟩

private def pureAirSpec : OddCertSpec :=
  { kind := .multiCap, cstar := 3, pairs := [(0, 1), (2, 5)], dcol := 0, allowTiming := false }

-- Stone-Chain leaf (height 9, `allowedRanksP = [kStone]`, `oddTightKP = 6`, Kind 1 `cstar = 0`, live):
-- Rows 0..5 alternate with no-4 pattern `(W,B), (B,W), (B,W), (W,B), (W,B), (B,W)`.
-- Top rows 6..8 on cols 1..5 give static odd0 Black threat at row 7 in col 0 (`(1,7)=(2,7)=(3,7)=B`),
-- while row 6 is `(_, B, B, W, W, B)` so White playing `(0, 6)` creates no 4-in-a-row.
private def leafStone : OddRep :=
  ⟨9, six ⟨6, 42⟩ ⟨9, 213⟩ ⟨9, 213⟩ ⟨9, 170⟩ ⟨9, 298⟩ ⟨9, 341⟩⟩

private def stitchFile : OddConeFile :=
  ⟨4,
    .fork
      (.fork
        (.single ⟨leafFrozen, true, .oddConeLeaf (.frozen leafSpec)⟩)
        (.single ⟨leafPureAir, true, .oddConeLeaf (.pureAir pureAirSpec)⟩))
      (.fork
        (.single ⟨leafStone, true, .oddConeLeaf (.stoneChains false [([kStone], [leafSpec])])⟩)
        (.single ⟨mirrorOddRep p0, true, .extCert 0 true⟩)),
    #[(true, p0)]⟩

private theorem stitch_checked : stitchFile.check = true := by decide +kernel

private theorem stitch_ext_sound : ExtOddCertsSound stitchFile.extCerts := by
  intro i e h r path
  match i with
  | 0 =>
    have he : (true, p0) = e := by simpa [stitchFile] using h
    subst he
    exact pilot_root_cone_bwin r path
  | _ + 1 =>
    simp [stitchFile] at h

theorem stitch_frozen_cone_bwin : ∀ r, Cone leafFrozen.pos r → BWin true r :=
  fun _ path => stitchFile.soundC stitch_checked stitch_ext_sound (i := 0) rfl path

theorem stitch_pureAir_cone_bwin : ∀ r, Cone leafPureAir.pos r → BWin true r :=
  fun _ path => stitchFile.soundC stitch_checked stitch_ext_sound (i := 1) rfl path

theorem stitch_stone_cone_bwin : ∀ r, Cone leafStone.pos r → BWin true r :=
  fun _ path => stitchFile.soundC stitch_checked stitch_ext_sound (i := 2) rfl path

theorem stitch_mirrored_ext_bwin : ∀ r, Cone (mirrorOddRep p0).pos r → BWin true r :=
  fun _ path => stitchFile.soundC stitch_checked stitch_ext_sound (i := 3) rfl path

end OddConePilot

end C4W6OddWin

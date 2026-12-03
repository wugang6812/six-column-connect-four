import W3Freeze2D
import ConeSplit
import BO634Cone
import MidCutCheckIO
import MidCutTableExt
import MidCut2CheckIO

/-!
# Middle-cut transfer, part 13: tables with EXT rows (Boolean checker for `table_ext_sound`)

A table in Layer 0's style (`SWTable`: PairLeaf leaves, Black nodes, White replies, links into the rows through
`linkCheck`) with one more kind of Black row: **EXT rows**, positions whose whole official cone is won by a middle-cut
certificate.  An EXT row carries its proof:
* `cert2 f`     — a certificate of the second checker version (`cert_cone_win2`),
* `cert3 f b`   — a certificate with FREEZE answers plus the fixed-height base certificate of its root (`cert_cone_win3`),
* `rigid b`     — a position without allowed ranks (its cone is the position itself) plus a fixed-height certificate
                  (`cert_base`).
`XTable.check t = true` gives `TableSpecExt` (`XTable.tableSpecExt`), hence by `table_ext_sound` White wins the whole
cone of every Black and every White row (`XTable.sound`).

Differences to Layer 0's `SWTable.check` (which is frozen and partly private): Position-level instead of packed
evaluation, and every variant only has to match **some** listed edge (no positional zip).  Leaves are checked by
`coneB` (forced-window criterion, then the chart witness), with no stored `LeafCert`.
-/

namespace PairLeaf180.MidCut.XTable

open SW
open Complete (Represented posToBoard6)
open AllEven (Rep repCheck repFour repFour_spec Link linkCheck link_ok variantsList mem_variantsList allowedRanks
  mem_allowedRanks play_preserves_stack)
open Check
open TableExt (TableSpecExt table_ext_sound)

/-! ## EXT proofs -/

inductive DirectProof where
  | cert2 (f : CertFile)
  | air (offset : Nat) (f : CertFile)
  | grid (a b : Nat) (f : MidCut2.Cert2File)
  | cert3 (f base : CertFile)
  | rigid (base : CertFile)
  | freeze2d (f : MidCut2.Cert2File) (base : CertFile)
  | cert2d (f : MidCut2.Cert2File)
  /-- proof by reference (assembly tables): never accepted by `directOK`; used with `XTable.sound_assuming` -/
  | paired
  | ladder (H n : Nat)
  | ref (label : String)

def rootEntry (f : CertFile) : Entry := f.cert.entries[f.root]!
def rootPos (f : CertFile) : Pos := wordsPos f.cert.H (rootEntry f).words

theorem rootEntry_mem {f : CertFile} (h : f.root < f.cert.entries.size) : rootEntry f ∈ f.cert.entries.toList := by
  unfold rootEntry
  rw [getElem!_pos f.cert.entries f.root h]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

/-- At zero fill, undeclared and parked root cuts leave the column contents unchanged. -/
def airCuts (n : Entry) : Bool :=
  allCols fun c => match n.cuts c with
    | none => true
    | some (r, _, _) => decide ((n.words c).length = r)

theorem air_image {H j : Nat} {n : Entry} (flat : airCuts n = true) :
    img j (wordsPos H n.words) n.cuts zeroFill = wordsPos (H + 2*j) n.words := by
  apply Pos.ext
  · rfl
  · funext c
    rw [img_col]
    have atc := allCols_iff.mp flat c
    cases h : n.cuts c with
    | none => exact imgCol_none h
    | some t =>
      obtain ⟨r, p0, p1⟩ := t
      have len : (n.words c).length = r := by simpa [h] using atc
      simp [imgCol, fillOf, h, wordsPos_top, len, zeroFill, imgAxis_zero]
      rfl

def noRootCuts (n : Entry) : Entry := {n with cuts := fun _ => none}

/-- Bind an all-air official cone at a higher height to levels of a checked lower-height policy. -/
def airOK (p : Pos) (offset : Nat) (f : CertFile) : Bool :=
  decide (1 ≤ f.J) && decide (f.root < f.cert.entries.size) && !(rootEntry f).leaf &&
  certB2 f.cert f.J && airCuts (rootEntry f) &&
  rootB (f.cert.H + 2*offset) (noRootCuts (rootEntry f)) &&
  samePosB (wordsPos (f.cert.H + 2*offset) (rootEntry f).words) p

theorem airOK_sound {p : Pos} {offset : Nat} {f : CertFile} (sp : ∀ c, Stack (p.col c))
    (ok : airOK p offset f = true) : ∀ r, Cone p r → WWin false r := by
  simp only [airOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨hJ, hr⟩, nonleaf⟩, checked⟩, flat⟩, official⟩, bound⟩ := ok
  let n := rootEntry f
  have bn : f.cert.BN (wordsPos f.cert.H n.words) n.cuts :=
    ⟨n, rootEntry_mem hr, nonleaf, rfl, rfl⟩
  have wins (j : Nat) : WWin false (wordsPos (f.cert.H + 2*j) n.words) := by
    have fill : FillOK j (wordsPos f.cert.H n.words) n.cuts zeroFill :=
      ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
    have win := cert_levels2 hJ checked j _ _ _ bn fill
    rwa [air_image flat] at win
  rw [← samePosB_spec (wordsPos_stack _ _) sp bound]
  obtain ⟨a, uniq, rok⟩ := rootB_spec official
  intro r path
  obtain ⟨j, eq⟩ := leaf_cone_eq (wordsPos_stack _ _) uniq rok r path
  have nf : airCuts (noRootCuts n) = true := by
    apply allCols_iff.mpr
    intro c
    rfl
  rw [eq, air_image nf]
  change WWin false (wordsPos (f.cert.H + 2*offset + 2*j) n.words)
  simpa only [Nat.mul_add, Nat.add_assoc] using wins (offset+j)


open MidCut2

/-- Insertions of the same periodic pair at the same cut compose by addition. -/
theorem axis_insert_add (s : Axis) (r : Nat) (p0 p1 : Bool) (a i : Nat) :
    imgAxis (imgAxis s r p0 p1 a) r p0 p1 i = imgAxis s r p0 p1 (a+i) := by
  apply Axis.ext
  · simp [imgAxis, Nat.mul_add, Nat.add_assoc]
  · funext y
    by_cases l : y ≤ r
    · simp [imgAxis, l]
    by_cases f : y ≤ r + 2*i
    · have t : y ≤ r + 2*(a+i) := by omega
      simp [imgAxis, l, f, t]
    have moved : ¬ y - 2*i ≤ r := by omega
    by_cases m : y - 2*i ≤ r + 2*a
    · have t : y ≤ r + 2*(a+i) := by omega
      have par : (y - 2*i - r) % 2 = (y-r) % 2 := by omega
      have t' : y ≤ r + 2*a + 2*i := by omega
      simp [imgAxis, l, f, t, t', pairCell, par]
    · have t : ¬ y ≤ r + 2*(a+i) := by omega
      have e : y - 2*i - 2*a = y - 2*(a+i) := by omega
      have t' : ¬ y ≤ r + 2*a + 2*i := by omega
      simp [imgAxis, l, f, t, t', e]

def shiftGrid (S : Static2) (a b : Nat) (p : Pos) : Pos :=
  ⟨p.h + 2*(a+b), fun c => insOpt (S.sa c) a (p.col c)⟩

theorem shiftGrid_add (S : Static2) (i j a b : Nat) (p : Pos) :
    shiftGrid S i j (shiftGrid S a b p) = shiftGrid S (a+i) (b+j) p := by
  apply Pos.ext
  · simp [shiftGrid]; omega
  · funext c
    change insOpt (S.sa c) i (insOpt (S.sa c) a _) = insOpt (S.sa c) (a+i) _
    cases h : S.sa c with
    | none => rfl
    | some v => obtain ⟨r,p0,p1⟩ := v; exact axis_insert_add _ _ _ _ _ _

def gridRootB (S : Static2) (p : Pos) : Bool :=
  match allowedRanks p with
  | [x] => rootOK2B S p (fun _ => none) x x
  | [x,y] => (belowB x y && rootOK2B S p (fun _ => none) x y) ||
      (belowB y x && rootOK2B S p (fun _ => none) y x)
  | _ => false

theorem gridRootB_spec {S : Static2} {p : Pos} (ok : gridRootB S p = true) :
    ∃ x y, (∀ k, Allowed p k ↔ k=x ∨ k=y) ∧ Below x y ∧ RootOK2 S p (fun _ => none) x y := by
  unfold gridRootB at ok
  split at ok
  · rename_i x hx
    refine ⟨x,x,fun k => ?_,fun _ => Nat.le_refl _,rootOK2B_spec ok⟩
    rw [← mem_allowedRanks,hx]; simp
  · rename_i x y hxy
    simp only [Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with ⟨bl,ro⟩|⟨bl,ro⟩
    · refine ⟨x,y,fun k => ?_,belowB_spec bl,rootOK2B_spec ro⟩
      rw [← mem_allowedRanks,hxy]; simp
    · refine ⟨y,x,fun k => ?_,belowB_spec bl,rootOK2B_spec ro⟩
      rw [← mem_allowedRanks,hxy]; simp; exact Or.comm
  · contradiction

def singleGridRootB (p : Pos) (cs : CutState) : Bool :=
  match allowedRanks p with
  | [x] => rootOKB p cs x
  | _ => false

theorem singleGridRootB_spec {p : Pos} {cs : CutState} (ok : singleGridRootB p cs = true) :
    ∃ x, (∀ k, Allowed p k ↔ k=x) ∧ RootOK p cs x := by
  unfold singleGridRootB at ok
  split at ok
  · rename_i x hx
    refine ⟨x,fun k => ?_,rootOKB_spec ok⟩
    rw [← mem_allowedRanks,hx]; simp
  · contradiction

def gridOK (p : Pos) (a b : Nat) (f : Cert2File) : Bool :=
  let n := f.cert.entries[f.root]!
  let q := wordsPos f.cert.H n.words
  decide (f.root < f.cert.entries.size) && !n.leaf && cert2B f.cert f.S f.Ja f.Jb && airCuts n &&
    (allCols fun c => decide (f.S.sb c = none) && cutBelowB (f.S.sa c) (q.col c)) &&
    samePosB (shiftGrid f.S a b q) p &&
      (gridRootB f.S p || singleGridRootB p f.S.sa || singleGridRootB p (fun _ => none))

theorem gridOK_sound {p : Pos} {a b : Nat} {f : Cert2File} (sp : ∀ c, Stack (p.col c))
    (ok : gridOK p a b f = true) : ∀ r, Cone p r → WWin false r := by
  let n := f.cert.entries[f.root]!
  let q := wordsPos f.cert.H n.words
  unfold gridOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨hr, nl⟩, cb⟩, flat⟩, cols⟩, same⟩, roots⟩ := ok
  have mem : n ∈ f.cert.entries.toList := by
    unfold n; rw [getElem!_pos f.cert.entries f.root hr]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hr)
  have bn : f.cert.BN q n.cuts := ⟨n,mem,nl,rfl,rfl⟩
  have col (c : Col) : f.S.sb c = none ∧ CutBelow (f.S.sa c) (q.col c) := by
    have h := allCols_iff.mp cols c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1,cutBelowB_spec h.2⟩
  have stack (c : Col) : Stack ((shiftGrid f.S a b q).col c) := by
    change Stack (insOpt (f.S.sa c) a (q.col c))
    cases h : f.S.sa c with
    | none => exact wordsPos_stack _ _ _
    | some v =>
      obtain ⟨r,p0,p1⟩ := v
      exact imgAxis_stack (wordsPos_stack _ _ _) ((col c).2 _ _ _ h) _ _ _
  have eqp : shiftGrid f.S a b q = p := samePosB_spec stack sp same
  have source (u v : Nat) : img2 f.S u v q n.cuts zeroFill = shiftGrid f.S u v q := by
    apply Pos.ext
    · rfl
    · funext c
      have h := congrArg (fun z : Pos => z.col c) (air_image (j := lev f.S u v c) (H := f.cert.H) flat)
      change imgCol (lev f.S u v c) q n.cuts zeroFill c = q.col c at h
      rw [img2_col, h]
      simp [shiftGrid, sta, (col c).1, insOpt]
  have every (i j : Nat) : WWin false (shiftGrid f.S i j p) := by
    have win := cert2_levels cb (a+i) (b+j) q n.cuts zeroFill (.inl bn)
      ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
    rw [source] at win
    rwa [← eqp, shiftGrid_add]
  simp only [Bool.or_eq_true] at roots
  rcases roots with (both | tower) | air
  · obtain ⟨x,y,ht,bl,ro⟩ := gridRootB_spec both
    apply leaf2_cone_win sp ht bl ro
    intro i j
    have target : img2 f.S i j p (fun _ => none) zeroFill = shiftGrid f.S i j p := by
      apply Pos.ext
      · rfl
      · funext c
        rw [img2_col, imgCol_none (show (fun _ : Col => (none : MidCut2.Cut)) c = none from rfl)]
        simp [shiftGrid, sta, (col c).1, insOpt]
    rw [target]; exact every i j
  · obtain ⟨x,ht,ro⟩ := singleGridRootB_spec tower
    intro r path
    obtain ⟨i, rfl⟩ := leaf_cone_eq sp ht ro r path
    have target : img i p f.S.sa zeroFill = shiftGrid f.S i 0 p := by
      apply Pos.ext
      · simp [img, shiftGrid]
      · funext c
        rw [img_col]; change _ = insOpt (f.S.sa c) i (p.col c)
        cases h : f.S.sa c with
        | none => exact imgCol_none h
        | some v =>
          obtain ⟨r,p0,p1⟩ := v
          have passed := (ro.2 c r p0 p1 h).1
          exact imgCol_passed h (by omega)
    rw [target]; exact every i 0
  · obtain ⟨x,ht,ro⟩ := singleGridRootB_spec air
    intro r path
    obtain ⟨j,rfl⟩ := leaf_cone_eq sp ht ro r path
    have target : img j p (fun _ => none) zeroFill = shiftGrid f.S 0 j p := by
      apply Pos.ext
      · simp [img, shiftGrid]
      · funext c
        rw [img_col, imgCol_none (show (fun _ : Col => (none : MidCut2.Cut)) c = none from rfl)]
        change p.col c = insOpt (f.S.sa c) 0 (p.col c)
        cases h : f.S.sa c with
        | none => rfl
        | some v => obtain ⟨r,p0,p1⟩ := v; exact (imgAxis_zero _ _ _ _).symm
    rw [target]; exact every 0 j


def directOK (p : Pos) : DirectProof → Bool
  | .air offset f => airOK p offset f
  | .grid a b f => gridOK p a b f
  | .cert2 f => decide (1 ≤ f.J) && decide (f.root < f.cert.entries.size) && !(rootEntry f).leaf &&
      certB2 f.cert f.J && rootB f.cert.H (rootEntry f) && samePosB (rootPos f) p
  | .cert3 f b => decide (1 ≤ f.J) && decide (f.root < f.cert.entries.size) && !(rootEntry f).leaf &&
      certB3 f.cert f.J && rootB f.cert.H (rootEntry f) &&
      decide (b.root < b.cert.entries.size) && !(rootEntry b).leaf && certB0 b.cert &&
      samePosB (rootPos b) (rootPos f) && samePosB (rootPos f) p
  | .rigid b => (allowedRanks p).isEmpty && decide (b.root < b.cert.entries.size) && !(rootEntry b).leaf &&
      certB0 b.cert && samePosB (rootPos b) p
  | .paired => decide (p.h % 2 = 0) && !fourB p false && !fourB p true &&
      decide (∃ c, Free p c) && coneB p
  | .ladder H n => BO634.ladderB p H n || BO634.ladderB (Complete.mirrorPos p) H n
  | .ref _ => false
  | .freeze2d f b =>
    decide (f.root < f.cert.entries.size) && !(f.cert.entries[f.root]!).leaf &&
    MidCut2.W3.freezeCert f.cert f.S f.Ja f.Jb && MidCut2.root2B f.cert.H f.S (f.cert.entries[f.root]!) &&
    samePosB (wordsPos f.cert.H (f.cert.entries[f.root]!).words) p &&
    decide (b.root < b.cert.entries.size) && !(rootEntry b).leaf && certB0 b.cert && samePosB (rootPos b) p
  | .cert2d f => decide (f.root < f.cert.entries.size) && !(f.cert.entries[f.root]!).leaf &&
      MidCut2.cert2B f.cert f.S f.Ja f.Jb && MidCut2.root2B f.cert.H f.S (f.cert.entries[f.root]!) &&
      samePosB (wordsPos f.cert.H (f.cert.entries[f.root]!).words) p

/-- a position without allowed ranks is the only member of its cone -/
theorem cone_rigid {p r : Pos} (h : (allowedRanks p).isEmpty = true) (path : Cone p r) : r = p := by
  cases path with
  | base => rfl
  | step k hk _ =>
    have mem := (mem_allowedRanks (p := p) (k := k)).mpr hk
    rw [List.isEmpty_iff.mp h] at mem
    contradiction

theorem directOK_sound {p : Pos} (sp : ∀ c, Stack (p.col c)) {x : DirectProof} (ok : directOK p x = true) :
    ∀ r, Cone p r → WWin false r := by
  cases x with
  | air offset f => exact airOK_sound sp ok
  | grid a b f => exact gridOK_sound sp ok
  | cert2 f =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨hJ, hr⟩, rl⟩, c2⟩, ro⟩, same⟩ := ok
    have e := samePosB_spec (wordsPos_stack _ _) sp same
    rw [← e]
    exact cert_cone_win2 hJ c2 (rootEntry_mem hr) rl ro
  | cert3 f b =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hJ, hr⟩, rl⟩, c3⟩, ro⟩, hb⟩, bl⟩, c0⟩, sameb⟩, same⟩ := ok
    have e := samePosB_spec (wordsPos_stack _ _) sp same
    rw [← e]
    exact cert_cone_win3 hJ c3 (rootEntry_mem hr) rl ro c0 (rootEntry_mem hb) bl sameb
  | rigid b =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨rg, hb⟩, bl⟩, c0⟩, same⟩ := ok
    have e := samePosB_spec (wordsPos_stack _ _) sp same
    intro r path
    rw [cone_rigid rg path, ← e]
    exact cert_base c0 _ _ ⟨rootEntry b, rootEntry_mem hb, bl, rfl, rfl⟩
  | paired =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨he, nb⟩, nw⟩, room⟩, pair⟩ := ok
    have live : Live p := ⟨fun h => by rw [(fourB_spec p false).mpr h] at nb; contradiction,
      fun h => by rw [(fourB_spec p true).mpr h] at nw; contradiction, room⟩
    intro r path
    exact Complete.pairleaf_implies_wwin (TableExt.cone_live' path live) (TableExt.cone_even' path he)
      (TableExt.cone_stacks' path sp) (coneB_spec sp pair r path)
  | ladder H n =>
    by_cases good : BO634.ladderB p H n = true
    · exact BO634.ladderB_cone_sound sp good
    · have rest : BO634.ladderB (Complete.mirrorPos p) H n = true := by
        simpa [directOK, good] using ok
      intro r path
      apply (Complete.mirror_wwin false r).mp
      exact BO634.ladderB_cone_sound (p := Complete.mirrorPos p) (fun c => sp (Complete.mirrorCol c)) rest _
        ((Complete.mirror_cone p r).mpr path)
  | ref _ => simp [directOK] at ok
  | freeze2d f b =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr, rl⟩, ck⟩, ro⟩, same⟩, hb⟩, bl⟩, cb⟩, eqb⟩ := ok
    have eq := samePosB_spec (wordsPos_stack _ _) sp same
    have eb := samePosB_spec (wordsPos_stack _ _) sp eqb
    have base := cert_base cb _ _ ⟨rootEntry b, rootEntry_mem hb, bl, rfl, rfl⟩
    have win : WWin false (wordsPos f.cert.H (f.cert.entries[f.root]!).words) := by
      rw [eq, ← eb]; exact base
    have mem : f.cert.entries[f.root]! ∈ f.cert.entries.toList := by
      rw [getElem!_pos f.cert.entries f.root hr]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hr)
    rw [← eq]
    exact MidCut2.W3.coneWin ck mem rl ro win
  | cert2d f =>
    simp only [directOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨hr, rl⟩, c2⟩, ro⟩, same⟩ := ok
    have e := samePosB_spec (wordsPos_stack _ _) sp same
    rw [← e]
    have mem : f.cert.entries[f.root]! ∈ f.cert.entries.toList := by
      rw [getElem!_pos f.cert.entries f.root hr]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hr)
    exact MidCut2.cert2_cone_win c2 mem rl ro


inductive ExtProof where
  | direct (x : DirectProof)
  | split (base : CertFile) (tails : List DirectProof)

def splitBaseOK (p : Pos) (b : CertFile) : Bool :=
  decide (b.root < b.cert.entries.size) && !(rootEntry b).leaf &&
    certB0 b.cert && samePosB (rootPos b) p

theorem splitBaseOK_sound {p : Pos} (sp : ∀ c, Stack (p.col c)) {b : CertFile}
    (ok : splitBaseOK p b = true) : WWin false p := by
  simp only [splitBaseOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨hr, bn⟩, good⟩, same⟩ := ok
  rw [← samePosB_spec (wordsPos_stack _ _) sp same]
  exact cert_base good _ _ ⟨rootEntry b, rootEntry_mem hr, bn, rfl, rfl⟩

def proofOK (p : Pos) : ExtProof → Bool
  | .direct x => directOK p x
  | .split b tails => splitBaseOK p b &&
      (allowedRanks p).all fun k => tails.any fun x => directOK (stretch p k) x

theorem proofOK_sound {p : Pos} (sp : ∀ c, Stack (p.col c)) {x : ExtProof} (ok : proofOK p x = true) :
    ∀ r, Cone p r → WWin false r := by
  cases x with
  | direct x => exact directOK_sound sp ok
  | split b tails =>
    simp only [proofOK, Bool.and_eq_true] at ok
    obtain ⟨atBase, allSteps⟩ := ok
    apply cone_split_win (splitBaseOK_sound sp atBase)
    intro k hk
    obtain ⟨x, _, proved⟩ := List.any_eq_true.mp (List.all_eq_true.mp allSteps k hk)
    exact directOK_sound (SW.stack_stretch (mem_allowedRanks.mp hk) sp) proved

#print axioms directOK_sound
#print axioms splitBaseOK_sound
#print axioms proofOK_sound

/-! ## Tables -/

inductive XIndex where
  | leaf (i : Nat)
  | ext (i : Nat)
  | node (i : Nat)

inductive XReply where
  | win
  | next (link : Link XIndex)

structure XLeafRow where
  rep : Rep

structure XExtRow where
  rep : Rep
  proof : ExtProof

/-- every variant of every Black move must match one of `edges` (links into the White rows) -/
structure XBlackRow where
  rep : Rep
  edges : List (Link Nat)

/-- every variant of the White reply must match one of `edges` -/
structure XWhiteRow where
  rep : Rep
  reply : Col
  edges : List XReply

structure XTable where
  leaves : Array XLeafRow
  exts : Array XExtRow
  nodes : Array XBlackRow
  whites : Array XWhiteRow

def XTable.B_leaf (t : XTable) (p : Pos) : Prop := ∃ r ∈ t.leaves, r.rep.pos = p
def XTable.B_ext (t : XTable) (p : Pos) : Prop := ∃ r ∈ t.exts, r.rep.pos = p
def XTable.B_node (t : XTable) (p : Pos) : Prop := ∃ r ∈ t.nodes, r.rep.pos = p
def XTable.W_rep (t : XTable) (p : Pos) : Prop := ∃ r ∈ t.whites, r.rep.pos = p

def XTable.blackAt (t : XTable) : XIndex → Option Rep
  | .leaf i => t.leaves[i]?.map XLeafRow.rep
  | .ext i => t.exts[i]?.map XExtRow.rep
  | .node i => t.nodes[i]?.map XBlackRow.rep

def XTable.whiteAt (t : XTable) (i : Nat) : Option Rep := t.whites[i]?.map XWhiteRow.rep

def blackEdgeX (t : XTable) (v : Pos) (l : Link Nat) : Bool :=
  !fourB v false && decide (∃ j, Free v j) && linkCheck t.whiteAt v l

def whiteEdgeX (t : XTable) (v : Pos) : XReply → Bool
  | .win => fourB v true
  | .next l => decide (∃ j, Free v j) && linkCheck t.blackAt v l

def blackCheckX (t : XTable) (r : XBlackRow) : Bool :=
  repCheck r.rep && allCols fun c =>
    if Free r.rep.pos c then (variantsList r.rep.pos c false).all fun v => r.edges.any (blackEdgeX t v) else true

def whiteCheckX (t : XTable) (r : XWhiteRow) : Bool :=
  repCheck r.rep && decide (Free r.rep.pos r.reply) &&
    (variantsList r.rep.pos r.reply true).all fun v => r.edges.any (whiteEdgeX t v)

def XTable.check (t : XTable) : Bool :=
  t.leaves.toList.all (fun r => repCheck r.rep && coneB r.rep.pos) &&
  t.exts.toList.all (fun r => proofOK r.rep.pos r.proof) &&
  t.nodes.toList.all (blackCheckX t) && t.whites.toList.all (whiteCheckX t)

/-! ## Soundness -/

theorem rep_ok' {p : Rep} (ok : repCheck p = true) :
    p.pos.h % 2 = 0 ∧ (∀ c, Stack (p.pos.col c)) ∧ Live p.pos := by
  simp only [repCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨he, _⟩, hb⟩, hw⟩, hf⟩ := ok
  refine ⟨he, Complete.board6ToPos_stacks _ _, fun h => ?_, fun h => ?_, hf⟩
  · rw [(repFour_spec p false).mpr h] at hb; contradiction
  · rw [(repFour_spec p true).mpr h] at hw; contradiction

theorem fetch_ok' {α} {a : Array α} {rep : α → Rep} {i : Nat} {b : Rep}
    (eq : a[i]?.map rep = some b) : ∃ x ∈ a, (rep x).pos = b.pos := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  exact ⟨_, Array.getElem_mem hi, rfl⟩

theorem variant_stack' {p : Pos} {c : Col} {x : Bool} {v : Pos} (st : ∀ j, Stack (p.col j))
    (h : Variant p c x v) : ∀ j, Stack (v.col j) := by
  rcases h with rfl | ⟨k, hk, _, rfl, _⟩
  · exact play_preserves_stack st c x
  · exact play_preserves_stack (stack_stretch hk st) c x

theorem array_all' {α} {a : Array α} {f : α → Bool} (ok : a.toList.all f = true) {x} (hm : x ∈ a) : f x = true :=
  List.all_eq_true.mp ok _ (Array.mem_toList_iff.mpr hm)

/-- **A checked table with EXT rows satisfies `TableSpecExt`.** -/
theorem XTable.tableSpecExt {t : XTable} (ok : t.check = true) :
    TableSpecExt t.B_leaf t.B_ext t.B_node t.W_rep := by
  simp only [XTable.check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨leaves, exts⟩, nodes⟩, whites⟩ := ok
  have lf {r} (h : r ∈ t.leaves) := Bool.and_eq_true_iff.mp (array_all' leaves h)
  have bn {r} (h : r ∈ t.nodes) := Bool.and_eq_true_iff.mp (array_all' nodes h)
  have wr {r} (h : r ∈ t.whites) := Bool.and_eq_true_iff.mp (array_all' whites h) |>.imp_left Bool.and_eq_true_iff.mp
  constructor
  · rintro p (⟨r, hm, rfl⟩ | ⟨r, hm, rfl⟩ | ⟨r, hm, rfl⟩)
    · exact rep_ok' (lf hm).1
    · exact rep_ok' (bn hm).1
    · exact rep_ok' (wr hm).1.1
  · rintro p ⟨r, hm, rfl⟩ c free v var
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    have all := allCols_iff.mp (bn hm).2 c
    rw [if_pos free] at all
    have hv := List.all_eq_true.mp all v ((mem_variantsList sp).mpr var)
    obtain ⟨l, _, edge⟩ := List.any_eq_true.mp hv
    simp only [blackEdgeX, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at edge
    obtain ⟨⟨safe, room⟩, link⟩ := edge
    refine ⟨fun win => ?_, room,
      link_ok (S := t.W_rep) (fun _ _ h => fetch_ok' h) (variant_stack' sp var) link⟩
    rw [(fourB_spec v false).mpr win] at safe
    contradiction
  · rintro p ⟨r, hm, rfl⟩
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    refine ⟨r.reply, of_decide_eq_true (wr hm).1.2, fun v var => ?_⟩
    have hv := List.all_eq_true.mp (wr hm).2 v ((mem_variantsList sp).mpr var)
    obtain ⟨e, _, edge⟩ := List.any_eq_true.mp hv
    cases e with
    | win => exact .inl ((fourB_spec v true).mp edge)
    | next l =>
      simp only [whiteEdgeX, Bool.and_eq_true, decide_eq_true_eq] at edge
      obtain ⟨room, link⟩ := edge
      refine .inr ⟨room, link_ok (fetch := t.blackAt) ?_ (variant_stack' sp var) link⟩
      intro idx b h
      cases idx with
      | leaf i => exact .inl (fetch_ok' h)
      | ext i => exact .inr (.inl (fetch_ok' h))
      | node i => exact .inr (.inr (fetch_ok' h))
  · rintro p ⟨r, hm, rfl⟩ q path
    exact coneB_spec (Complete.board6ToPos_stacks _ _) (lf hm).2 q path
  · rintro p ⟨r, hm, rfl⟩ q path
    exact proofOK_sound (Complete.board6ToPos_stacks _ _) (array_all' exts hm) q path

/-- structure check of an assembly table: every row except the EXT proofs (EXT rows are external facts) -/
def XTable.checkStruct (t : XTable) : Bool :=
  t.leaves.toList.all (fun r => repCheck r.rep && coneB r.rep.pos) &&
  t.nodes.toList.all (blackCheckX t) && t.whites.toList.all (whiteCheckX t)

/-- **Assembly theorem**: a structurally checked table wins the whole cone of every row, provided the cones of its EXT
    rows are won (each established separately, e.g. by `cert_cone_win`, `cert_cone_win3`, `cert2_cone_win`,
    `XTable.sound` or a dual-gated classical table). -/
theorem XTable.sound_assuming {t : XTable} (ok : t.checkStruct = true)
    (ext : ∀ r ∈ t.exts, ∀ q, Cone r.rep.pos q → WWin false q) :
    (∀ p r, (t.B_leaf p ∨ t.B_ext p ∨ t.B_node p) → Cone p r → WWin false r) ∧
    (∀ p r, t.W_rep p → Cone p r → WWin true r) := by
  apply table_ext_sound _ _ _ _
  simp only [XTable.checkStruct, Bool.and_eq_true] at ok
  obtain ⟨⟨leaves, nodes⟩, whites⟩ := ok
  have lf {r} (h : r ∈ t.leaves) := Bool.and_eq_true_iff.mp (array_all' leaves h)
  have bn {r} (h : r ∈ t.nodes) := Bool.and_eq_true_iff.mp (array_all' nodes h)
  have wr {r} (h : r ∈ t.whites) := Bool.and_eq_true_iff.mp (array_all' whites h) |>.imp_left Bool.and_eq_true_iff.mp
  constructor
  · rintro p (⟨r, hm, rfl⟩ | ⟨r, hm, rfl⟩ | ⟨r, hm, rfl⟩)
    · exact rep_ok' (lf hm).1
    · exact rep_ok' (bn hm).1
    · exact rep_ok' (wr hm).1.1
  · rintro p ⟨r, hm, rfl⟩ c free v var
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    have all := allCols_iff.mp (bn hm).2 c
    rw [if_pos free] at all
    have hv := List.all_eq_true.mp all v ((mem_variantsList sp).mpr var)
    obtain ⟨l, _, edge⟩ := List.any_eq_true.mp hv
    simp only [blackEdgeX, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at edge
    obtain ⟨⟨safe, room⟩, link⟩ := edge
    refine ⟨fun win => ?_, room,
      link_ok (S := t.W_rep) (fun _ _ h => fetch_ok' h) (variant_stack' sp var) link⟩
    rw [(fourB_spec v false).mpr win] at safe
    contradiction
  · rintro p ⟨r, hm, rfl⟩
    have sp := Complete.board6ToPos_stacks r.rep.h r.rep.board
    refine ⟨r.reply, of_decide_eq_true (wr hm).1.2, fun v var => ?_⟩
    have hv := List.all_eq_true.mp (wr hm).2 v ((mem_variantsList sp).mpr var)
    obtain ⟨e, _, edge⟩ := List.any_eq_true.mp hv
    cases e with
    | win => exact .inl ((fourB_spec v true).mp edge)
    | next l =>
      simp only [whiteEdgeX, Bool.and_eq_true, decide_eq_true_eq] at edge
      obtain ⟨room, link⟩ := edge
      refine .inr ⟨room, link_ok (fetch := t.blackAt) ?_ (variant_stack' sp var) link⟩
      intro idx b h
      cases idx with
      | leaf i => exact .inl (fetch_ok' h)
      | ext i => exact .inr (.inl (fetch_ok' h))
      | node i => exact .inr (.inr (fetch_ok' h))
  · rintro p ⟨r, hm, rfl⟩ q path
    exact coneB_spec (Complete.board6ToPos_stacks _ _) (lf hm).2 q path
  · rintro p ⟨r, hm, rfl⟩ q path
    exact ext r hm q path

/-- **Main theorem for tables with EXT rows**: White wins the whole cone of every row. -/
theorem XTable.sound {t : XTable} (ok : t.check = true) :
    (∀ p r, (t.B_leaf p ∨ t.B_ext p ∨ t.B_node p) → Cone p r → WWin false r) ∧
    (∀ p r, t.W_rep p → Cone p r → WWin true r) :=
  table_ext_sound _ _ _ _ (t.tableSpecExt ok)

/-! ## Text format (runtime check, Gate 3a type)

One row per line; words bottom-up over `B`/`W`, `.` = empty column; columns and moves 0-based.
* `LEAF <h> <w1..w6>`
* `EXT <h> <w1..w6> CERT2 <cert>` | `EXT <h> <w1..w6> CERT3 <cert> <base>` | `EXT <h> <w1..w6> RIGID <base>`
* `NODE <h> <w1..w6> EDGES <link>…` with links `W<i>` (into the White rows; suffix `m` = mirrored)
* `WHITE <h> <w1..w6> REPLY <c> EDGES <edge>…` with edges `WIN`, `L<i>`, `E<i>`, `N<i>` (suffix `m` = mirrored)
* `ROOT W <i>` or `ROOT B <L|E|N><i>`: the row whose verdict is reported.
Certificate paths are relative to the table file's directory. -/

def maskOf : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then 0 else 1) + 2 * maskOf xs

/-- packed row position from column words (`true` = White) -/
def repOfWords (h : Nat) (ws : List (List Bool)) : Rep :=
  ⟨h, fun c => let w := ws.getD c.val []; ⟨w.length, maskOf w⟩⟩

def parseWords (toks : List String) : Option (List (List Bool)) := toks.mapM parseWord

/-- a lower-mark vector `a,b,c,d,e,f` (one `Rank`) -/
def parseRank (s : String) : Option Rank := do
  let xs ← (s.splitOn ",").mapM String.toNat?
  if xs.length = 6 then some (fun c => xs.getD c.val 0) else none

/-- link token `K<i>[m][/<rank>]*`: target index, orientation, then the successive lower marks of the walk from the
    (oriented) target up to the variant (`linkCheck` verifies every step with `allowedCheck`) -/
def parseLink {ι : Type} (mk : Nat → Option ι) (s : String) : Option (Link ι) := do
  let parts := s.splitOn "/"
  let head := parts.headD ""
  let mir := head.endsWith "m"
  let body := if mir then head.dropRight 1 else head
  let i ← (body.drop 1).toNat?
  let t ← mk i
  let marks ← (parts.drop 1).mapM parseRank
  return ⟨t, mir, marks⟩

def parseXReply (s : String) : Option XReply :=
  if s = "WIN" then some .win else
  match s.get 0 with
  | 'L' => (parseLink (fun i => some (XIndex.leaf i)) s).map .next
  | 'E' => (parseLink (fun i => some (XIndex.ext i)) s).map .next
  | 'N' => (parseLink (fun i => some (XIndex.node i)) s).map .next
  | _ => none

structure XFile where
  table : XTable
  rootWhite : Bool
  root : Nat
  rootKind : Char

def readCert (dir path : String) : IO (Option CertFile) := do
  let s ← IO.FS.readFile (dir ++ "/" ++ path)
  return parseCertFile s

def readDirect (dir : String) : List String → IO (Option DirectProof)
  | ["PAIR"] => pure (some .paired)
  | ["LADDER", h, n] => pure (do return .ladder (← h.toNat?) (← n.toNat?))
  | ["AIR", d, b] => do
    let some offset := d.toNat? | return none
    return (← readCert dir b).map (.air offset)
  | ["RIGID", b] => do return (← readCert dir b).map .rigid
  | ["CERT2", a] => do return (← readCert dir a).map .cert2
  | ["CERT3", a, b] => do
    let some f ← readCert dir a | return none
    return (← readCert dir b).map (.cert3 f)
  | ["GRID", a, b, file] => do
      let some i := a.toNat? | return none
      let some j := b.toNat? | return none
      let s ← IO.FS.readFile (dir ++ "/" ++ file)
      return (MidCut2.parseCert2File s).map (.grid i j)
  | ["FREEZE2D", a, b] => do
    let s ← IO.FS.readFile (dir ++ "/" ++ a)
    let some f := MidCut2.parseCert2File s | return none
    return (← readCert dir b).map (.freeze2d f)
  | ["CERT2D", a] => do
    let s ← IO.FS.readFile (dir ++ "/" ++ a)
    return (MidCut2.parseCert2File s).map .cert2d
  | ["REF", a] => pure (some (.ref a))
  | _ => pure none

/-- parse a table file (reads the referenced certificate files) -/
def loadXFile (path : String) : IO (Option XFile) := do
  let dir := (System.FilePath.mk path).parent.map (·.toString) |>.getD "."
  let s ← IO.FS.readFile path
  let mut lv : Array XLeafRow := #[]
  let mut ex : Array XExtRow := #[]
  let mut nd : Array XBlackRow := #[]
  let mut wh : Array XWhiteRow := #[]
  let mut rootWhite := true
  let mut root := 0
  let mut kind := 'W'
  for l in (s.splitOn "\n") do
    let toks := (l.splitOn " ").filter (!·.isEmpty)
    match toks with
    | [] => pure ()
    | "ROOT" :: "W" :: [i] => rootWhite := true; root := i.toNat?.getD 0; kind := 'W'
    | "ROOT" :: "B" :: [i] => rootWhite := false; root := (i.drop 1).toNat?.getD 0; kind := i.get 0
    | "LEAF" :: h :: rest =>
      let some ws := parseWords (rest.take 6) | return none
      lv := lv.push ⟨repOfWords (h.toNat?.getD 0) ws⟩
    | "EXT" :: h :: rest =>
      let some ws := parseWords (rest.take 6) | return none
      let r := repOfWords (h.toNat?.getD 0) ws
      match rest.drop 6 with
      | ["SPLIT", base, manifest] =>
        let some b ← readCert dir base | return none
        let body ← IO.FS.readFile (dir ++ "/" ++ manifest)
        let mut tails : List DirectProof := []
        for row in body.splitOn "\n" do
          let fields := (row.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
          if !fields.isEmpty then
            let some t ← readDirect dir fields | return none
            tails := t :: tails
        ex := ex.push ⟨r, .split b tails⟩
      | fields =>
        let some t ← readDirect dir fields | return none
        ex := ex.push ⟨r, .direct t⟩
    | "NODE" :: h :: rest =>
      let some ws := parseWords (rest.take 6) | return none
      let some es := ((rest.drop 7).mapM (parseLink (fun i => some i))) | return none
      nd := nd.push ⟨repOfWords (h.toNat?.getD 0) ws, es⟩
    | "WHITE" :: h :: rest =>
      let some ws := parseWords (rest.take 6) | return none
      let some c := (rest.getD 7 "").toNat? | return none
      if hc : c < 6 then
        let some es := ((rest.drop 9).mapM parseXReply) | return none
        wh := wh.push ⟨repOfWords (h.toNat?.getD 0) ws, ⟨c, hc⟩, es⟩
      else return none
    | _ => return none
  return some ⟨⟨lv, ex, nd, wh⟩, rootWhite, root, kind⟩

def wordsOfRep (p : Rep) : String :=
  " ".intercalate ((List.finRange 6).map fun c =>
    let col := p.cols c
    if col.len = 0 then "." else String.mk ((List.range col.len).map fun y =>
      if col.black.testBit y then 'B' else 'W'))

/-- verdict line; `WIN_WHOLE_CONE` is backed by `XTable.sound` -/
def xverdict (f : XFile) : String :=
  let t := f.table
  let ok := t.check
  let rootRep : Option Rep :=
    if f.rootWhite then t.whiteAt f.root
    else match f.rootKind with
      | 'L' => t.blackAt (.leaf f.root)
      | 'E' => t.blackAt (.ext f.root)
      | _ => t.blackAt (.node f.root)
  let who := if f.rootWhite then "White to move" else "Black to move"
  match rootRep with
  | none => "ROOT_MISSING"
  | some r =>
    s!"rows leaves={t.leaves.size} ext={t.exts.size} nodes={t.nodes.size} whites={t.whites.size} check={ok} root=({who}) {r.h} {wordsOfRep r} => " ++
      (if ok then "WIN_WHOLE_CONE" else "REJECTED")

def checkXFileTo (out path : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let line ← do
    match ← loadXFile path with
    | none => pure s!"{path}: PARSE_ERROR"
    | some f => pure s!"{path}: {xverdict f}"
  let h ← IO.FS.Handle.mk out .append
  h.putStr line
  let t1 ← IO.monoMsNow
  h.putStrLn s!" ms={t1 - t0}"
  h.flush

/-- env `XTABLES` = space-separated table files, `OUT` = result file -/
def checkXEnv : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "xtable_results.txt"
  let files := ((← IO.getEnv "XTABLES").getD "").splitOn " " |>.filter (!·.isEmpty)
  for p in files do checkXFileTo out p

/-- assembly verdict: `STRUCT_OK` is backed by `XTable.sound_assuming` (the EXT rows are external facts, listed) -/
def xverdictStruct (f : XFile) (listExt : Bool := false) : String :=
  let t := f.table
  let ok := t.checkStruct
  let exts := if listExt then String.intercalate ";" (t.exts.toList.map fun r => s!"{r.rep.h} {wordsOfRep r.rep}") else ""
  s!"rows leaves={t.leaves.size} ext={t.exts.size} nodes={t.nodes.size} whites={t.whites.size} checkStruct={ok} => " ++
    (if ok then "STRUCT_OK" else "STRUCT_REJECTED") ++ (if listExt then s!" EXT[{exts}]" else "")

def checkXStructFileTo (out path : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let line ← do
    match ← loadXFile path with
    | none => pure s!"{path}: PARSE_ERROR"
    | some f => pure s!"{path}: {xverdictStruct f}"
  let h ← IO.FS.Handle.mk out .append
  h.putStr line
  let t1 ← IO.monoMsNow
  h.putStrLn s!" ms={t1 - t0}"
  h.flush

/-- env `XTABLES`, `OUT`: structure checks of assembly tables -/
def checkXStructEnv : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "xstruct_results.txt"
  let files := ((← IO.getEnv "XTABLES").getD "").splitOn " " |>.filter (!·.isEmpty)
  for p in files do checkXStructFileTo out p

/-- diagnostics of the structure check: the first failing rows, with the unmatched variants (positions as words) -/
def posWords (p : Pos) : String :=
  s!"{p.h} " ++ String.intercalate " " ((List.range 6).map fun c =>
    if h : c < 6 then
      let a := p.col ⟨c, h⟩
      let ws := (List.range (a.top - 1)).map fun y => match a.read (y + 1) with
        | .stone true => 'W' | .stone false => 'B' | _ => '?'
      if ws.isEmpty then "." else String.mk ws
    else ".")

def diagStruct (t : XTable) (limit : Nat := 8) : String := Id.run do
  let mut out : List String := []
  let mut i := 0
  -- LEAF rows: the same test as `checkStruct` (repCheck and the whole-cone PairLeaf criterion `coneB`)
  for r in t.leaves do
    if out.length ≥ limit then break
    if !(repCheck r.rep && coneB r.rep.pos) then
      out := out ++ [s!"LEAF#{i} {r.rep.h} {wordsOfRep r.rep}: repCheck={repCheck r.rep} coneB={coneB r.rep.pos}"]
    i := i + 1
  i := 0
  for r in t.nodes do
    if out.length ≥ limit then break
    if !blackCheckX t r then
      let mut why := if !repCheck r.rep then "repCheck" else ""
      for c in (List.range 6) do
        if h : c < 6 then
          let cc : Col := ⟨c, h⟩
          if Free r.rep.pos cc then
            for v in variantsList r.rep.pos cc false do
              if !(r.edges.any (blackEdgeX t v)) then
                why := why ++ s!" [c{c+1} variant {posWords v} fourB={fourB v false}]"
      out := out ++ [s!"NODE#{i} {r.rep.h} {wordsOfRep r.rep}:{why}"]
    i := i + 1
  i := 0
  for r in t.whites do
    if out.length ≥ limit then break
    if !whiteCheckX t r then
      let mut why := if !repCheck r.rep then "repCheck" else ""
      if !decide (Free r.rep.pos r.reply) then why := why ++ " reply-not-free"
      for v in variantsList r.rep.pos r.reply true do
        if !(r.edges.any (whiteEdgeX t v)) then why := why ++ s!" [variant {posWords v}]"
      out := out ++ [s!"WHITE#{i} {r.rep.h} {wordsOfRep r.rep} reply={r.reply}:{why}"]
    i := i + 1
  return String.intercalate "\n" out

def diagXStructEnv : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "xstruct_diag.txt"
  let files := ((← IO.getEnv "XTABLES").getD "").splitOn " " |>.filter (!·.isEmpty)
  for p in files do
    match ← loadXFile p with
    | none => IO.FS.writeFile out s!"{p}: PARSE_ERROR\n"
    | some f =>
      let lim := ((← IO.getEnv "DIAG_LIMIT").bind String.toNat?).getD 8
      IO.FS.writeFile out s!"{p}:\n{diagStruct f.table lim}\n"

end PairLeaf180.MidCut.XTable

#print axioms PairLeaf180.MidCut.XTable.XTable.sound

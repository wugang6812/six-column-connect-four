import PackedRigid
namespace PairLeaf180.W5.Turbo
open SW AllEven MidCut MidCut.Check MidCut.XTable
open Complete (posToBoard6)
set_option maxHeartbeats 1500000
open Lean Elab Command in
run_cmd
  for s in [`bit,`candidateMask,`candidate_bit,`full_bit,`lineCheckCore_ok,`lineCheckMin_ok,`lineCheck_ok,`lineMask,`line_bit,`maskFour_spec,`mask_specs,`masks,`matchingCheck,`matchingCheckWithSpec,`mem_products,`orientations,`vector_val] do
    let key := mkPrivateNameCore `SWTableChecker (`PairLeaf180.AllEven ++ s)
    unless (← getEnv).contains key do throwError "Missing frozen declaration {key}"
    modifyEnv fun env => addAlias env (`PairLeaf180.W5.Turbo ++ s) key
private theorem matchingWithPartner {h b p} (ok : matchingCheck h b p = true) :
    ∃ m : CrossPairing b, m.partner = p ∧ PairLeafProp h b m := by
  unfold matchingCheck matchingCheckWithSpec at ok
  split at ok
  next hp =>
    let m : CrossPairing b := ⟨p,hp.1,hp.2.1,hp.2.2⟩
    obtain ⟨hcf,linePart⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hc,fullPart⟩ := Bool.and_eq_true_iff.mp hcf
    obtain ⟨he,cap⟩ := of_decide_eq_true hc
    refine ⟨m,rfl,he,cap,?_⟩
    intro o valid
    let q := fun c => if b.ht c % 2 = 1 then o c else false
    have qmem : q ∈ orientations b := (mem_products _ q).mpr fun c => by
      by_cases odd : b.ht c % 2 = 1 <;> cases ho : o c <;> simp [q,odd,ho]
    have vq : ValidOrient b m q := by
      intro c odd
      simpa only [q,ite_eq_left odd,ite_eq_left (m.partner_odd c odd)] using valid c odd
    have qos : q ∈ (orientations b).filter fun o => decide (ValidOrient b m o) :=
      List.mem_filter.mpr ⟨qmem, decide_eq_true vq⟩
    have hf : hasFourProp (Wfull h b q) := by
      rcases Bool.or_eq_true_iff.mp fullPart with base | each
      · refine hasFour_mono (fun c y bit => ?_) ((maskFour_spec _).mp base)
        obtain ⟨_,white,_,upper,_⟩ := mask_specs h b c y
        simp only [Nat.testBit_or, Bool.or_eq_true, white, upper] at bit
        rcases bit with w | u
        · exact .inl w
        · exact .inr (.inl u)
      · exact hasFour_mono (fun c y => (full_bit ..).mp)
          ((maskFour_spec _).mp (List.all_eq_true.mp each q qos))
    have hr : ∀ w : Window4, (∀ i, candB h b q (w.col i) (w.row i)) →
        (∃ i, b.ht (w.col i) ≤ w.row i) ∧
        ∀ i, ValidGravityLast b w i → hasFourProp (forcedWhite h b m q w i) := by
      intro w hc
      obtain ⟨a,y,rfl⟩ := Encoding.covers_window w
      have wideHit : (lineMask (Vector.ofFn fun c => candidateMask ((masks h b).get c) false).get a).testBit y = true := by
        apply (line_bit ..).mpr
        intro i
        have cand := hc i
        simp only [Encoding.win_col,Encoding.win_row] at cand
        have wide : candB h b (fun _ => false) (a.col i) (y + a.dy i) := by
          rcases cand with z | z | ⟨e,_⟩
          · exact .inl z
          · exact .inr (.inl z)
          · exact .inr (.inr ⟨e,rfl⟩)
        simpa only [vector_val] using (candidate_bit h b (fun _ => false) _ _).mpr wide
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp linePart a (Encoding.lines.mem _))
        with coreOrShared | each
      · rcases Bool.or_eq_true_iff.mp coreOrShared with core | shared
        · exact lineCheckCore_ok m q core wideHit
        exact lineCheckMin_ok m q shared wideHit
      · have hit : (lineMask (Vector.ofFn fun c => candidateMask ((masks h b).get c) (q c)).get a).testBit y = true := by
          apply (line_bit ..).mpr
          intro i
          have cand := hc i
          simp only [Encoding.win_col,Encoding.win_row] at cand
          simpa only [vector_val,candidate_bit] using cand
        exact lineCheck_ok (List.all_eq_true.mp each q qos) hit
    have ec (c y) (e : isCrossCell b c y) : q c = o c := ite_eq_left e.1
    refine ⟨hasFour_mono (fun c y hw => ?_) hf,?_⟩
    · rcases hw with w | u | ⟨e,t⟩
      · exact .inl w
      · exact .inr (.inl u)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t⟩)
    · intro w hw
      have hh := hr w fun i => by
        rcases hw i with z | z | ⟨e,t⟩
        · exact .inl z
        · exact .inr (.inl z)
        · exact .inr (.inr ⟨e,(ec _ _ e).trans t⟩)
      refine ⟨hh.1,fun i hi => hasFour_mono (fun c y hw => ?_) (hh.2 i hi)⟩
      rcases hw with z | z | ⟨e,t,hk⟩
      · exact .inl z
      · exact .inr (.inl z)
      · exact .inr (.inr ⟨e,(ec c y e).symm.trans t,hk⟩)
  next => contradiction

theorem below_complete {H : Nat} {P : Col → Nat → Prop} [∀ c y, Decidable (P c y)]
    (bound : ∀ c y, P c y → y < H) (four : hasFourProp P) : fourBelow' H P = true := by
  obtain ⟨r,a,win⟩ := (Encoding.four_iff P).mp four
  have h := bound _ _ (win 0)
  exact List.any_eq_true.mpr ⟨a, Encoding.lines.mem a,
    decide_eq_true ⟨⟨r,by omega⟩,win⟩⟩

theorem point_complete {H b} (m : CrossPairing b) (s : PairLeafProp H b m) :
    pointLeafB H b m.partner = true := by
  have legal : Encoding.legalMap b m.partner := ⟨m.partner_invol,m.partner_ne,m.partner_odd⟩
  have cap := s.2.1
  have even := s.1
  have cell {c y} : isCrossCell b c y → y < H := by
    rintro ⟨odd,rfl⟩
    have := cap c
    omega
  simp only [pointLeafB,legal,↓reduceDIte,Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨even,cap⟩,List.all_eq_true.mpr ?_⟩
  intro o _
  split
  · unfold pairOrientOK'
    split
    next vo =>
      have good := s.2.2 o vo
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply below_complete _ good.1
        rintro c y (w | u | ⟨cr,_⟩)
        · exact Nat.lt_of_lt_of_le w.1 (cap c)
        · exact u.2.1
        · exact cell cr
      · apply List.all_eq_true.mpr
        intro a _
        apply decide_eq_true
        intro r
        apply decide_eq_true
        intro candidate
        obtain ⟨gap,forced⟩ := good.2 (a.win r) candidate
        refine ⟨gap, fun last gravity => below_complete ?_ (forced last gravity)⟩
        rintro c y (w | ⟨u,_⟩ | ⟨cr,_,_⟩)
        · exact Nat.lt_of_lt_of_le w.1 (cap c)
        · exact u.2.1
        · exact cell cr
    next => rfl
  · rfl

theorem pointPass_low {p : Rep} (ok : pointPass p = true) : lowB p.pos = true := by
  obtain ⟨m,mem,win⟩ := List.any_eq_true.mp ok
  obtain ⟨pair,same,h⟩ := matchingWithPartner ((pointCheckP_eq p m).symm.trans win)
  have odd : ∀ c : Col, (posToBoard6 p.pos).ht c = (p.cols c).len := by
    intro c
    change (p.cols c).len + 1 - 1 = _
    omega
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  right
  unfold pointB
  simp only [odd]
  exact List.any_eq_true.mpr ⟨m,mem,same ▸ point_complete pair h⟩

def quickLow (p : Pos) : Bool := withRep (repOfPos p) fun r =>
  (pointPass r && samePosB r.pos p) || lowBP p
theorem quickLow_sound {p : Pos} (stack : ∀ c, Stack (p.col c)) (ok : quickLow p = true) :
    lowB p = true := by
  rw [quickLow,withRep_eq,Bool.or_eq_true] at ok
  rcases ok with h | h
  · obtain ⟨point,same⟩ := Bool.and_eq_true_iff.mp h
    rw [← samePosB_spec (Complete.board6ToPos_stacks _ _) stack same]
    exact pointPass_low point
  · exact lowBP_eq p ▸ h

def leafFast (k : Cert) (J : Nat) (n : Entry) : Bool :=
  let Q := wordsPos k.H n.words
  noBlackBP 0 J Q n.cuts && chainBP J Q n.cuts &&
  (List.range J).all (fun j => quickLow (img j Q n.cuts zeroFill)) && coneBP (img J Q n.cuts zeroFill) &&
  zeroChainBP J Q n.cuts && evenParkB Q n.cuts

theorem leafFast_sound {k J n} (g : Good (wordsPos k.H n.words) n.cuts)
    (ok : leafFast k J n = true) : leafKB k J n = true := by
  simp only [leafFast,leafKB,noBlackBP_eq,chainBP_eq,coneBP_eq,zeroChainBP_eq,
    Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact ⟨⟨⟨⟨⟨ok.1.1.1.1.1,ok.1.1.1.1.2⟩,fun j hj => quickLow_sound (img_stack g) (ok.1.1.1.2 j hj)⟩,
    ok.1.1.2⟩,ok.1.2⟩,ok.2⟩

def oneRow (s : Book) (j i : Nat) := (s.tree.lookup i).any fun n =>
  structureOK s n && (if n.leaf then leafFast s.cert j n else entryKBP s.cert 0 j n) &&
    allCols fun c => !decide (n.reply c = some .freeze)

theorem oneRow_sound (s : Book) (j i : Nat) (ok : oneRow s j i = true) :
    row s (.one j) i = true := by
  obtain ⟨n,lk,h⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨⟨st,cert⟩,fz⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  simp only [row,lk,Option.any_some,condition,Bool.and_eq_true]
  refine ⟨st,?_,fz⟩
  by_cases leaf : n.leaf = true
  · simp only [leaf,if_true] at cert ⊢
    rw [leafKBP_eq]
    exact leafFast_sound (goodB_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp st).1).1) cert
  · rw [if_neg leaf] at cert ⊢
    exact cert
#print axioms point_complete
#print axioms oneRow_sound
end PairLeaf180.W5.Turbo

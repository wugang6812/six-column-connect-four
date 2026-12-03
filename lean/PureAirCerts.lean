import HybridSoundness
import CeilingAndTallCol
import FiniteCertChecker
import Generated.PureAir.M5W4.Main
import Generated.PureAir.M6W4.Main
import Generated.PureAir.A33B1.Main
import Generated.PureAir.A33B2.Main
import Generated.PureAir.A33B3.Main
import Generated.PureAir.A33B4.Main
import Generated.PureAir.A33B6.Main
import Generated.PureAir.XB1.Main
import Generated.PureAir.XB2.Main
import Generated.PureAir.XB4.Main
import Generated.PureAir.XB5.Main
import Generated.PureAir.XB6.Main
import Generated.PureAir.J1B1.Main
import Generated.PureAir.J1B2.Main
import Generated.PureAir.J1B4.Main
import Generated.PureAir.J1B5.Main
import Generated.PureAir.J1B6.Main
import Generated.PureAir.J2B1.Main
import Generated.PureAir.J2B2.Main
import Generated.PureAir.J2B4.Main
import Generated.PureAir.J2B5.Main
import Generated.PureAir.J2B6.Main
import Generated.PureAir.X1Fin.Main
import Generated.PureAir.X2Fin.Main
import Generated.PureAir.TallX.Main
import Generated.PureAir.A4_2.Main
import Generated.PureAir.A4_3.Main
import Generated.PureAir.A4_4.Main
import Generated.PureAir.A4_5.Main
import Generated.PureAir.A46B1.Main
import Generated.PureAir.A46B2.Main
import Generated.PureAir.A46B4.Main
import Generated.PureAir.A46B5.Main
import Generated.PureAir.A46B6.Main
import Generated.PureAir.A46J1B1.Main
import Generated.PureAir.A46J1B2.Main
import Generated.PureAir.A46J1B4.Main
import Generated.PureAir.A46J1B5.Main
import Generated.PureAir.A46J1B6.Main
import Generated.PureAir.A46Fin.Main
import Generated.PureAir.TallA46.Main
import Generated.PureAir.A41B1.Main
import Generated.PureAir.A41B2.Main
import Generated.PureAir.A41B4.Main
import Generated.PureAir.A41B5.Main
import Generated.PureAir.A41B6.Main
import Generated.PureAir.A41J1B2.Main
import Generated.PureAir.A41J1B4.Main
import Generated.PureAir.A41J1B5.Main
import Generated.PureAir.A41J1B6.Main
import Generated.PureAir.A41Fin.Main
import Generated.PureAir.TallA41.Main
import Generated.SWTables.op34_upB8_m1_parent.Main
import Generated.SWTables.op34_upB8_m2_parent.Main
import Generated.SWTables.gap_j34_3_1
import Generated.SWTables.gap_j34_3_2
import Generated.SWTables.gap_j34_3_5
import Generated.SWTables.gap_j34_3_6
import Generated.SWTables.A3_4.Main
import Generated.SWTables.A4air_a_j1_B1_H8.Main
import Generated.SWTables.A4air_a_j1_B1.Main
import Generated.SWTables.A4air_a_j1_B1_H12.Main

namespace PairLeaf180.AllEven

open SW
open PairLeaf180.AllEven

set_option maxHeartbeats 0
set_option maxRecDepth 400000

private def paColW (s : String) : List Bool := s.toList.map fun c => c == 'W'

private def paCols (a b c d e f : String) : Columns := fun k => match Fin.val k with
  | 0 => paColW a | 1 => paColW b | 2 => paColW c | 3 => paColW d | 4 => paColW e | _ => paColW f

private def pureAirCols (H : Nat) (s : Columns) : SW.Pos :=
  ⟨H, fun c => colAxis (s c)⟩

private def paPut (s : Columns) (c : Col) (x : Bool) : Columns :=
  fun j => if j = c then s c ++ [x] else s j

private def paRep (H : Nat) (s : Columns) : Rep :=
  ⟨H, fun c => ⟨(s c).length,
    (s c).foldr (fun isW acc => acc * 2 + (if isW then 0 else 1)) 0⟩⟩

private theorem paBlackBit (xs : List Bool) (y : Nat) (hy : y < xs.length) :
    (xs.foldr (fun (isW : Bool) (acc : Nat) => acc * 2 + (if isW then 0 else 1)) 0).testBit y = !xs[y] := by
  induction xs generalizing y with
  | nil => simp at hy
  | cons x xs ih =>
    cases y with
    | zero => cases x <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ y =>
      have h : y < xs.length := Nat.lt_of_succ_lt_succ hy
      rw [List.foldr_cons, Nat.testBit_succ, List.getElem_cons_succ]
      rw [← ih y h]
      apply congrArg (fun n : Nat => n.testBit y)
      cases x <;> simp <;> omega

private theorem paRep_pos (H : Nat) (s : Columns) : (paRep H s).pos = pureAirCols H s := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    change (if y < (s c).length then Cell.stone (!_) else Cell.air) =
      (if h : y < (s c).length then Cell.stone ((s c)[y]'h) else Cell.air)
    by_cases h : y < (s c).length
    · simp [h]
      exact paBlackBit (s c) y h
    · simp [h]

private theorem pureAirCols_play (H : Nat) (s : Columns) (c : Col) (x : Bool) :
    play (pureAirCols H s) c x = pureAirCols H (paPut s c x) := by
  refine Pos.ext rfl (funext fun j => ?_)
  by_cases hj : j = c
  · subst hj; simp [play, pureAirCols, paPut, put_colAxis]
  · simp [play, pureAirCols, paPut, hj]

private theorem pureAirCols_free (H : Nat) (s : Columns) (c : Col) :
    Free (pureAirCols H s) c ↔ (s c).length < H := by
  simp [Free, pureAirCols, colAxis, Nat.lt_iff_add_one_le]

private theorem pureAirCols_mirror (H : Nat) (s : Columns) :
    Complete.mirrorPos (pureAirCols H s) = pureAirCols H (fun c => s (Complete.mirrorCol c)) := rfl

private theorem colAxis_read_stone {xs : List Bool} {r : Nat} {x : Bool}
    (h : (colAxis xs).read r = .stone x) : 0 < r ∧ r ≤ xs.length := by
  cases r with
  | zero => simp [colAxis] at h
  | succ y =>
    by_cases hy : y < xs.length <;> simp [colAxis, hy] at h
    exact ⟨Nat.zero_lt_succ _, hy⟩

private theorem pureAirPos_eq (H : Nat) (s : Columns) : pureAirPos H s = pureAirCols H s := by
  refine Pos.ext rfl (funext fun c => Axis.ext rfl (funext fun r => ?_))
  cases r with
  | zero => rfl
  | succ y =>
    change (if y < (s c).length then
      Cell.stone (if y < (s c).length then ((s c)[y]?).getD false else _) else Cell.air) = _
    by_cases h : y < (s c).length <;> simp [pureAirCols, colAxis, h]

private theorem tallColZero_eq (H : Nat) (s : Columns) (t : Col) (pre : List Bool) :
    tallColExtendedPos H s t pre 0 = pureAirCols H (fun c => if c = t then pre else s c) := by
  refine Pos.ext rfl (funext fun c => ?_)
  by_cases hc : c = t
  · subst c
    simp only [tallColExtendedPos, pureAirCols, ite_eq_left, Nat.mul_zero, Nat.add_zero]
    refine Axis.ext rfl (funext fun r => ?_)
    cases r with
    | zero => rfl
    | succ y =>
      change (if y < pre.length then
        Cell.stone (if y < pre.length then (pre[y]?).getD false else _) else Cell.air) = _
      by_cases h : y < pre.length <;> simp [colAxis, h]
  · simp only [tallColExtendedPos, ite_eq_right hc, pureAirPos_eq, pureAirCols]

private theorem pos6_eq_pureAirCols {H : Nat} {p : Pos6} {s : Columns}
    (hh : p.ht = fun c => (s c).length)
    (hb : p.bm = fun c => ((paRep H s).cols c).black) : pos6ToPos H p = pureAirCols H s := by
  rw [← paRep_pos]
  change Complete.board6ToPos H ⟨p.ht, fun c y => (p.bm c).testBit y⟩ = _
  rw [hh, hb]
  rfl

private theorem rep_eq_pureAirCols {p : Rep} {H : Nat} {s : Columns}
    (hh : p.h = H) (hc : p.cols = (paRep H s).cols) : p.pos = pureAirCols H s := by
  rw [← paRep_pos]
  apply congrArg Rep.pos
  cases p
  cases hh
  cases hc
  rfl

private theorem win_of_pos_eq {turn : Bool} {p q : Pos} (win : WWin turn p) (eqp : p = q) :
    WWin turn q := eqp ▸ win

private theorem win_of_cols_eq {turn : Bool} {H : Nat} {s t : Columns}
    (win : WWin turn (pureAirCols H s)) (cols : s = t) : WWin turn (pureAirCols H t) :=
  cols ▸ win

private theorem win_of_pureAirPos {turn : Bool} {H : Nat} {s t : Columns}
    (win : WWin turn (pureAirPos H s)) (cols : s = t) : WWin turn (pureAirCols H t) :=
  win_of_cols_eq (win_of_pos_eq win (pureAirPos_eq H s)) cols

private theorem pa_four_equiv {s : Columns} {K H : Nat} (hk : K ≤ H)
    (hlen : ∀ c : Col, (s c).length ≤ K) (who : Bool) :
    Four (pureAirCols H s) who ↔ Four (pureAirCols K s) who := by
  constructor
  · intro ⟨cs, off, z, pat, hz, cells⟩
    refine ⟨cs, off, z, pat, hz, fun i => ?_⟩
    have rd := (cells i).2
    exact ⟨Nat.le_trans (colAxis_read_stone rd).2 (hlen (cs i)), rd⟩
  · intro ⟨cs, off, z, pat, hz, cells⟩
    exact ⟨cs, off, z, pat, hz, fun i => ⟨Nat.le_trans (cells i).1 hk, (cells i).2⟩⟩

private theorem pa_four_iff {s : Columns} {K H : Nat} (hk : K ≤ H)
    (hlen : ∀ c : Col, (s c).length ≤ K) (who : Bool) :
    Four (pureAirCols H s) who ↔ repFour (paRep K s) who = true := by
  rw [pa_four_equiv hk hlen who, ← paRep_pos K s]
  exact (repFour_spec _ _).symm

private theorem pa_live_of_K (K : Nat) (s : Columns)
    (hlen : ∀ c : Col, (s c).length ≤ K)
    (hb : repFour (paRep K s) false = false) (hw : repFour (paRep K s) true = false)
    (hfree : ∃ c : Col, (s c).length < K)
    {H : Nat} (hk : K ≤ H) : Live (pureAirCols H s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pa_four_iff hk hlen false, hb]
  · simp [pa_four_iff hk hlen true, hw]
  · obtain ⟨c, hc⟩ := hfree
    exact ⟨c, (pureAirCols_free H s c).mpr (Nat.lt_of_lt_of_le hc hk)⟩

private theorem pa_imm_four_of_K {s : Columns} {turn : Bool} (K : Nat)
    (hlen : ∀ c : Col, (s c).length ≤ K)
    (hw : repFour (paRep K s) true = true) (hb : repFour (paRep K s) false = false)
    {H : Nat} (hk : K ≤ H) : SW.WWin turn (pureAirCols H s) := by
  apply wwin_terminal_of_four
  · exact (pa_four_iff hk hlen true).mpr hw
  · simp [pa_four_iff hk hlen false, hb]

private theorem pa_white_step {s : Columns} {H K : Nat} (hk : K ≤ H)
    (live : Live (pureAirCols H s)) (c : Col) (hc : (s c).length < K)
    (next : SW.WWin false (pureAirCols H (paPut s c true))) :
    SW.WWin true (pureAirCols H s) := by
  refine WWin.white live c ((pureAirCols_free H s c).mpr (Nat.lt_of_lt_of_le hc hk)) ?_
  simpa only [pureAirCols_play] using next

private theorem pa_black_step {s : Columns} {H : Nat}
    (live : Live (pureAirCols H s))
    (h0 : Free (pureAirCols H s) 0 → SW.WWin true (pureAirCols H (paPut s 0 false)))
    (h1 : Free (pureAirCols H s) 1 → SW.WWin true (pureAirCols H (paPut s 1 false)))
    (h2 : Free (pureAirCols H s) 2 → SW.WWin true (pureAirCols H (paPut s 2 false)))
    (h3 : Free (pureAirCols H s) 3 → SW.WWin true (pureAirCols H (paPut s 3 false)))
    (h4 : Free (pureAirCols H s) 4 → SW.WWin true (pureAirCols H (paPut s 4 false)))
    (h5 : Free (pureAirCols H s) 5 → SW.WWin true (pureAirCols H (paPut s 5 false))) :
    SW.WWin false (pureAirCols H s) := by
  refine WWin.black live fun c free => ?_
  have six : ∀ k : Col, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  rw [pureAirCols_play]
  rcases six c with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 free
  · exact h1 free
  · exact h2 free
  · exact h3 free
  · exact h4 free
  · exact h5 free

private theorem tableFile_cone_sound {f : TableFile}
    (hr : f.rootCheck = true) (ht : f.table.check = true) :
    ∀ r, SW.Cone f.root.pos r → SW.WWin f.rootRef.whiteTurn r := by
  have wins := SWTable.sound ht
  have st := Complete.board6ToPos_stacks f.root.h f.root.board
  intro r path
  have ext : ∀ {S : Pos → Prop}, Complete.Represented S f.root.pos → Complete.Represented S r := by
    intro S ⟨b, hb, h⟩
    cases h with
    | inl d => exact ⟨b, hb, .inl (cone_trans d path)⟩
    | inr d => exact ⟨b, hb, .inr (cone_trans d path)⟩
  cases e : f.rootRef with
  | black i m =>
    simp only [TableFile.rootCheck, e] at hr
    apply represented_wins wins.1 (ext ?_)
    apply link_ok (fetch := f.table.blackAt) _ st hr
    intro j b h
    cases j with
    | leaf idx => exact .inl (fetch_ok h)
    | node idx => exact .inr (fetch_ok h)
  | white i m =>
    simp only [TableFile.rootCheck, e] at hr
    exact represented_wins wins.2 (ext (link_ok (fun _ _ h => fetch_ok h) st hr))

private theorem lift_table_pureAir {f : TableFile} (K : Nat)
    (hr : f.rootCheck = true) (ht : f.table.check = true)
    (hkeven : K % 2 = 0) (hwt : f.rootRef.whiteTurn = true)
    {s : Columns} (hs : f.root.pos = pureAirCols K s)
    (hroom : ∀ c : Col, (s c).length + 5 ≤ K)
    {H : Nat} (heven : H % 2 = 0) (hh : K ≤ H) :
    SW.WWin true (pureAirCols H s) := by
  have st := Complete.board6ToPos_stacks f.root.h f.root.board
  have room : ∀ c : Col, (f.root.pos.col c).top + 4 ≤ f.root.pos.h := by
    intro c
    rw [hs]
    have := hroom c
    change (s c).length + 1 + 4 ≤ K
    omega
  have c1 := airExtendPos_in_cone f.root.pos st room ((H - K) / 2)
  have eqpos : airExtendPos f.root.pos ((H - K) / 2) = pureAirCols H s := by
    rw [hs]
    refine Pos.ext (by change K + 2 * ((H - K) / 2) = H; omega) rfl
  rw [eqpos] at c1
  exact hwt ▸ tableFile_cone_sound hr ht _ c1

private theorem gCone_pureAir_invariant {b0 d : GBoard}
    (heven : b0.h % 2 = 0)
    (hc0lo : 1 ≤ (b0.cols 0).length)
    (hlen : ∀ c : Col, (b0.cols c).length ≤ 4)
    (path : GCone b0 d) :
    d.h % 2 = 0 ∧ b0.h ≤ d.h ∧ d.cols = b0.cols := by
  induction path with
  | refl => exact ⟨heven, Nat.le_refl _, rfl⟩
  | @step R _ r hC ih =>
    rcases ih with ⟨ihEv, ihGe, ihCols⟩
    have hcb := clearG_bounds hC
    have h0 := clearG_col_dichotomy hC 0
    have h0hi := hlen 0
    have hr4 : 4 ≤ r := by
      rw [ihCols] at h0
      omega
    have hcols : (stretchBoardG R r hC).cols = R.cols := by
      funext c
      have hle : (R.cols c).length ≤ r := by rw [ihCols]; exact Nat.le_trans (hlen c) hr4
      simp only [stretchBoardG, stretchColG]
      by_cases hr1 : 1 ≤ r
      · have hnot : ¬ r < (R.cols c).length := by omega
        simp [hr1, hnot]
      · omega
    exact ⟨by change (R.h + 2) % 2 = 0; omega,
           by change b0.h ≤ R.h + 2; omega,
           hcols.trans ihCols⟩

private theorem ext_from_cols (wt : Bool) (s : Columns)
    (hroot : ∀ H : Nat, H % 2 = 0 → 8 ≤ H → SW.WWin wt (pureAirCols H s))
    (hc0 : 1 ≤ (s 0).length) (hclen : ∀ c : Col, (s c).length ≤ 4) :
    ∀ (fit : (paRep 8 s).Fits) d, GCone ((paRep 8 s).gBoard fit) d → SW.WWin wt (gBoardToPos d) := by
  intro fit d path
  let b0 := (paRep 8 s).gBoard fit
  have hb0pos : gBoardToPos b0 = pureAirCols 8 s :=
    (Rep.gBoard_pos _ fit).trans (paRep_pos 8 s)
  have hb0h : b0.h = 8 := congrArg Pos.h hb0pos
  have hcol_len (c : Col) : (b0.cols c).length = (s c).length := by
    have h1 := congrArg (fun p : Pos => (p.col c).top) hb0pos
    change ((b0.cols c).map Bool.not).length + 1 = (s c).length + 1 at h1
    simpa using h1
  have b0_c0 : 1 ≤ (b0.cols 0).length := (hcol_len 0) ▸ hc0
  have b0_len (c : Col) : (b0.cols c).length ≤ 4 := (hcol_len c) ▸ hclen c
  obtain ⟨d_ev, d_ge, d_cols⟩ := gCone_pureAir_invariant (b0 := b0) (by rw [hb0h]) b0_c0 b0_len path
  have hdpos : gBoardToPos d = pureAirCols d.h s := by
    refine Pos.ext rfl ?_
    have hcb : (gBoardToPos d).col = (gBoardToPos b0).col := by
      funext c; change colAxis ((d.cols c).map Bool.not) = colAxis ((b0.cols c).map Bool.not)
      rw [d_cols]
    rw [hcb, hb0pos]
    rfl
  rw [hdpos]
  exact hroot d.h d_ev (hb0h ▸ d_ge)

-- ============================================================================
-- Individual PureAir root proofs (#2, #6, #7, #8, #9 direct; then #5, #10..#12, #3, #4, #1)
-- ============================================================================

private theorem win_r2 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "W" "BWW" "B" "")) := by
  exact win_of_pureAirPos (Generated.PureAir.M5W4.win H ev hh) (funext (by decide))

private theorem win_r6 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "BW" "B" "WW" "BWB" "" "")) := by
  exact win_of_pureAirPos (Generated.PureAir.A4_2.win H ev hh) (funext (by decide))

private theorem win_r7 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "BW" "" "WWB" "BWB" "" "")) := by
  exact win_of_pureAirPos (Generated.PureAir.A4_3.win H ev hh) (funext (by decide))

private theorem win_r8 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "BW" "" "WW" "BWBB" "" "")) := by
  exact win_of_pureAirPos (Generated.PureAir.A4_4.win H ev hh) (funext (by decide))

private theorem win_r9 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WW" "BWB" "BW" "")) := by
  exact win_of_pureAirPos (Generated.PureAir.A4_5.win H ev hh) (funext (by decide))

private theorem win_r5 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin true (pureAirCols H (paCols "B" "" "W" "BW" "" "B")) := by
  let s := paCols "B" "" "W" "BW" "" "B"
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_white_step hh hlive 3 (by decide) ?_
  exact win_of_pureAirPos (Generated.PureAir.M6W4.win H ev hh) (funext (by decide))

private theorem win_r10_j2 (H : Nat) (ev : H % 2 = 0) (hh : 10 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WBWBWBWBW" "BWWWB" "B" "")) := by
  let s := paCols "B" "" "WBWBWBWBW" "BWWWB" "B" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 10 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 10 (paPut s 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J2B1.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 10 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J2B2.win H ev hh) (funext (by decide))
  · by_cases h10 : H = 10
    · subst h10
      refine pa_white_step (K := 10) (Nat.le_refl 10)
        (pa_live_of_K 10 (paPut s 2 false)
          (by decide) (by decide) (by decide) ⟨1, by decide⟩ (Nat.le_refl 10)) 3 (by decide) ?_
      exact win_of_pos_eq Generated.PureAir.X2Fin.win
        (pos6_eq_pureAirCols (funext (by decide)) (funext (by decide)))
    · have hh12 : 12 ≤ H := by omega
      refine pa_white_step hh12 (pa_live_of_K 12 (paPut s 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh12) 2 (by decide) ?_
      exact win_of_cols_eq (win_of_pos_eq (Generated.PureAir.TallX.win 0 H ev (by omega))
        (tallColZero_eq ..)) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 10 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J2B4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 10 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J2B5.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 10 (paPut s 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J2B6.win H ev hh) (funext (by decide))

private theorem win_r10_j1 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WBWBWBW" "BWWWB" "B" "")) := by
  let s := paCols "B" "" "WBWBWBW" "BWWWB" "B" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J1B1.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J1B2.win H ev hh) (funext (by decide))
  · by_cases h8 : H = 8
    · subst h8
      refine pa_white_step (K := 8) (Nat.le_refl 8)
        (pa_live_of_K 8 (paPut s 2 false)
          (by decide) (by decide) (by decide) ⟨1, by decide⟩ (Nat.le_refl 8)) 3 (by decide) ?_
      exact win_of_pos_eq Generated.PureAir.X1Fin.win
        (pos6_eq_pureAirCols (funext (by decide)) (funext (by decide)))
    · have hh10 : 10 ≤ H := by omega
      refine pa_white_step hh10 (pa_live_of_K 10 (paPut s 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh10) 2 (by decide) ?_
      exact win_of_cols_eq (win_r10_j2 H ev hh10) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J1B4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J1B5.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.J1B6.win H ev hh) (funext (by decide))

private theorem win_r10_j0 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WBWBW" "BWWWB" "B" "")) := by
  let s := paCols "B" "" "WBWBW" "BWWWB" "B" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.XB1.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.XB2.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_cols_eq (win_r10_j1 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.XB4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.XB5.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.XB6.win H ev hh) (funext (by decide))

private theorem win_r10 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin true (pureAirCols H (paCols "B" "" "WBWB" "BW" "" "")) := by
  let s := paCols "B" "" "WBWB" "BW" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_white_step hh hlive 3 (by decide) ?_
  let s1 := paPut s 3 true
  have hlive1 : Live (pureAirCols H s1) := pa_live_of_K 8 s1
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A33B1.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A33B2.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A33B3.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A33B4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    let s2 := paPut (paPut s1 4 false) 3 true
    -- Column 3 holds BWWW. A Black move elsewhere leaves a vertical four for White.
    have hlive2 : Live (pureAirCols H s2) := pa_live_of_K 8 s2
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
    refine pa_black_step hlive2 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 0 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 1 false)
        (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 3 (by decide) ?_
      exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 3 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_cols_eq (win_r10_j0 H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 4 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 5 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A33B6.win H ev hh) (funext (by decide))

private theorem win_r11_j1 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "BB" "" "WWWBWBW" "BWB" "" "")) := by
  let s := paCols "BB" "" "WWWBWBW" "BWB" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · by_cases h8 : H = 8
    · subst h8
      exact win_of_pos_eq Generated.SWTables.A4air_a_j1_B1_H8.win (rep_eq_pureAirCols rfl (funext (by decide)))
    · by_cases h10 : H = 10
      · subst h10
        exact win_of_pos_eq Generated.SWTables.A4air_a_j1_B1.win (rep_eq_pureAirCols rfl (funext (by decide)))
      · have hh12 : 12 ≤ H := by omega
        have hrc := IndexedFile.root_checked (s := Generated.SWTables.A4air_a_j1_B1_H12.win.rows) (by decide +kernel)
        exact lift_table_pureAir (f := Generated.SWTables.A4air_a_j1_B1_H12.win.file) 12 hrc Generated.SWTables.A4air_a_j1_B1_H12.win.checked
          (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh12
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A41J1B2.win H ev hh) (funext (by decide))
  · by_cases h8 : H = 8
    · subst h8
      refine pa_white_step (K := 8) (Nat.le_refl 8)
        (pa_live_of_K 8 (paPut s 2 false)
          (by decide) (by decide) (by decide) ⟨1, by decide⟩ (Nat.le_refl 8)) 3 (by decide) ?_
      exact win_of_pos_eq Generated.PureAir.A41Fin.win
        (pos6_eq_pureAirCols (funext (by decide)) (funext (by decide)))
    · have hh10 : 10 ≤ H := by omega
      refine pa_white_step hh10 (pa_live_of_K 10 (paPut s 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh10) 2 (by decide) ?_
      exact win_of_cols_eq (win_of_pos_eq (Generated.PureAir.TallA41.win 0 H ev (by omega))
        (tallColZero_eq ..)) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A41J1B4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A41J1B5.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A41J1B6.win H ev hh) (funext (by decide))

private theorem win_r11 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin true (pureAirCols H (paCols "BB" "" "WW" "BWB" "" "")) := by
  let s := paCols "BB" "" "WW" "BWB" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_white_step hh hlive 2 (by decide) ?_
  let s1 := paPut s 2 true
  have hlive1 : Live (pureAirCols H s1) := pa_live_of_K 8 s1
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    let s2 := paPut (paPut s1 2 false) 2 true
    have hlive2 : Live (pureAirCols H s2) := pa_live_of_K 8 s2
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
    refine pa_black_step hlive2 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 0 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A41B1.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 1 false)
        (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A41B2.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_cols_eq (win_r11_j1 H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 3 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A41B4.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 4 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A41B5.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 5 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A41B6.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh

private theorem win_r12_j1 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WWWBWBW" "BWB" "" "B")) := by
  let s := paCols "B" "" "WWWBWBW" "BWB" "" "B"
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A46J1B1.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A46J1B2.win H ev hh) (funext (by decide))
  · by_cases h8 : H = 8
    · subst h8
      refine pa_white_step (K := 8) (Nat.le_refl 8)
        (pa_live_of_K 8 (paPut s 2 false)
          (by decide) (by decide) (by decide) ⟨1, by decide⟩ (Nat.le_refl 8)) 3 (by decide) ?_
      exact win_of_pos_eq Generated.PureAir.A46Fin.win
        (pos6_eq_pureAirCols (funext (by decide)) (funext (by decide)))
    · have hh10 : 10 ≤ H := by omega
      refine pa_white_step hh10 (pa_live_of_K 10 (paPut s 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh10) 2 (by decide) ?_
      exact win_of_cols_eq (win_of_pos_eq (Generated.PureAir.TallA46.win 0 H ev (by omega))
        (tallColZero_eq ..)) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A46J1B4.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A46J1B5.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact win_of_pureAirPos (Generated.PureAir.A46J1B6.win H ev hh) (funext (by decide))

private theorem win_r12 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin true (pureAirCols H (paCols "B" "" "WW" "BWB" "" "B")) := by
  let s := paCols "B" "" "WW" "BWB" "" "B"
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_white_step hh hlive 2 (by decide) ?_
  let s1 := paPut s 2 true
  have hlive1 : Live (pureAirCols H s1) := pa_live_of_K 8 s1
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 0 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    let s2 := paPut (paPut s1 2 false) 2 true
    have hlive2 : Live (pureAirCols H s2) := pa_live_of_K 8 s2
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
    refine pa_black_step hlive2 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 0 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A46B1.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 1 false)
        (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A46B2.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 2 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_cols_eq (win_r12_j1 H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 3 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A46B4.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 4 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A46B5.win H ev hh) (funext (by decide))
    · refine pa_white_step hh (pa_live_of_K 8 (paPut s2 5 false)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
      exact win_of_pureAirPos (Generated.PureAir.A46B6.win H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s1 5 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    exact pa_imm_four_of_K 8 (by decide) (by decide) (by decide) hh

private theorem win_r3 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "WW" "BWB" "" "")) := by
  let s := paCols "B" "" "WW" "BWB" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · exact win_of_cols_eq (win_r11 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 1 false)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_cols_eq (win_r6 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_cols_eq (win_r7 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 3 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 0 (by decide) ?_
    exact win_of_cols_eq (win_r8 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 4 (by decide) ?_
    exact win_of_cols_eq (win_r9 H ev hh) (funext (by decide))
  · exact win_of_cols_eq (win_r12 H ev hh) (funext (by decide))

private theorem win_r4 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin true (pureAirCols H (paCols "B" "" "W" "BWB" "" "")) := by
  let s := paCols "B" "" "W" "BWB" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_white_step hh hlive 2 (by decide) ?_
  exact win_of_cols_eq (win_r3 H ev hh) (funext (by decide))

private theorem win_r1 (H : Nat) (ev : H % 2 = 0) (hh : 8 ≤ H) :
    SW.WWin false (pureAirCols H (paCols "B" "" "W" "BW" "" "")) := by
  let s := paCols "B" "" "W" "BW" "" ""
  have hlive : Live (pureAirCols H s) := pa_live_of_K 8 s
    (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
  refine pa_black_step hlive ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
  · have hrc := IndexedFile.root_checked (s := Generated.SWTables.op34_upB8_m1_parent.win.rows) (by decide +kernel)
    exact lift_table_pureAir (f := Generated.SWTables.op34_upB8_m1_parent.win.file) 8 hrc Generated.SWTables.op34_upB8_m1_parent.win.checked
      (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
  · have hrc := IndexedFile.root_checked (s := Generated.SWTables.op34_upB8_m2_parent.win.rows) (by decide +kernel)
    exact lift_table_pureAir (f := Generated.SWTables.op34_upB8_m2_parent.win.file) 8 hrc Generated.SWTables.op34_upB8_m2_parent.win.checked
      (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 2 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 2 (by decide) ?_
    let s1 := paPut (paPut s 2 false) 2 true
    have hlive1 : Live (pureAirCols H s1) := pa_live_of_K 8 s1
      (by decide) (by decide) (by decide) ⟨0, by decide⟩ hh
    refine pa_black_step hlive1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _
    · have hrc := IndexedFile.root_checked (s := Generated.SWTables.gap_j34_3_1.win.rows) (by decide +kernel)
      exact lift_table_pureAir (f := Generated.SWTables.gap_j34_3_1.win.file) 8 hrc Generated.SWTables.gap_j34_3_1.win.checked
        (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
    · have hrc := IndexedFile.root_checked (s := Generated.SWTables.gap_j34_3_2.win.rows) (by decide +kernel)
      exact lift_table_pureAir (f := Generated.SWTables.gap_j34_3_2.win.file) 8 hrc Generated.SWTables.gap_j34_3_2.win.checked
        (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
    · exact win_of_cols_eq (win_r10 H ev hh) (funext (by decide))
    · have hrc := IndexedFile.root_checked (s := Generated.SWTables.A3_4.win.rows) (by decide +kernel)
      exact lift_table_pureAir (f := Generated.SWTables.A3_4.win.file) 8 hrc Generated.SWTables.A3_4.win.checked
        (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
    · have hrc := IndexedFile.root_checked (s := Generated.SWTables.gap_j34_3_5.win.rows) (by decide +kernel)
      exact lift_table_pureAir (f := Generated.SWTables.gap_j34_3_5.win.file) 8 hrc Generated.SWTables.gap_j34_3_5.win.checked
        (by decide) rfl (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
    · have hrc := IndexedFile.root_checked (s := Generated.SWTables.gap_j34_3_6.win.rows) (by decide +kernel)
      have hw := lift_table_pureAir (f := Generated.SWTables.gap_j34_3_6.win.file) 8 hrc Generated.SWTables.gap_j34_3_6.win.checked
        (by decide) rfl (s := paCols "B" "" "BW" "WBW" "" "B") (rep_eq_pureAirCols rfl (funext (by decide))) (by decide) ev hh
      have hmir : Complete.mirrorPos (pureAirCols H (paCols "B" "" "BW" "WBW" "" "B")) =
          pureAirCols H (paPut s1 5 false) := by
        rw [pureAirCols_mirror]
        exact congrArg (pureAirCols H) (funext (by decide))
      exact hmir ▸ (Complete.mirror_wwin true _).mpr hw
  · exact win_of_cols_eq (win_r4 H ev hh) (funext (by decide))
  · refine pa_white_step hh (pa_live_of_K 8 (paPut s 4 false)
      (by decide) (by decide) (by decide) ⟨1, by decide⟩ hh) 3 (by decide) ?_
    exact win_of_cols_eq (win_r2 H ev hh) (funext (by decide))
  · exact win_of_cols_eq (win_r5 H ev hh) (funext (by decide))

def provedPureAirExtCerts : Array (Bool × Rep) := #[
  (false, paRep 8 (paCols "B" "" "W" "BW" "" "")),
  (false, paRep 8 (paCols "B" "" "W" "BWW" "B" "")),
  (false, paRep 8 (paCols "B" "" "WW" "BWB" "" "")),
  (true,  paRep 8 (paCols "B" "" "W" "BWB" "" "")),
  (true,  paRep 8 (paCols "B" "" "W" "BW" "" "B")),
  (false, paRep 8 (paCols "BW" "B" "WW" "BWB" "" "")),
  (false, paRep 8 (paCols "BW" "" "WWB" "BWB" "" "")),
  (false, paRep 8 (paCols "BW" "" "WW" "BWBB" "" "")),
  (false, paRep 8 (paCols "B" "" "WW" "BWB" "BW" "")),
  (true,  paRep 8 (paCols "B" "" "WBWB" "BW" "" "")),
  (true,  paRep 8 (paCols "BB" "" "WW" "BWB" "" "")),
  (true,  paRep 8 (paCols "B" "" "WW" "BWB" "" "B"))
]

theorem provedPureAirExtCerts_sound : ExtCertsSound provedPureAirExtCerts := by
  intro i e hi
  match i with
  | 0 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r1 (by decide) (by decide)
  | 1 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r2 (by decide) (by decide)
  | 2 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r3 (by decide) (by decide)
  | 3 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols true  _ win_r4 (by decide) (by decide)
  | 4 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols true  _ win_r5 (by decide) (by decide)
  | 5 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r6 (by decide) (by decide)
  | 6 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r7 (by decide) (by decide)
  | 7 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r8 (by decide) (by decide)
  | 8 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols false _ win_r9 (by decide) (by decide)
  | 9 => simp only [provedPureAirExtCerts] at hi; cases hi
         exact ext_from_cols true  _ win_r10 (by decide) (by decide)
  | 10 => simp only [provedPureAirExtCerts] at hi; cases hi
          exact ext_from_cols true  _ win_r11 (by decide) (by decide)
  | 11 => simp only [provedPureAirExtCerts] at hi; cases hi
          exact ext_from_cols true  _ win_r12 (by decide) (by decide)
  | n + 12 => simp [provedPureAirExtCerts] at hi

end PairLeaf180.AllEven

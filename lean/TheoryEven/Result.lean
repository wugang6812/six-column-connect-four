import TheoryEven.Long23
import TheoryEven.ShortEight
import TheoryEven.ShortTen
import TheoryEven.MiddleTen
import TheoryEven.HighTwelve
import TheoryEven.Climb
import TheoryEven.Wings
import TheoryEven.Bases
import TheoryEven.Game

/-! ## LastCentre -/

/-!
At the five-stone central tower, 1 and 5 require separate responses.
The only additional height split belongs to the history 233333531151.
At seven or more central stones the tower induction takes over.
-/
namespace C4EvenTheory.Tower23
open Book

private theorem hard (m : Nat) (hm : 5 ≤ m) :
    WinFor false (exchange (exchange (exchange (spine (2*m) 2) 5 3) 1 1) 5 1) := by
  rcases (show m = 5 ∨ 6 ≤ m by omega) with rfl | tall
  · exact ShortTen.win233333531151
  · exact HighTwelve.win233333531151 _ tall

private theorem change (m : Nat) (hm : 5 ≤ m) :
    WinFor false (exchange (exchange (spine (2*m) 2) 5 3) 1 1) := by
  refine attack ⟨1,?_⟩ ?_
  · change 2 < 2*m;omega
  intro i _
  rcases six_files i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact respond 5 (show 1 < 2*m by omega) (MiddleTen.win233333531105 m hm)
  · exact respond 3 (show 6 < 2*m by omega) (MiddleTen.win233333531113 m hm)
  · exact respond 5 (show 1 < 2*m by omega) (MiddleTen.win233333531125 m hm)
  · exact respond 5 (show 1 < 2*m by omega) (MiddleTen.win233333531135 m hm)
  · exact respond 5 (show 1 < 2*m by omega) (MiddleTen.win233333531145 m hm)
  · exact respond 1 (show 2 < 2*m by omega) (hard m hm)

theorem shortFive (m : Nat) (hm : 4 ≤ m) :
    WinFor false (exchange (stack (2*m) 2 0 0) 5 3) := by
  rcases (show m = 4 ∨ 5 ≤ m by omega) with rfl | tall
  · rw [base]; exact ShortEight.win23333353
  apply afterFive m 2 0 hm (by decide) (by omega) (by omega)
  · intro _
    rw [←step1,base]
    have swap (q : Board 6) : exchange (exchange q 5 3) 1 1 = exchange (exchange q 1 1) 5 3 := by
      unfold exchange
      rw [Frontier.commute _ 3 1 true false (by decide),
          Frontier.commute _ 5 1 false false (by decide),
          Frontier.commute _ 3 1 true true (by decide),
          Frontier.commute _ 5 1 false true (by decide)]
    rw [←swap]
    exact change m tall
  · rw [base];exact MiddleTen.win2333335352 m tall

theorem shortTower (m : Nat) (hm : 4 ≤ m) : WinFor false (spine (2*m) 2) := by
  rw [←base]
  apply grow m 2 0 hm (by decide) (by omega) (by omega) _ (fun _ => longTower m hm)
    (shortFive m hm)
  intro _
  rw [←step1,base]
  rcases (show m = 4 ∨ 5 ≤ m by omega) with rfl | tall
  · exact ShortEight.win23333311
  · exact MiddleTen.win23333311 m tall

end C4EvenTheory.Tower23

namespace C4EvenTheory
open Book

theorem next233 (m : Nat) (hm : 4 ≤ m) : Frontier.Next (2*m) 2 3 3 :=
  Outer.next233_of_repeat m hm ⟨3,Tower23.shortTower m hm⟩

theorem win23_all_even (m : Nat) (hm : 4 ≤ m) : WinFor false (root (2*m) 2 3) := by
  apply (Frontier.root_iff (by omega) _ _).mpr
  intro c
  rcases six_files c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact next230 _ hm
  · exact Eleven.next231 _ hm
  · exact next232 _ hm
  · exact next233 _ hm
  · exact next234 _ hm
  · exact Outer.next235 _ hm

end C4EvenTheory

/-! ## Result -/

/-!
White wins at every even height from four. The same three opening replies
work at every such height. The two-row case has a separate refutation.
-/
namespace PairLeaf180.AllEven

open C4EvenTheory C4EvenTheory.Book

theorem c4w6_even_through_six :
    (¬ SW.WWin false (emptyPos 2)) ∧
      SW.WWin false (emptyPos 4) ∧ SW.WWin false (emptyPos 6) :=
  ⟨c4w6_empty_6x2_not_wwin, Height4.empty_win, Height6.empty_win⟩

theorem opening_value (h : Nat) (b d : Fin 6) :
    WinFor false (root h b d) ↔
    SW.WWin false (SW.play (SW.play (emptyPos h) b false) d true) := by
  rw [win_iff, root, toSW_play, toSW_play, toSW_empty]

def Replies (h : Nat) : Prop :=
  (∃ d, WinFor false (root h 0 d)) ∧
  (∃ d, WinFor false (root h 1 d)) ∧
  (∃ d, WinFor false (root h 2 d))

theorem opening_iff (h : Nat) (hh : 2 ≤ h) :
    SW.WWin false (emptyPos h) ↔ Replies h := by
  constructor
  · intro w
    have answer (c : Fin 6) : ∃ d, WinFor false (root h c d) := by
      have p : WinFor true (play (empty 6 h) c false) := by
        cases (empty_iff h).mpr w with
        | terminal hit _ =>
          obtain ⟨cs,o,z,_,g⟩ := hit
          exact (Nat.not_lt_zero _ (g 0).2.1).elim
        | black _ all => exact all c (show 0 < h by omega)
      cases p with
      | terminal hit _ =>
        obtain ⟨cs,o,z,_,g⟩ := hit
        have mark := (g 0).2.2
        simp [play,empty] at mark
      | white _ d _ win => exact ⟨d,win⟩
    exact ⟨answer 0,answer 1,answer 2⟩
  · rintro ⟨⟨d,a⟩,⟨e,b⟩,⟨f,c⟩⟩
    exact three hh d e f a b c

/-- These choices work on both finite bases. No uniqueness is required. -/
theorem base_replies (h : Nat) (hh : h = 4 ∨ h = 6) :
    WinFor false (root h 0 3) ∧ WinFor false (root h 1 1) ∧ WinFor false (root h 2 3) := by
  rcases hh with rfl|rfl
  · exact ⟨Height4.win03,Height4.win11,Height4.win23⟩
  · exact ⟨Height6.win03,Height6.win11,Height6.win23⟩

theorem characterization_iff_tall_replies :
    ((¬ SW.WWin false (emptyPos 2)) ∧
      (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2*m)))) ↔
    (∀ m : Nat, 4 ≤ m → Replies (2*m)) := by
  constructor
  · exact fun w m hm => (opening_iff _ (by omega)).mp (w.2 m (by omega))
  · intro tall
    refine ⟨c4w6_empty_6x2_not_wwin,fun m hm => ?_⟩
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl|rfl|large
    · exact Height4.empty_win
    · exact Height6.empty_win
    · exact (opening_iff _ (by omega)).mpr (tall m large)

open Frontier

/-- Compatibility with the finite height statement. -/
theorem win03_through_eight (m : Nat) (hm : 2 ≤ m) (cap : m ≤ 4) :
    WinFor false (root (2*m) 0 3) := by
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl
  · exact Height4.win03
  · exact Height6.win03
  · exact win03_all_even 4 (by decide)

theorem after034 (m : Nat) (hm : 2 ≤ m) : Next (2*m) 0 3 4 := by
  by_cases high : 4 ≤ m
  · exact next034 m high
  · exact (root_iff (by omega : 3 ≤ 2*m) 0 3).mp (win03_through_eight m hm (by omega)) 4

theorem after115 (m : Nat) (hm : 2 ≤ m) : Next (2*m) 1 1 5 := by
  by_cases high : 4 ≤ m
  · exact next115 m high
  · have p := (base_replies (2*m) (by omega)).2.1
    exact (root_iff (by omega : 3 ≤ 2*m) 1 1).mp p 5

/-- The Wave 2 list of obligations, retained for comparison. -/
def Remaining (m : Nat) : Prop :=
  (5 ≤ m → ∀ c, c ≠ 4 → Next (2*m) 0 3 c) ∧
  (∀ c, c ≠ 5 → Next (2*m) 1 1 c) ∧
  (∀ c, c ≠ 0 → Next (2*m) 2 3 c)

def Chosen (m : Nat) : Prop :=
  WinFor false (root (2*m) 0 3) ∧ WinFor false (root (2*m) 1 1) ∧
    WinFor false (root (2*m) 2 3)

theorem chosen_iff (m : Nat) (hm : 4 ≤ m) : Chosen m ↔ Remaining m := by
  have high : 3 ≤ 2*m := by omega
  simp only [Chosen,root_iff high]
  constructor
  · exact fun ⟨a,b,c⟩ => ⟨fun _ i _ => a i,fun i _ => b i,fun i _ => c i⟩
  · rintro ⟨a,b,c⟩
    have first (i) : Next (2*m) 0 3 i := by
      by_cases e : i = 4
      · subst i; exact next034 _ hm
      by_cases h : 5 ≤ m
      · exact a h i e
      · exact (root_iff high 0 3).mp (win03_through_eight _ (by omega) (by omega)) i
    refine ⟨first,?_,?_⟩
    · intro i
      by_cases e : i = 5
      · subst i; exact next115 _ hm
      · exact b i e
    · intro i
      by_cases e : i = 0
      · subst i; exact (shared _).mp (first 2)
      · exact c i e

theorem selected_openings_iff :
    (∀ m : Nat, 2 ≤ m → Chosen m) ↔ (∀ m : Nat, 4 ≤ m → Remaining m) := by
  constructor
  · exact fun w m hm => (chosen_iff m hm).mp (w m (by omega))
  · intro w m hm
    by_cases high : 4 ≤ m
    · exact (chosen_iff m high).mpr (w m high)
    · exact base_replies (2*m) (by omega)

/-- Conditional assembly. The fixed choices suffice for the original
    characterization, which only requires some reply at each height. -/
theorem of_remaining (tail : ∀ m : Nat, 4 ≤ m → Remaining m) :
    (¬ SW.WWin false (emptyPos 2)) ∧
      ∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2*m)) := by
  refine ⟨c4w6_empty_6x2_not_wwin,fun m hm => ?_⟩
  obtain ⟨a,b,c⟩ := selected_openings_iff.mpr tail m hm
  exact three (by omega) 3 1 3 a b c


/-- All three fixed replies work simultaneously, including at the two base heights. -/
theorem chosen_all_even (m : Nat) (hm : 2 ≤ m) : Chosen m := by
  by_cases high : 4 ≤ m
  · exact ⟨win03_all_even m high,win11_all_even m high,win23_all_even m high⟩
  exact base_replies (2*m) (by omega)

theorem tall_replies (m : Nat) (hm : 4 ≤ m) : Replies (2*m) := by
  obtain ⟨w,e,c⟩ := chosen_all_even m (by omega)
  exact ⟨⟨3,w⟩,⟨1,e⟩,⟨3,c⟩⟩

theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
      (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2*m))) :=
  characterization_iff_tall_replies.mpr tall_replies

theorem c4w6_all_even_win (m : Nat) (hm : 2 ≤ m) : SW.WWin false (emptyPos (2*m)) :=
  c4w6_all_even_characterization.2 m hm

end PairLeaf180.AllEven

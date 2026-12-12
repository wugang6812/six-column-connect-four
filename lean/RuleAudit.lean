import OddOpeningGlue
import SpecSanity

open PairLeaf180.SW C4W6OddWin
namespace Landing

theorem sameEmpty (H : Nat) : C4W6OddWin.emptyPos H = PairLeaf180.AllEven.emptyPos H := rfl

theorem exclusive {p : Pos} {t : Bool} (b : BWin t p) : ¬ WWin t p := by
  induction b with
  | terminal black _ => exact PairLeaf180.AllEven.wwin_not_of_black_four black
  | white live _ ih =>
    intro w
    cases w with
    | terminal white _ => exact live.2.1 white
    | white _ c h child => exact ih c h child
  | black live c free _ ih =>
    intro w
    cases w with
    | terminal white _ => exact live.2.1 white
    | black _ all => exact ih (all c free)

theorem full_draw {p : Pos} {t : Bool} (full : ∀ c, ¬ Free p c)
    (nb : ¬ Four p false) (nw : ¬ Four p true) : ¬ BWin t p ∧ ¬ WWin t p :=
  ⟨bwin_not_full_no_black_four nb full, PairLeaf180.AllEven.wwin_not_full_no_white_four nw full⟩

theorem legal_step {p : Pos} (hs : ∀ c, Stack (p.col c))
    (hc : ∀ c, (p.col c).top ≤ p.h + 1) {i : Col} (f : Free p i) (x : Bool) :
    (∀ c, Stack ((play p i x).col c)) ∧
    (∀ c, ((play p i x).col c).top ≤ (play p i x).h + 1) :=
  ⟨PairLeaf180.AllEven.play_preserves_stack hs i x, PairLeaf180.AllEven.play_preserves_cap f hc x⟩
end Landing

import H5Defense
import H5Exchange
import DefendH5
import LowDraw
import SmallHeights

theorem sameEmpty5 : C4W6OddWin.emptyPos 5 = PairLeaf180.AllEven.emptyPos 5 := rfl

theorem draw5_not_wwin : ¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 5) :=
  C4W6OddWin.H5.preventWhite 5 C4W6OddWin.H5.preventExchanged

theorem draw5_not_wwin_even : ¬ PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 5) :=
  draw5_not_wwin

theorem draw5 :
    (¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 5)) ∧
    (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 5)) :=
  ⟨C4W6OddWin.not_bwin_empty_5, draw5_not_wwin⟩

theorem draw5_even :
    (¬ C4W6OddWin.BWin false (PairLeaf180.AllEven.emptyPos 5)) ∧
    (¬ PairLeaf180.SW.WWin false (PairLeaf180.AllEven.emptyPos 5)) :=
  draw5

theorem SmallDrawsAll :
    ((¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 1)) ∧
      (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 1))) ∧
    ((¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 2)) ∧
      (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 2))) ∧
    ((¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 3)) ∧
      (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 3))) ∧
    ((¬ C4W6OddWin.BWin false (C4W6OddWin.emptyPos 5)) ∧
      (¬ PairLeaf180.SW.WWin false (C4W6OddWin.emptyPos 5))) :=
  ⟨Landing.Low.draw1, Landing.draw2, Landing.Low.draw3, draw5⟩

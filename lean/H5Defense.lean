import H5Checks.B00
import H5Checks.B01
import H5Checks.B02
import H5Checks.B03
import H5Checks.B04
import H5Checks.B05
import H5Checks.B06
import H5Checks.B07
import H5Checks.B08
import H5Checks.B09
import H5Checks.B10
import H5Checks.B11
import H5Checks.B12
import H5Checks.B13
import H5Checks.B14
import H5Checks.B15

namespace C4W6OddWin.H5

private theorem allParts : cert.Parts 0 [214, 214, 214, 214, 214, 214, 214, 215, 214, 214, 214, 214, 214, 214, 214, 215] :=
  ⟨pass00, ⟨pass01, ⟨pass02, ⟨pass03, ⟨pass04, ⟨pass05, ⟨pass06, ⟨pass07, ⟨pass08, ⟨pass09, ⟨pass10, ⟨pass11, ⟨pass12, ⟨pass13, ⟨pass14, ⟨pass15, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem first : cert.root 2 false = true := by decide +kernel

theorem preventExchanged : ¬ BWin true (emptyPos 5) :=
  Book.prevent (by decide) allParts first

end C4W6OddWin.H5

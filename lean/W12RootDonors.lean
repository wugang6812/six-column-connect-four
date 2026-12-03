import W5Parent10
import W5Generated.Root168Structure.Main
import W5Generated.W12L1Gate.Main
import W5NewSW.BO0.Data
import W5Generated.M4.Data
import W5Generated.M24ViaM23.Main
import W5Generated.W1Branch.Data
import W5Generated.W8Branch.Data

namespace PairLeaf180.W5.W12RootDonors
open SW AllEven Generated

theorem rootOfDonors (bo : W5NewSW.BO0.win.file.table.check = true)
    (l1 : ConeWin W12L1Gate.board) (m4 : ConeWin M4.board)
    (w1 : ConeWin W1Branch.board) (w8 : ConeWin W8Branch.board) :
    ∀ q, Cone Parent10.low.pos q → WWin false q := by
  change ConeWin Root168Structure.board
  exact Root168Structure.win
    (swNodeAt (s := W5NewSW.BO0.win.rows) bo 0 _ (by decide +kernel))
    (bindCone (r := W12L1Gate.board) l1 (by decide +kernel))
    (bindCone (r := M4.board) m4 (by decide +kernel))
    (bindCone (r := M24ViaM23.board) M24ViaM23.win (by decide +kernel))
    (bindCone (r := M23.board) M23.win (by decide +kernel))
    (bindCone (r := W1Branch.board) w1 (by decide +kernel))
    (bindCone (r := W8Branch.board) w8 (by decide +kernel))

#print axioms rootOfDonors
end PairLeaf180.W5.W12RootDonors

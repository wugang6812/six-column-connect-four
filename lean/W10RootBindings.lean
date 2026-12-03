import W10RootExtData
import W10RootPure
import W10RootFrozen
import W10RootWing
namespace PairLeaf180.AllEven.W10RootBindings
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
open PairLeaf180.AllEven.W10RootExtData
theorem sound (a : ConeWin Parent10.low) (b : ConeWin Parent10.pivot)  : ExtCertsSound externals := by
  intro i e he
  match i with
  | 0 =>
    have eq : some (true,er0) = some e := he
    cases Option.some.inj eq
    exact (c4Win a b)
  | 1 =>
    have eq : some (false,er1) = some e := he
    cases Option.some.inj eq
    exact from1
  | 2 =>
    have eq : some (false,er2) = some e := he
    cases Option.some.inj eq
    exact from2
  | 3 =>
    have eq : some (false,er3) = some e := he
    cases Option.some.inj eq
    exact pure3
  | 4 =>
    have eq : some (false,er4) = some e := he
    cases Option.some.inj eq
    exact from4
  | 5 =>
    have eq : some (false,er5) = some e := he
    cases Option.some.inj eq
    exact from5
  | 6 =>
    have eq : some (true,er6) = some e := he
    cases Option.some.inj eq
    exact from6
  | 7 =>
    have eq : some (false,er7) = some e := he
    cases Option.some.inj eq
    exact from7
  | 8 =>
    have eq : some (false,er8) = some e := he
    cases Option.some.inj eq
    exact from8
  | 9 =>
    have eq : some (false,er9) = some e := he
    cases Option.some.inj eq
    exact from9
  | 10 =>
    have eq : some (false,er10) = some e := he
    cases Option.some.inj eq
    exact from10
  | 11 =>
    have eq : some (false,er11) = some e := he
    cases Option.some.inj eq
    exact from11
  | 12 =>
    have eq : some (false,er12) = some e := he
    cases Option.some.inj eq
    exact from12
  | 13 =>
    have eq : some (false,er13) = some e := he
    cases Option.some.inj eq
    exact from13
  | 14 =>
    have eq : some (false,er14) = some e := he
    cases Option.some.inj eq
    exact from14
  | 15 =>
    have eq : some (false,er15) = some e := he
    cases Option.some.inj eq
    exact from15
  | 16 =>
    have eq : some (false,er16) = some e := he
    cases Option.some.inj eq
    exact from16
  | 17 =>
    have eq : some (true,er17) = some e := he
    cases Option.some.inj eq
    exact from17
  | 18 =>
    have eq : some (false,er18) = some e := he
    cases Option.some.inj eq
    exact from18
  | 19 =>
    have eq : some (false,er19) = some e := he
    cases Option.some.inj eq
    exact from19
  | 20 =>
    have eq : some (false,er20) = some e := he
    cases Option.some.inj eq
    exact from20
  | 21 =>
    have eq : some (false,er21) = some e := he
    cases Option.some.inj eq
    exact from21
  | 22 =>
    have eq : some (true,er22) = some e := he
    cases Option.some.inj eq
    exact from22
  | 23 =>
    have eq : some (true,er23) = some e := he
    cases Option.some.inj eq
    exact from23
  | 24 =>
    have eq : some (false,er24) = some e := he
    cases Option.some.inj eq
    exact from24
  | 25 =>
    have eq : some (false,er25) = some e := he
    cases Option.some.inj eq
    exact from25
  | 26 =>
    have eq : some (false,er26) = some e := he
    cases Option.some.inj eq
    exact from26
  | 27 =>
    have eq : some (true,er27) = some e := he
    cases Option.some.inj eq
    exact from27
  | 28 =>
    have eq : some (false,er28) = some e := he
    cases Option.some.inj eq
    exact from28
  | 29 =>
    have eq : some (false,er29) = some e := he
    cases Option.some.inj eq
    exact from29
  | 30 =>
    have eq : some (false,er30) = some e := he
    cases Option.some.inj eq
    exact from30
  | 31 =>
    have eq : some (false,er31) = some e := he
    cases Option.some.inj eq
    exact from31
  | 32 =>
    have eq : some (false,er32) = some e := he
    cases Option.some.inj eq
    exact from32
  | 33 =>
    have eq : some (false,er33) = some e := he
    cases Option.some.inj eq
    exact from33
  | k+34 =>
    have h := Array.getElem?_eq_some_iff.mp he
    have hi := h.choose_spec
    have bound := h.choose
    change _ < 34 at bound
    omega
#print axioms sound
end PairLeaf180.AllEven.W10RootBindings

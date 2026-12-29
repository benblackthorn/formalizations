module

public import Cyc22DigitsLabelCentralFlatQuadSevenTiles

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

/-- Left array of eleven integer coefficient rows for sector-seven representative 04. -/
abbrev left04 : Array11 := literalWords
  ![![8,-8,-20,24,0,-18,0,18,0,-24,20],
    ![-3,-11,17,1,-7,1,11,-2,-19,12,0],
    ![8,14,-4,-10,10,4,-14,-8,14,0,-14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,4,3,-2,-4,-7,7,-10,4,1,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,6,-10,-1,-4,10,-7,7,4,2,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-14,-8,14,0,-14,8,14,-4,-10,10,4],
    ![11,3,0,-12,19,2,-11,-1,7,-1,-17]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 04. -/
abbrev right04 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![5,5,-17,5,5,5,-17,16,5,-6,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,-4,7,-4,-4,7,7,-4,-4,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,4,4,-7,4,4,-7,-7,4,4,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,-5,6,6,-5,-16,17,-5,-5,-5,17]]

theorem input04 : SitesOK tile04 := by decide +kernel

theorem inside04 : RowsOK tile04 left04 right04 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check04At0 : Selected tile04 left04 right04 0 := by decide +kernel

theorem check04At1 : Selected tile04 left04 right04 1 := by decide +kernel

theorem check04At2 : Selected tile04 left04 right04 2 := by decide +kernel

theorem check04At3 : Selected tile04 left04 right04 3 := by decide +kernel

theorem check04At4 : Selected tile04 left04 right04 4 := by decide +kernel

theorem check04At5 : Selected tile04 left04 right04 5 := by decide +kernel

theorem check04At6 : Selected tile04 left04 right04 6 := by decide +kernel

theorem check04At7 : Selected tile04 left04 right04 7 := by decide +kernel

theorem check04At8 : Selected tile04 left04 right04 8 := by decide +kernel

theorem check04At9 : Selected tile04 left04 right04 9 := by decide +kernel

theorem check04At10 : Selected tile04 left04 right04 10 := by decide +kernel

theorem accept04 : Ticket tile04 :=
  give_ticket input04 inside04
    (every_key (Selected tile04 left04 right04)
      check04At0 check04At1 check04At2 check04At3
      check04At4 check04At5 check04At6 check04At7
      check04At8 check04At9 check04At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 05. -/
abbrev left05 : Array11 := literalWords
  ![![10,-10,4,10,-12,6,0,-6,12,-10,-4],
    ![-15,10,4,-9,6,-4,-15,19,-10,-1,15],
    ![2,-4,-2,6,-4,10,2,-8,0,2,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-2,-8,10,-4,-7,11,-6,-4,16,-13],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-7,13,-16,4,6,-11,7,4,-10,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-2,4,-2,0,8,-2,-10,4,-6,2],
    ![-10,15,-15,1,10,-19,15,4,-6,9,-4]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 05. -/
abbrev right05 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![9,-2,-2,9,-2,-2,9,-13,-2,9,-13],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,6,6,-16,6,-5,-5,6,6,-16,17],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,5,-17,16,-6,-6,5,5,-6,16,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-9,13,-9,2,13,-9,2,2,-9,2]]

theorem input05 : SitesOK tile05 := by decide +kernel

theorem inside05 : RowsOK tile05 left05 right05 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check05At0 : Selected tile05 left05 right05 0 := by decide +kernel

theorem check05At1 : Selected tile05 left05 right05 1 := by decide +kernel

theorem check05At2 : Selected tile05 left05 right05 2 := by decide +kernel

theorem check05At3 : Selected tile05 left05 right05 3 := by decide +kernel

theorem check05At4 : Selected tile05 left05 right05 4 := by decide +kernel

theorem check05At5 : Selected tile05 left05 right05 5 := by decide +kernel

theorem check05At6 : Selected tile05 left05 right05 6 := by decide +kernel

theorem check05At7 : Selected tile05 left05 right05 7 := by decide +kernel

theorem check05At8 : Selected tile05 left05 right05 8 := by decide +kernel

theorem check05At9 : Selected tile05 left05 right05 9 := by decide +kernel

theorem check05At10 : Selected tile05 left05 right05 10 := by decide +kernel

theorem accept05 : Ticket tile05 :=
  give_ticket input05 inside05
    (every_key (Selected tile05 left05 right05)
      check05At0 check05At1 check05At2 check05At3
      check05At4 check05At5 check05At6 check05At7
      check05At8 check05At9 check05At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 06. -/
abbrev left06 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-1,3,-3,-1,-6,11,-20,18,-11,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,-3,2,-2,6,-8,10,-7,-5,15,-14],
    ![-4,10,-12,6,-14,26,-18,-4,12,-4,2],
    ![-8,5,-10,5,9,-6,-15,18,-3,2,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,22,-20,2,-2,10,-8,8,-10,2],
    ![-2,4,-2,4,2,-6,4,12,-24,8,0],
    ![10,-13,-3,10,-4,2,-2,9,-6,0,-3]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 06. -/
abbrev right06 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![14,-19,3,3,3,-8,3,14,-8,3,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,25,-8,-8,-8,14,-8,3,3,3,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,-5,6,-5,17,-16,17,-16,-5,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-12,-1,-1,10,-12,10,-12,-1,10,-12,21]]

theorem input06 : SitesOK tile06 := by decide +kernel

theorem inside06 : RowsOK tile06 left06 right06 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check06At0 : Selected tile06 left06 right06 0 := by decide +kernel

theorem check06At1 : Selected tile06 left06 right06 1 := by decide +kernel

theorem check06At2 : Selected tile06 left06 right06 2 := by decide +kernel

theorem check06At3 : Selected tile06 left06 right06 3 := by decide +kernel

theorem check06At4 : Selected tile06 left06 right06 4 := by decide +kernel

theorem check06At5 : Selected tile06 left06 right06 5 := by decide +kernel

theorem check06At6 : Selected tile06 left06 right06 6 := by decide +kernel

theorem check06At7 : Selected tile06 left06 right06 7 := by decide +kernel

theorem check06At8 : Selected tile06 left06 right06 8 := by decide +kernel

theorem check06At9 : Selected tile06 left06 right06 9 := by decide +kernel

theorem check06At10 : Selected tile06 left06 right06 10 := by decide +kernel

theorem accept06 : Ticket tile06 :=
  give_ticket input06 inside06
    (every_key (Selected tile06 left06 right06)
      check06At0 check06At1 check06At2 check06At3
      check06At4 check06At5 check06At6 check06At7
      check06At8 check06At9 check06At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

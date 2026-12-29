module

public import Cyc22DigitsLabelCentralFlatQuadSevenWords28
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

/-- Left array of eleven integer coefficient rows for sector-seven representative 22. -/
abbrev left22 : Array11 := literalWords
  ![![-2,2,-2,-8,12,-2,0,2,-12,8,2],
    ![-8,1,8,6,-1,-9,-3,-1,12,-4,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-9,-8,-1,4,10,-2,-7,-2,5,6,4],
    ![8,-4,-4,-2,-8,12,4,2,-4,-2,-2],
    ![4,-8,2,2,4,-2,-4,-12,8,2,4],
    ![8,9,-4,-6,-5,2,7,2,-10,-4,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,8,1,4,-12,1,3,9,1,-6,-8]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 22. -/
abbrev right22 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,5,-6,-6,5,5,5,5,-6,-6,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,7,-4,-4,-4,7,-4,7,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-7,4,4,-7,4,-7,4,4,4,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,6,-5,6,6,-5,-5,-5,-5,6,6]]

theorem input22 : SitesOK tile22 := by decide +kernel

theorem inside22 : RowsOK tile22 left22 right22 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check22At0 : Selected tile22 left22 right22 0 := by decide +kernel

theorem check22At1 : Selected tile22 left22 right22 1 := by decide +kernel

theorem check22At2 : Selected tile22 left22 right22 2 := by decide +kernel

theorem check22At3 : Selected tile22 left22 right22 3 := by decide +kernel

theorem check22At4 : Selected tile22 left22 right22 4 := by decide +kernel

theorem check22At5 : Selected tile22 left22 right22 5 := by decide +kernel

theorem check22At6 : Selected tile22 left22 right22 6 := by decide +kernel

theorem check22At7 : Selected tile22 left22 right22 7 := by decide +kernel

theorem check22At8 : Selected tile22 left22 right22 8 := by decide +kernel

theorem check22At9 : Selected tile22 left22 right22 9 := by decide +kernel

theorem check22At10 : Selected tile22 left22 right22 10 := by decide +kernel

theorem accept22 : Ticket tile22 :=
  give_ticket input22 inside22
    (every_key (Selected tile22 left22 right22)
      check22At0 check22At1 check22At2 check22At3
      check22At4 check22At5 check22At6 check22At7
      check22At8 check22At9 check22At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 23. -/
abbrev left23 : Array11 := literalWords
  ![![0,0,-8,4,-2,2,0,-2,2,-4,8],
    ![2,-10,2,2,-2,-2,10,-2,-8,0,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-19,-1,10,9,-9,6,-6,-6,1,10,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-5,10,-4,2,-11,6,3,-4,1,1],
    ![5,-1,-1,-1,4,-3,-6,11,-2,4,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,19,-5,-10,-1,6,6,-6,9,-9,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![10,-2,-8,0,8,2,-10,2,2,-2,-2]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 23. -/
abbrev right23 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![9,9,-2,-13,9,-2,-2,-2,9,-2,-13],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-1,-12,10,10,-1,-12,-1,10,-1,-1],
    ![1,1,1,1,-10,1,12,1,-10,-10,12],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-9,-9,13,2,-9,2,2,2,-9,13,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input23 : SitesOK tile23 := by decide +kernel

theorem inside23 : RowsOK tile23 left23 right23 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check23At0 : Selected tile23 left23 right23 0 := by decide +kernel

theorem check23At1 : Selected tile23 left23 right23 1 := by decide +kernel

theorem check23At2 : Selected tile23 left23 right23 2 := by decide +kernel

theorem check23At3 : Selected tile23 left23 right23 3 := by decide +kernel

theorem check23At4 : Selected tile23 left23 right23 4 := by decide +kernel

theorem check23At5 : Selected tile23 left23 right23 5 := by decide +kernel

theorem check23At6 : Selected tile23 left23 right23 6 := by decide +kernel

theorem check23At7 : Selected tile23 left23 right23 7 := by decide +kernel

theorem check23At8 : Selected tile23 left23 right23 8 := by decide +kernel

theorem check23At9 : Selected tile23 left23 right23 9 := by decide +kernel

theorem check23At10 : Selected tile23 left23 right23 10 := by decide +kernel

theorem accept23 : Ticket tile23 :=
  give_ticket input23 inside23
    (every_key (Selected tile23 left23 right23)
      check23At0 check23At1 check23At2 check23At3
      check23At4 check23At5 check23At6 check23At7
      check23At8 check23At9 check23At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 24. -/
abbrev left24 : Array11 := literalWords
  ![![3,-2,-6,4,1,-4,-1,6,1,-5,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,2,4,-3,3,-2,-2,-1,2,2,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,0,7,-3,-7,4,2,-3,1,2,3],
    ![3,-3,-4,3,3,0,1,2,-2,-5,2],
    ![4,1,-1,3,-1,-5,-2,4,1,-4,0],
    ![-2,5,-3,-3,-1,6,1,-6,2,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-3,3,-1,2,1,1,-2,-5,4,1],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input24 : SitesOK tile24 := by decide +kernel

theorem inside24 : RowsOK tile24 left24 right28 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check24At0 : Selected tile24 left24 right28 0 := by decide +kernel

theorem check24At1 : Selected tile24 left24 right28 1 := by decide +kernel

theorem check24At2 : Selected tile24 left24 right28 2 := by decide +kernel

theorem check24At3 : Selected tile24 left24 right28 3 := by decide +kernel

theorem check24At4 : Selected tile24 left24 right28 4 := by decide +kernel

theorem check24At5 : Selected tile24 left24 right28 5 := by decide +kernel

theorem check24At6 : Selected tile24 left24 right28 6 := by decide +kernel

theorem check24At7 : Selected tile24 left24 right28 7 := by decide +kernel

theorem check24At8 : Selected tile24 left24 right28 8 := by decide +kernel

theorem check24At9 : Selected tile24 left24 right28 9 := by decide +kernel

theorem check24At10 : Selected tile24 left24 right28 10 := by decide +kernel

theorem accept24 : Ticket tile24 :=
  give_ticket input24 inside24
    (every_key (Selected tile24 left24 right28)
      check24At0 check24At1 check24At2 check24At3
      check24At4 check24At5 check24At6 check24At7
      check24At8 check24At9 check24At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

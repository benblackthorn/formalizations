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

/-- Left array of eleven integer coefficient rows for sector-seven representative 28. -/
abbrev left28 : Array11 := literalWords
  ![![3,-2,0,0,-1,0,1,0,1,-1,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,2,-4,-1,3,2,-4,-3,4,2,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,3,-1,-1,2,4,-5,-3,0,5],
    ![-1,1,-2,-1,3,-2,-1,4,0,-3,2],
    ![0,1,-3,1,1,-3,0,4,-3,0,2],
    ![0,5,1,-1,-1,2,-3,0,2,2,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-5,5,3,-4,-1,3,0,-1,0,3],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 28. -/
abbrev right28 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,1,-1,-3,1,6,-4,-1,-1,2,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,-4,1,1,-1,-2,1,0,-2,-2,3],
    ![4,-1,-1,1,2,-1,0,2,2,-3,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,4,1,1,-2,-3,3,-1,1,3,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input28 : SitesOK tile28 := by decide +kernel

theorem inside28 : RowsOK tile28 left28 right28 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check28At0 : Selected tile28 left28 right28 0 := by decide +kernel

theorem check28At1 : Selected tile28 left28 right28 1 := by decide +kernel

theorem check28At2 : Selected tile28 left28 right28 2 := by decide +kernel

theorem check28At3 : Selected tile28 left28 right28 3 := by decide +kernel

theorem check28At4 : Selected tile28 left28 right28 4 := by decide +kernel

theorem check28At5 : Selected tile28 left28 right28 5 := by decide +kernel

theorem check28At6 : Selected tile28 left28 right28 6 := by decide +kernel

theorem check28At7 : Selected tile28 left28 right28 7 := by decide +kernel

theorem check28At8 : Selected tile28 left28 right28 8 := by decide +kernel

theorem check28At9 : Selected tile28 left28 right28 9 := by decide +kernel

theorem check28At10 : Selected tile28 left28 right28 10 := by decide +kernel

theorem accept28 : Ticket tile28 :=
  give_ticket input28 inside28
    (every_key (Selected tile28 left28 right28)
      check28At0 check28At1 check28At2 check28At3
      check28At4 check28At5 check28At6 check28At7
      check28At8 check28At9 check28At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 29. -/
abbrev left29 : Array11 := literalWords
  ![![-14,10,-11,9,-9,10,-2,8,-6,-2,7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,2,4,-2,2,-10,2,-10,16,-12,12],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,-2,-4,-4,5,-3,12,-9,-4,1,2],
    ![-7,-5,-3,5,3,-3,4,-3,4,-2,7],
    ![4,-2,6,-14,6,2,-2,-4,-2,6,0],
    ![-1,3,0,6,-7,10,-4,0,-6,5,-6],
    ![16,-6,8,0,0,-6,-10,18,-2,4,-22]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 29. -/
abbrev right29 : Array11 := literalWords
  ![![10,-12,-1,-1,-1,10,-12,10,-12,10,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-12,10,-12,10,-1,-1,10,-1,10,-23,10],
    ![-5,-5,17,-5,-5,-5,6,-5,6,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,7,-4,-4,7,-4,-4,-4,-4,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input29 : SitesOK tile29 := by decide +kernel

theorem inside29 : RowsOK tile29 left29 right29 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check29At0 : Selected tile29 left29 right29 0 := by decide +kernel

theorem check29At1 : Selected tile29 left29 right29 1 := by decide +kernel

theorem check29At2 : Selected tile29 left29 right29 2 := by decide +kernel

theorem check29At3 : Selected tile29 left29 right29 3 := by decide +kernel

theorem check29At4 : Selected tile29 left29 right29 4 := by decide +kernel

theorem check29At5 : Selected tile29 left29 right29 5 := by decide +kernel

theorem check29At6 : Selected tile29 left29 right29 6 := by decide +kernel

theorem check29At7 : Selected tile29 left29 right29 7 := by decide +kernel

theorem check29At8 : Selected tile29 left29 right29 8 := by decide +kernel

theorem check29At9 : Selected tile29 left29 right29 9 := by decide +kernel

theorem check29At10 : Selected tile29 left29 right29 10 := by decide +kernel

theorem accept29 : Ticket tile29 :=
  give_ticket input29 inside29
    (every_key (Selected tile29 left29 right29)
      check29At0 check29At1 check29At2 check29At3
      check29At4 check29At5 check29At6 check29At7
      check29At8 check29At9 check29At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 30. -/
abbrev left30 : Array11 := literalWords
  ![![2,-2,2,8,-12,2,0,-2,12,-8,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,2,-6,0,6,-2,6,-6,-8,8,6],
    ![6,0,0,-6,3,4,-4,0,4,-4,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-1,0,9,0,-9,0,1,1,7,-7],
    ![1,1,7,-7,-1,-1,0,9,0,-9,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-6,3,4,-4,0,4,-4,-3,6,0],
    ![-2,6,-6,-8,8,6,-6,2,-6,0,6],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 30. -/
abbrev right30 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,2,2,2,-9,2,2,2,2,2,-9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,-10,1,12,1,-10,1,1,1,1],
    ![-1,-1,-1,-1,-1,-1,10,-1,-12,-1,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,9,-2,-2,-2,-2,-2,9,-2,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input30 : SitesOK tile30 := by decide +kernel

theorem inside30 : RowsOK tile30 left30 right30 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check30At0 : Selected tile30 left30 right30 0 := by decide +kernel

theorem check30At1 : Selected tile30 left30 right30 1 := by decide +kernel

theorem check30At2 : Selected tile30 left30 right30 2 := by decide +kernel

theorem check30At3 : Selected tile30 left30 right30 3 := by decide +kernel

theorem check30At4 : Selected tile30 left30 right30 4 := by decide +kernel

theorem check30At5 : Selected tile30 left30 right30 5 := by decide +kernel

theorem check30At6 : Selected tile30 left30 right30 6 := by decide +kernel

theorem check30At7 : Selected tile30 left30 right30 7 := by decide +kernel

theorem check30At8 : Selected tile30 left30 right30 8 := by decide +kernel

theorem check30At9 : Selected tile30 left30 right30 9 := by decide +kernel

theorem check30At10 : Selected tile30 left30 right30 10 := by decide +kernel

theorem accept30 : Ticket tile30 :=
  give_ticket input30 inside30
    (every_key (Selected tile30 left30 right30)
      check30At0 check30At1 check30At2 check30At3
      check30At4 check30At5 check30At6 check30At7
      check30At8 check30At9 check30At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

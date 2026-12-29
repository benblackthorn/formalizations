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

/-- Left array of eleven integer coefficient rows for sector-seven representative 37. -/
abbrev left37 : Array11 := literalWords
  ![![8,-8,-6,6,-2,-16,0,16,2,-6,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-6,6,10,2,0,0,-2,-10,-6,6],
    ![-5,3,2,-2,-3,5,6,-5,0,5,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,7,0,-7,-1,-2,-8,-6,6,8,2],
    ![-7,-1,-2,-8,-6,6,8,2,1,7,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,5,6,-5,0,5,-6,-5,3,2,-2],
    ![6,0,-6,6,10,2,0,0,-2,-10,-6],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 37. -/
abbrev right37 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-3,8,8,-3,-3,8,-3,-14,-3,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-7,-7,4,-7,-7,4,4,4,4,4,4],
    ![7,7,-4,-4,-4,-4,-4,-4,7,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,3,-8,3,14,3,-8,3,3,-8,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input37 : SitesOK tile37 := by decide +kernel

theorem inside37 : RowsOK tile37 left37 right37 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check37At0 : Selected tile37 left37 right37 0 := by decide +kernel

theorem check37At1 : Selected tile37 left37 right37 1 := by decide +kernel

theorem check37At2 : Selected tile37 left37 right37 2 := by decide +kernel

theorem check37At3 : Selected tile37 left37 right37 3 := by decide +kernel

theorem check37At4 : Selected tile37 left37 right37 4 := by decide +kernel

theorem check37At5 : Selected tile37 left37 right37 5 := by decide +kernel

theorem check37At6 : Selected tile37 left37 right37 6 := by decide +kernel

theorem check37At7 : Selected tile37 left37 right37 7 := by decide +kernel

theorem check37At8 : Selected tile37 left37 right37 8 := by decide +kernel

theorem check37At9 : Selected tile37 left37 right37 9 := by decide +kernel

theorem check37At10 : Selected tile37 left37 right37 10 := by decide +kernel

theorem accept37 : Ticket tile37 :=
  give_ticket input37 inside37
    (every_key (Selected tile37 left37 right37)
      check37At0 check37At1 check37At2 check37At3
      check37At4 check37At5 check37At6 check37At7
      check37At8 check37At9 check37At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 38. -/
abbrev left38 : Array11 := literalWords
  ![![2,-2,-14,-6,6,6,0,-6,-6,6,14],
    ![-4,-1,10,2,-8,-3,1,10,8,-10,-5],
    ![-2,-4,14,2,-2,-4,-10,-4,8,-2,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,-7,-1,-4,14,6,-9,-1,-6,6,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,8,-10,-6,6,1,9,-6,-14,4,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,2,-4,2,-8,4,10,4,2,-2,-14],
    ![1,4,5,10,-8,-10,-1,3,8,-2,-10]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 38. -/
abbrev right38 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![16,5,-6,-6,-6,5,5,-6,-6,-6,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,7,7,-4,-4,-4,7,7,-4,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-7,4,4,4,4,-7,-7,4,4,4,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,-16,-5,6,6,6,-5,-5,6,6,6]]

theorem input38 : SitesOK tile38 := by decide +kernel

theorem inside38 : RowsOK tile38 left38 right38 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check38At0 : Selected tile38 left38 right38 0 := by decide +kernel

theorem check38At1 : Selected tile38 left38 right38 1 := by decide +kernel

theorem check38At2 : Selected tile38 left38 right38 2 := by decide +kernel

theorem check38At3 : Selected tile38 left38 right38 3 := by decide +kernel

theorem check38At4 : Selected tile38 left38 right38 4 := by decide +kernel

theorem check38At5 : Selected tile38 left38 right38 5 := by decide +kernel

theorem check38At6 : Selected tile38 left38 right38 6 := by decide +kernel

theorem check38At7 : Selected tile38 left38 right38 7 := by decide +kernel

theorem check38At8 : Selected tile38 left38 right38 8 := by decide +kernel

theorem check38At9 : Selected tile38 left38 right38 9 := by decide +kernel

theorem check38At10 : Selected tile38 left38 right38 10 := by decide +kernel

theorem accept38 : Ticket tile38 :=
  give_ticket input38 inside38
    (every_key (Selected tile38 left38 right38)
      check38At0 check38At1 check38At2 check38At3
      check38At4 check38At5 check38At6 check38At7
      check38At8 check38At9 check38At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 39. -/
abbrev left39 : Array11 := literalWords
  ![![6,-6,-4,-4,0,14,0,-14,0,4,4],
    ![-1,-18,24,8,-18,5,-7,5,12,-15,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,2,-11,3,14,-8,-5,4,0,8,-2],
    ![-6,10,-4,-14,14,4,-10,6,-2,0,2],
    ![-10,6,-2,0,2,-6,10,-4,-14,14,4],
    ![-2,5,2,-8,0,-4,5,8,-14,-3,11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![18,1,-5,15,-12,-5,7,-5,18,-8,-24]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 39. -/
abbrev right39 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![1,12,-10,-10,12,1,1,1,-10,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-14,19,-3,-14,8,-3,8,8,-14,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![14,3,-8,14,-8,-8,3,-8,14,3,-19],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-12,-1,-1,-1,10,-1,-1,-1,-12,10,10]]

theorem input39 : SitesOK tile39 := by decide +kernel

theorem inside39 : RowsOK tile39 left39 right39 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check39At0 : Selected tile39 left39 right39 0 := by decide +kernel

theorem check39At1 : Selected tile39 left39 right39 1 := by decide +kernel

theorem check39At2 : Selected tile39 left39 right39 2 := by decide +kernel

theorem check39At3 : Selected tile39 left39 right39 3 := by decide +kernel

theorem check39At4 : Selected tile39 left39 right39 4 := by decide +kernel

theorem check39At5 : Selected tile39 left39 right39 5 := by decide +kernel

theorem check39At6 : Selected tile39 left39 right39 6 := by decide +kernel

theorem check39At7 : Selected tile39 left39 right39 7 := by decide +kernel

theorem check39At8 : Selected tile39 left39 right39 8 := by decide +kernel

theorem check39At9 : Selected tile39 left39 right39 9 := by decide +kernel

theorem check39At10 : Selected tile39 left39 right39 10 := by decide +kernel

theorem accept39 : Ticket tile39 :=
  give_ticket input39 inside39
    (every_key (Selected tile39 left39 right39)
      check39At0 check39At1 check39At2 check39At3
      check39At4 check39At5 check39At6 check39At7
      check39At8 check39At9 check39At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

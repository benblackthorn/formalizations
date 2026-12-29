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

/-- Left array of eleven integer coefficient rows for sector-seven representative 13. -/
abbrev left13 : Array11 := literalWords
  ![![4,-4,2,6,-8,10,0,-10,8,-6,-2],
    ![-2,-3,-2,-4,8,-4,-1,1,-3,4,6],
    ![0,2,-8,8,0,-16,20,-8,4,6,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,3,1,2,-8,12,-7,9,-9,2,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,0,5,-2,9,-9,7,-12,8,-2,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,0,8,-6,-4,8,-20,16,0,-8,8],
    ![3,2,-6,-4,3,-1,1,4,-8,4,2]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 13. -/
abbrev right13 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![10,-1,-12,10,-12,10,-1,-1,-1,10,-12],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,3,3,-8,14,-8,3,3,3,-8,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,8,-3,8,-3,-3,-3,8,-14,8,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-10,12,-10,1,1,1,-10,12,-10,12]]

theorem input13 : SitesOK tile13 := by decide +kernel

theorem inside13 : RowsOK tile13 left13 right13 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check13At0 : Selected tile13 left13 right13 0 := by decide +kernel

theorem check13At1 : Selected tile13 left13 right13 1 := by decide +kernel

theorem check13At2 : Selected tile13 left13 right13 2 := by decide +kernel

theorem check13At3 : Selected tile13 left13 right13 3 := by decide +kernel

theorem check13At4 : Selected tile13 left13 right13 4 := by decide +kernel

theorem check13At5 : Selected tile13 left13 right13 5 := by decide +kernel

theorem check13At6 : Selected tile13 left13 right13 6 := by decide +kernel

theorem check13At7 : Selected tile13 left13 right13 7 := by decide +kernel

theorem check13At8 : Selected tile13 left13 right13 8 := by decide +kernel

theorem check13At9 : Selected tile13 left13 right13 9 := by decide +kernel

theorem check13At10 : Selected tile13 left13 right13 10 := by decide +kernel

theorem accept13 : Ticket tile13 :=
  give_ticket input13 inside13
    (every_key (Selected tile13 left13 right13)
      check13At0 check13At1 check13At2 check13At3
      check13At4 check13At5 check13At6 check13At7
      check13At8 check13At9 check13At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 14. -/
abbrev left14 : Array11 := literalWords
  ![![8,-8,12,8,-14,-4,0,4,14,-8,-12],
    ![-4,8,-1,-3,-3,-6,16,3,-17,6,1],
    ![14,6,-12,-2,-14,12,26,-22,-6,2,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-13,-9,14,-2,6,-9,-6,12,-2,-7,16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![9,13,-16,7,2,-12,6,9,-6,2,-14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-14,4,-2,6,22,-26,-12,14,2,12],
    ![-8,4,-1,-6,17,-3,-16,6,3,3,1]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 14. -/
abbrev right14 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-24,9,9,9,-2,-24,9,9,-2,9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,17,-16,6,6,-5,6,-16,6,17,-16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-17,5,16,-17,-6,16,-6,5,-6,-6,16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![24,2,-9,2,-9,-9,24,2,-9,-9,-9]]

theorem input14 : SitesOK tile14 := by decide +kernel

theorem inside14 : RowsOK tile14 left14 right14 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check14At0 : Selected tile14 left14 right14 0 := by decide +kernel

theorem check14At1 : Selected tile14 left14 right14 1 := by decide +kernel

theorem check14At2 : Selected tile14 left14 right14 2 := by decide +kernel

theorem check14At3 : Selected tile14 left14 right14 3 := by decide +kernel

theorem check14At4 : Selected tile14 left14 right14 4 := by decide +kernel

theorem check14At5 : Selected tile14 left14 right14 5 := by decide +kernel

theorem check14At6 : Selected tile14 left14 right14 6 := by decide +kernel

theorem check14At7 : Selected tile14 left14 right14 7 := by decide +kernel

theorem check14At8 : Selected tile14 left14 right14 8 := by decide +kernel

theorem check14At9 : Selected tile14 left14 right14 9 := by decide +kernel

theorem check14At10 : Selected tile14 left14 right14 10 := by decide +kernel

theorem accept14 : Ticket tile14 :=
  give_ticket input14 inside14
    (every_key (Selected tile14 left14 right14)
      check14At0 check14At1 check14At2 check14At3
      check14At4 check14At5 check14At6 check14At7
      check14At8 check14At9 check14At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 15. -/
abbrev left15 : Array11 := literalWords
  ![![10,-14,7,-2,-6,8,-2,10,-9,9,-11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,12,-12,16,-10,2,-10,2,-2,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,5,-4,-4,-2,6,2,1,-4,-9,12],
    ![-3,-5,-7,7,-2,4,-3,4,-3,3,5],
    ![0,6,-2,-4,-2,2,6,-14,6,-2,4],
    ![0,-4,10,-7,6,0,3,-1,-6,5,-6],
    ![0,0,8,-6,16,-22,4,-2,18,-10,-6]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 15. -/
abbrev right15 : Array11 := literalWords
  ![![12,-10,1,-10,12,-10,12,-10,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,-10,12,-10,12,-10,23,-10,1,-10],
    ![-17,5,5,5,-6,-6,5,-6,5,5,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,4,4,-7,4,4,-7,-7,4,-7,4],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input15 : SitesOK tile15 := by decide +kernel

theorem inside15 : RowsOK tile15 left15 right15 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check15At0 : Selected tile15 left15 right15 0 := by decide +kernel

theorem check15At1 : Selected tile15 left15 right15 1 := by decide +kernel

theorem check15At2 : Selected tile15 left15 right15 2 := by decide +kernel

theorem check15At3 : Selected tile15 left15 right15 3 := by decide +kernel

theorem check15At4 : Selected tile15 left15 right15 4 := by decide +kernel

theorem check15At5 : Selected tile15 left15 right15 5 := by decide +kernel

theorem check15At6 : Selected tile15 left15 right15 6 := by decide +kernel

theorem check15At7 : Selected tile15 left15 right15 7 := by decide +kernel

theorem check15At8 : Selected tile15 left15 right15 8 := by decide +kernel

theorem check15At9 : Selected tile15 left15 right15 9 := by decide +kernel

theorem check15At10 : Selected tile15 left15 right15 10 := by decide +kernel

theorem accept15 : Ticket tile15 :=
  give_ticket input15 inside15
    (every_key (Selected tile15 left15 right15)
      check15At0 check15At1 check15At2 check15At3
      check15At4 check15At5 check15At6 check15At7
      check15At8 check15At9 check15At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

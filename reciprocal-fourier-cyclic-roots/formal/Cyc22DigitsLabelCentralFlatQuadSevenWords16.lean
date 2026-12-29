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

/-- Left array of eleven integer coefficient rows for sector-seven representative 16. -/
abbrev left16 : Array11 := literalWords
  ![![-2,2,-2,-8,12,-2,0,2,-12,8,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,-2,6,0,-6,2,-6,6,8,-8,-6],
    ![-6,0,0,6,-3,-4,4,0,-4,4,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,0,-9,0,9,0,-1,-1,-7,7],
    ![-1,-1,-7,7,1,1,0,-9,0,9,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,6,-3,-4,4,0,-4,4,3,-6,0],
    ![2,-6,6,8,-8,-6,6,-2,6,0,-6],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 16. -/
abbrev right16 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,-2,-2,9,-2,-2,-2,-2,-2,9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-1,10,-1,-12,-1,10,-1,-1,-1,-1],
    ![1,1,1,1,1,1,-10,1,12,1,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,2,-9,2,2,2,2,2,-9,2,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input16 : SitesOK tile16 := by decide +kernel

theorem inside16 : RowsOK tile16 left16 right16 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check16At0 : Selected tile16 left16 right16 0 := by decide +kernel

theorem check16At1 : Selected tile16 left16 right16 1 := by decide +kernel

theorem check16At2 : Selected tile16 left16 right16 2 := by decide +kernel

theorem check16At3 : Selected tile16 left16 right16 3 := by decide +kernel

theorem check16At4 : Selected tile16 left16 right16 4 := by decide +kernel

theorem check16At5 : Selected tile16 left16 right16 5 := by decide +kernel

theorem check16At6 : Selected tile16 left16 right16 6 := by decide +kernel

theorem check16At7 : Selected tile16 left16 right16 7 := by decide +kernel

theorem check16At8 : Selected tile16 left16 right16 8 := by decide +kernel

theorem check16At9 : Selected tile16 left16 right16 9 := by decide +kernel

theorem check16At10 : Selected tile16 left16 right16 10 := by decide +kernel

theorem accept16 : Ticket tile16 :=
  give_ticket input16 inside16
    (every_key (Selected tile16 left16 right16)
      check16At0 check16At1 check16At2 check16At3
      check16At4 check16At5 check16At6 check16At7
      check16At8 check16At9 check16At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 17. -/
abbrev left17 : Array11 := literalWords
  ![![10,-10,4,10,-12,6,0,-6,12,-10,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-6,11,-6,-4,15,-6,-3,0,-10,9],
    ![-6,8,2,0,4,-6,-6,6,-12,8,2],
    ![0,2,-4,3,0,-14,4,-2,0,9,2],
    ![-2,0,-2,-9,0,2,-4,14,0,-3,4],
    ![-8,6,-2,-8,12,-6,6,6,-4,0,-2],
    ![6,0,-9,10,0,3,6,-15,4,6,-11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 17. -/
abbrev right17 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,4,-7,4,4,-7,4,-7,4,4,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,2,2,-9,2,2,2,2,2,-9,2],
    ![-2,-2,-2,9,-2,-2,-2,-2,-2,9,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,-4,7,-4,-4,7,-4,7,-4,-4,7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input17 : SitesOK tile17 := by decide +kernel

theorem inside17 : RowsOK tile17 left17 right17 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check17At0 : Selected tile17 left17 right17 0 := by decide +kernel

theorem check17At1 : Selected tile17 left17 right17 1 := by decide +kernel

theorem check17At2 : Selected tile17 left17 right17 2 := by decide +kernel

theorem check17At3 : Selected tile17 left17 right17 3 := by decide +kernel

theorem check17At4 : Selected tile17 left17 right17 4 := by decide +kernel

theorem check17At5 : Selected tile17 left17 right17 5 := by decide +kernel

theorem check17At6 : Selected tile17 left17 right17 6 := by decide +kernel

theorem check17At7 : Selected tile17 left17 right17 7 := by decide +kernel

theorem check17At8 : Selected tile17 left17 right17 8 := by decide +kernel

theorem check17At9 : Selected tile17 left17 right17 9 := by decide +kernel

theorem check17At10 : Selected tile17 left17 right17 10 := by decide +kernel

theorem accept17 : Ticket tile17 :=
  give_ticket input17 inside17
    (every_key (Selected tile17 left17 right17)
      check17At0 check17At1 check17At2 check17At3
      check17At4 check17At5 check17At6 check17At7
      check17At8 check17At9 check17At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 18. -/
abbrev left18 : Array11 := literalWords
  ![![0,0,6,8,-4,4,0,-4,4,-8,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-4,-2,12,0,-10,10,0,-12,2,4],
    ![-4,4,9,-9,-4,4,-5,-7,0,7,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,1,0,-1,-5,-4,-1,1,-1,1,4],
    ![-1,-5,-4,-1,1,-1,1,4,5,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,4,-5,-7,0,7,5,-4,4,9,-9],
    ![4,0,-4,-2,12,0,-10,10,0,-12,2],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 18. -/
abbrev right18 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,6,-5,-5,6,6,-5,-5,6,-5,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,3,-8,3,3,-8,3,3,3,3,-8],
    ![-3,-3,8,-3,-3,-3,-3,8,-3,-3,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-6,5,5,-6,5,5,-6,-6,5,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input18 : SitesOK tile18 := by decide +kernel

theorem inside18 : RowsOK tile18 left18 right18 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check18At0 : Selected tile18 left18 right18 0 := by decide +kernel

theorem check18At1 : Selected tile18 left18 right18 1 := by decide +kernel

theorem check18At2 : Selected tile18 left18 right18 2 := by decide +kernel

theorem check18At3 : Selected tile18 left18 right18 3 := by decide +kernel

theorem check18At4 : Selected tile18 left18 right18 4 := by decide +kernel

theorem check18At5 : Selected tile18 left18 right18 5 := by decide +kernel

theorem check18At6 : Selected tile18 left18 right18 6 := by decide +kernel

theorem check18At7 : Selected tile18 left18 right18 7 := by decide +kernel

theorem check18At8 : Selected tile18 left18 right18 8 := by decide +kernel

theorem check18At9 : Selected tile18 left18 right18 9 := by decide +kernel

theorem check18At10 : Selected tile18 left18 right18 10 := by decide +kernel

theorem accept18 : Ticket tile18 :=
  give_ticket input18 inside18
    (every_key (Selected tile18 left18 right18)
      check18At0 check18At1 check18At2 check18At3
      check18At4 check18At5 check18At6 check18At7
      check18At8 check18At9 check18At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

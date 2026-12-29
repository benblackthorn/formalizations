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

/-- Left array of eleven integer coefficient rows for sector-seven representative 34. -/
abbrev left34 : Array11 := literalWords
  ![![-12,12,6,-2,-6,0,0,0,6,2,-6],
    ![1,4,11,-18,-2,8,5,-7,-2,2,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,2,-8,9,-10,4,-1,11,-12,-1,3],
    ![10,-4,-4,0,-2,2,2,10,-6,-12,4],
    ![4,-10,-4,12,6,-10,-2,-2,2,0,4],
    ![-2,-3,-3,1,12,-11,1,-4,10,-9,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,-1,2,-2,2,7,-5,-8,2,18,-11]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 34. -/
abbrev right34 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-7,4,-7,4,4,4,-7,-7,4,4,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-12,10,-1,10,-12,-1,-1,10,-1,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![12,1,1,1,-10,1,1,12,-10,1,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,7,-4,-4,-4,7,7,-4,-4,-4,7]]

theorem input34 : SitesOK tile34 := by decide +kernel

theorem inside34 : RowsOK tile34 left34 right34 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check34At0 : Selected tile34 left34 right34 0 := by decide +kernel

theorem check34At1 : Selected tile34 left34 right34 1 := by decide +kernel

theorem check34At2 : Selected tile34 left34 right34 2 := by decide +kernel

theorem check34At3 : Selected tile34 left34 right34 3 := by decide +kernel

theorem check34At4 : Selected tile34 left34 right34 4 := by decide +kernel

theorem check34At5 : Selected tile34 left34 right34 5 := by decide +kernel

theorem check34At6 : Selected tile34 left34 right34 6 := by decide +kernel

theorem check34At7 : Selected tile34 left34 right34 7 := by decide +kernel

theorem check34At8 : Selected tile34 left34 right34 8 := by decide +kernel

theorem check34At9 : Selected tile34 left34 right34 9 := by decide +kernel

theorem check34At10 : Selected tile34 left34 right34 10 := by decide +kernel

theorem accept34 : Ticket tile34 :=
  give_ticket input34 inside34
    (every_key (Selected tile34 left34 right34)
      check34At0 check34At1 check34At2 check34At3
      check34At4 check34At5 check34At6 check34At7
      check34At8 check34At9 check34At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 35. -/
abbrev left35 : Array11 := literalWords
  ![![-2,-2,3,1,-3,-1,3,-1,-2,3,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,0,-2,3,-4,0,1,-1,2,-4,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,-4,2,4,-3,1,0,5,-1,-5,-2],
    ![2,0,-1,0,2,-4,-3,4,-2,0,2],
    ![0,-1,1,-4,0,3,-1,-1,5,0,-2],
    ![-4,3,2,-3,6,0,-1,-5,-1,3,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,4,-5,-1,2,1,1,-1,-1,3,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 35. -/
abbrev right35 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-1,-4,4,2,2,-6,1,2,-2,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-3,2,-3,-1,3,4,-3,-1,5,-1],
    ![3,-2,3,1,-3,-4,3,1,-5,1,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,6,-1,-2,2,-1,-1,1,4,-4,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input35 : SitesOK tile35 := by decide +kernel

theorem inside35 : RowsOK tile35 left35 right35 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check35At0 : Selected tile35 left35 right35 0 := by decide +kernel

theorem check35At1 : Selected tile35 left35 right35 1 := by decide +kernel

theorem check35At2 : Selected tile35 left35 right35 2 := by decide +kernel

theorem check35At3 : Selected tile35 left35 right35 3 := by decide +kernel

theorem check35At4 : Selected tile35 left35 right35 4 := by decide +kernel

theorem check35At5 : Selected tile35 left35 right35 5 := by decide +kernel

theorem check35At6 : Selected tile35 left35 right35 6 := by decide +kernel

theorem check35At7 : Selected tile35 left35 right35 7 := by decide +kernel

theorem check35At8 : Selected tile35 left35 right35 8 := by decide +kernel

theorem check35At9 : Selected tile35 left35 right35 9 := by decide +kernel

theorem check35At10 : Selected tile35 left35 right35 10 := by decide +kernel

theorem accept35 : Ticket tile35 :=
  give_ticket input35 inside35
    (every_key (Selected tile35 left35 right35)
      check35At0 check35At1 check35At2 check35At3
      check35At4 check35At5 check35At6 check35At7
      check35At8 check35At9 check35At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 36. -/
abbrev left36 : Array11 := literalWords
  ![![-9,9,0,-2,-7,8,0,-8,7,2,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![10,-2,0,-4,10,0,-10,4,0,2,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,-3,-5,-1,0,0,1,5,3,-3,0],
    ![-3,4,-4,3,0,6,-4,0,4,-6,0],
    ![4,-6,-2,4,0,-4,2,6,-4,4,-4],
    ![-3,0,3,-2,-1,-2,9,-9,2,1,2],
    ![-2,-2,8,2,-2,-8,2,2,-12,0,12]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 36. -/
abbrev right36 : Array11 := literalWords
  ![![7,7,-4,-4,7,-4,-4,-4,7,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-15,7,7,-4,-4,7,7,-15,7,-4],
    ![-9,2,2,-9,2,2,2,2,2,2,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,6,-5,6,-5,6,-5,-5,6,-5,6],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input36 : SitesOK tile36 := by decide +kernel

theorem inside36 : RowsOK tile36 left36 right36 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check36At0 : Selected tile36 left36 right36 0 := by decide +kernel

theorem check36At1 : Selected tile36 left36 right36 1 := by decide +kernel

theorem check36At2 : Selected tile36 left36 right36 2 := by decide +kernel

theorem check36At3 : Selected tile36 left36 right36 3 := by decide +kernel

theorem check36At4 : Selected tile36 left36 right36 4 := by decide +kernel

theorem check36At5 : Selected tile36 left36 right36 5 := by decide +kernel

theorem check36At6 : Selected tile36 left36 right36 6 := by decide +kernel

theorem check36At7 : Selected tile36 left36 right36 7 := by decide +kernel

theorem check36At8 : Selected tile36 left36 right36 8 := by decide +kernel

theorem check36At9 : Selected tile36 left36 right36 9 := by decide +kernel

theorem check36At10 : Selected tile36 left36 right36 10 := by decide +kernel

theorem accept36 : Ticket tile36 :=
  give_ticket input36 inside36
    (every_key (Selected tile36 left36 right36)
      check36At0 check36At1 check36At2 check36At3
      check36At4 check36At5 check36At6 check36At7
      check36At8 check36At9 check36At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

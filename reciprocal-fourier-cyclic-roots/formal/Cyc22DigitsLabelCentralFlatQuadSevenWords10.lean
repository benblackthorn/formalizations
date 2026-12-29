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

/-- Left array of eleven integer coefficient rows for sector-seven representative 10. -/
abbrev left10 : Array11 := literalWords
  ![![-4,4,8,0,-6,4,0,-4,6,0,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-2,4,1,-3,0,-4,4,-1,0,4],
    ![8,0,-6,4,0,-4,6,0,-8,-4,4],
    ![-1,2,-5,4,0,-2,2,-6,0,13,-7],
    ![-2,1,7,-13,0,6,-2,2,0,-4,5],
    ![0,-8,-4,4,8,0,-6,4,0,-4,6],
    ![2,3,-4,0,1,-4,4,0,3,-1,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 10. -/
abbrev right10 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,-4,7,7,-4,-4,-4,7,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-13,-2,9,-2,-2,-2,-2,-2,-2,9,9],
    ![2,13,-9,-9,2,2,2,2,2,2,-9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-7,4,4,-7,4,4,4,-7,-7,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input10 : SitesOK tile10 := by decide +kernel

theorem inside10 : RowsOK tile10 left10 right10 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check10At0 : Selected tile10 left10 right10 0 := by decide +kernel

theorem check10At1 : Selected tile10 left10 right10 1 := by decide +kernel

theorem check10At2 : Selected tile10 left10 right10 2 := by decide +kernel

theorem check10At3 : Selected tile10 left10 right10 3 := by decide +kernel

theorem check10At4 : Selected tile10 left10 right10 4 := by decide +kernel

theorem check10At5 : Selected tile10 left10 right10 5 := by decide +kernel

theorem check10At6 : Selected tile10 left10 right10 6 := by decide +kernel

theorem check10At7 : Selected tile10 left10 right10 7 := by decide +kernel

theorem check10At8 : Selected tile10 left10 right10 8 := by decide +kernel

theorem check10At9 : Selected tile10 left10 right10 9 := by decide +kernel

theorem check10At10 : Selected tile10 left10 right10 10 := by decide +kernel

theorem accept10 : Ticket tile10 :=
  give_ticket input10 inside10
    (every_key (Selected tile10 left10 right10)
      check10At0 check10At1 check10At2 check10At3
      check10At4 check10At5 check10At6 check10At7
      check10At8 check10At9 check10At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 11. -/
abbrev left11 : Array11 := literalWords
  ![![4,-4,0,18,8,-6,0,6,-8,-18,0],
    ![-6,9,4,-8,-3,-1,0,-9,7,6,1],
    ![0,4,-6,-10,12,14,-6,-6,12,2,-16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![13,-2,-14,9,0,-9,-8,13,-2,1,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-13,1,-1,2,-13,8,9,0,-9,14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,0,16,-2,-12,6,6,-14,-12,10,6],
    ![-9,6,-1,-6,-7,9,0,1,3,8,-4]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 11. -/
abbrev right11 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-9,2,2,-9,-9,2,13,-9,2,13],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-17,-6,16,5,-6,5,16,-17,-6,5,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,17,-5,-5,6,17,-16,-5,6,-5,-16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![9,-2,-13,-2,9,-13,-2,9,9,-2,-2]]

theorem input11 : SitesOK tile11 := by decide +kernel

theorem inside11 : RowsOK tile11 left11 right11 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check11At0 : Selected tile11 left11 right11 0 := by decide +kernel

theorem check11At1 : Selected tile11 left11 right11 1 := by decide +kernel

theorem check11At2 : Selected tile11 left11 right11 2 := by decide +kernel

theorem check11At3 : Selected tile11 left11 right11 3 := by decide +kernel

theorem check11At4 : Selected tile11 left11 right11 4 := by decide +kernel

theorem check11At5 : Selected tile11 left11 right11 5 := by decide +kernel

theorem check11At6 : Selected tile11 left11 right11 6 := by decide +kernel

theorem check11At7 : Selected tile11 left11 right11 7 := by decide +kernel

theorem check11At8 : Selected tile11 left11 right11 8 := by decide +kernel

theorem check11At9 : Selected tile11 left11 right11 9 := by decide +kernel

theorem check11At10 : Selected tile11 left11 right11 10 := by decide +kernel

theorem accept11 : Ticket tile11 :=
  give_ticket input11 inside11
    (every_key (Selected tile11 left11 right11)
      check11At0 check11At1 check11At2 check11At3
      check11At4 check11At5 check11At6 check11At7
      check11At8 check11At9 check11At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 12. -/
abbrev left12 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-9,13,-8,1,3,-6,3,-7,4,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-2,2,8,-7,0,6,-12,11,-3,0],
    ![-6,-4,6,-10,2,8,-4,-2,2,-4,12],
    ![-1,4,-8,-1,6,-6,10,-9,6,3,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,12,-10,12,-12,4,-8,16,-14,10,-2],
    ![12,-2,-6,2,2,-4,8,-4,6,-4,-10],
    ![-1,1,3,-3,8,-5,-6,8,-4,-6,5]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 12. -/
abbrev right12 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-3,-3,8,-3,-3,8,-3,-3,8,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,8,-14,8,-3,8,-14,8,-3,-3,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,-6,16,-17,16,-6,-6,5,-6,5,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,1,1,-10,1,12,-10,12,-10,1]]

theorem input12 : SitesOK tile12 := by decide +kernel

theorem inside12 : RowsOK tile12 left12 right12 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check12At0 : Selected tile12 left12 right12 0 := by decide +kernel

theorem check12At1 : Selected tile12 left12 right12 1 := by decide +kernel

theorem check12At2 : Selected tile12 left12 right12 2 := by decide +kernel

theorem check12At3 : Selected tile12 left12 right12 3 := by decide +kernel

theorem check12At4 : Selected tile12 left12 right12 4 := by decide +kernel

theorem check12At5 : Selected tile12 left12 right12 5 := by decide +kernel

theorem check12At6 : Selected tile12 left12 right12 6 := by decide +kernel

theorem check12At7 : Selected tile12 left12 right12 7 := by decide +kernel

theorem check12At8 : Selected tile12 left12 right12 8 := by decide +kernel

theorem check12At9 : Selected tile12 left12 right12 9 := by decide +kernel

theorem check12At10 : Selected tile12 left12 right12 10 := by decide +kernel

theorem accept12 : Ticket tile12 :=
  give_ticket input12 inside12
    (every_key (Selected tile12 left12 right12)
      check12At0 check12At1 check12At2 check12At3
      check12At4 check12At5 check12At6 check12At7
      check12At8 check12At9 check12At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

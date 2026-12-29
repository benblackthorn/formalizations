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

/-- Left array of eleven integer coefficient rows for sector-seven representative 07. -/
abbrev left07 : Array11 := literalWords
  ![![-24,24,-2,-8,12,-2,0,2,-12,8,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-10,24,-14,0,14,-24,10,-2,-24,24],
    ![7,-1,0,0,0,1,-7,-1,-2,2,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,0,-4,7,-7,-9,5,-5,9,7,-7],
    ![0,-4,7,-7,-9,5,-5,9,7,-7,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-7,-1,-2,2,1,7,-1,0,0,0],
    ![10,-2,-24,24,2,-10,24,-14,0,14,-24],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 07. -/
abbrev right07 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![21,-1,-12,10,-12,-1,21,-23,10,10,-23],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,16,-6,5,5,-17,5,5,-17,5,5],
    ![-16,6,-5,-5,17,-5,-5,17,-5,-5,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-21,23,-10,-10,23,-21,1,12,-10,12],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input07 : SitesOK tile07 := by decide +kernel

theorem inside07 : RowsOK tile07 left07 right07 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check07At0 : Selected tile07 left07 right07 0 := by decide +kernel

theorem check07At1 : Selected tile07 left07 right07 1 := by decide +kernel

theorem check07At2 : Selected tile07 left07 right07 2 := by decide +kernel

theorem check07At3 : Selected tile07 left07 right07 3 := by decide +kernel

theorem check07At4 : Selected tile07 left07 right07 4 := by decide +kernel

theorem check07At5 : Selected tile07 left07 right07 5 := by decide +kernel

theorem check07At6 : Selected tile07 left07 right07 6 := by decide +kernel

theorem check07At7 : Selected tile07 left07 right07 7 := by decide +kernel

theorem check07At8 : Selected tile07 left07 right07 8 := by decide +kernel

theorem check07At9 : Selected tile07 left07 right07 9 := by decide +kernel

theorem check07At10 : Selected tile07 left07 right07 10 := by decide +kernel

theorem accept07 : Ticket tile07 :=
  give_ticket input07 inside07
    (every_key (Selected tile07 left07 right07)
      check07At0 check07At1 check07At2 check07At3
      check07At4 check07At5 check07At6 check07At7
      check07At8 check07At9 check07At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 08. -/
abbrev left08 : Array11 := literalWords
  ![![-6,6,-10,0,2,6,0,-6,-2,0,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,8,0,-8,0,-4,18,-6,6,-18,4],
    ![0,-2,5,-3,5,-6,6,-5,3,-5,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,-7,7,-5,4,-7,-2,0,2,7,-4],
    ![7,-5,4,-7,-2,0,2,7,-4,5,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,0,-2,5,-3,5,-6,6,-5,3,-5],
    ![-8,0,-4,18,-6,6,-18,4,0,8,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 08. -/
abbrev right08 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,6,-5,-5,-5,6,6,-5,-5,-5,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,3,3,3,-8,3,-8,14,-8,3,-8],
    ![-3,-3,8,-3,8,-14,8,-3,8,-3,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-6,-6,5,5,5,-6,-6,5,5,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input08 : SitesOK tile08 := by decide +kernel

theorem inside08 : RowsOK tile08 left08 right08 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check08At0 : Selected tile08 left08 right08 0 := by decide +kernel

theorem check08At1 : Selected tile08 left08 right08 1 := by decide +kernel

theorem check08At2 : Selected tile08 left08 right08 2 := by decide +kernel

theorem check08At3 : Selected tile08 left08 right08 3 := by decide +kernel

theorem check08At4 : Selected tile08 left08 right08 4 := by decide +kernel

theorem check08At5 : Selected tile08 left08 right08 5 := by decide +kernel

theorem check08At6 : Selected tile08 left08 right08 6 := by decide +kernel

theorem check08At7 : Selected tile08 left08 right08 7 := by decide +kernel

theorem check08At8 : Selected tile08 left08 right08 8 := by decide +kernel

theorem check08At9 : Selected tile08 left08 right08 9 := by decide +kernel

theorem check08At10 : Selected tile08 left08 right08 10 := by decide +kernel

theorem accept08 : Ticket tile08 :=
  give_ticket input08 inside08
    (every_key (Selected tile08 left08 right08)
      check08At0 check08At1 check08At2 check08At3
      check08At4 check08At5 check08At6 check08At7
      check08At8 check08At9 check08At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 09. -/
abbrev left09 : Array11 := literalWords
  ![![-7,-2,5,-4,8,1,-10,12,-6,-5,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-10,4,2,-8,4,2,-6,10,-8,-8,18],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-2,2,4,-8,-2,10,-6,4,6,-12],
    ![4,10,-12,6,0,-6,12,-10,-4,10,-10],
    ![2,-14,11,2,-6,11,-11,-4,12,-5,2],
    ![7,1,-5,-1,1,0,6,-4,2,1,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,3,-3,1,1,-6,-1,2,0,1,2],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 09. -/
abbrev right09 : Array11 := literalWords
  ![![21,-12,-1,10,-12,-1,10,-12,10,-1,-12],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-12,10,-1,-12,10,-1,-1,10,-12,-1,10],
    ![-5,-5,17,-5,-5,6,-16,6,6,-5,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,7,-15,7,7,-4,7,-4,-4,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input09 : SitesOK tile09 := by decide +kernel

theorem inside09 : RowsOK tile09 left09 right09 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check09At0 : Selected tile09 left09 right09 0 := by decide +kernel

theorem check09At1 : Selected tile09 left09 right09 1 := by decide +kernel

theorem check09At2 : Selected tile09 left09 right09 2 := by decide +kernel

theorem check09At3 : Selected tile09 left09 right09 3 := by decide +kernel

theorem check09At4 : Selected tile09 left09 right09 4 := by decide +kernel

theorem check09At5 : Selected tile09 left09 right09 5 := by decide +kernel

theorem check09At6 : Selected tile09 left09 right09 6 := by decide +kernel

theorem check09At7 : Selected tile09 left09 right09 7 := by decide +kernel

theorem check09At8 : Selected tile09 left09 right09 8 := by decide +kernel

theorem check09At9 : Selected tile09 left09 right09 9 := by decide +kernel

theorem check09At10 : Selected tile09 left09 right09 10 := by decide +kernel

theorem accept09 : Ticket tile09 :=
  give_ticket input09 inside09
    (every_key (Selected tile09 left09 right09)
      check09At0 check09At1 check09At2 check09At3
      check09At4 check09At5 check09At6 check09At7
      check09At8 check09At9 check09At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

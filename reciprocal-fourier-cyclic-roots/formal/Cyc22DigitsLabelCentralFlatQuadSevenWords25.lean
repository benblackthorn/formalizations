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

/-- Left array of eleven integer coefficient rows for sector-seven representative 25. -/
abbrev left25 : Array11 := literalWords
  ![![-16,16,-6,8,-6,-2,0,2,6,-8,6],
    ![-10,2,-9,2,3,-5,12,-11,15,-8,9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![18,-16,18,-18,24,-16,10,-14,-6,6,-6],
    ![0,6,1,0,-4,-7,6,-5,8,-6,1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,0,-1,6,-8,5,-6,7,4,0,-1],
    ![16,-18,6,-6,6,14,-10,16,-24,18,-18],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,10,-9,8,-15,11,-12,5,-3,-2,9]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 25. -/
abbrev right25 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,9,-2,9,-13,-2,-13,9,-2,9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,6,-5,6,-16,17,-16,17,-16,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-6,5,-6,16,-17,16,-17,16,-6,5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,2,-9,2,-9,13,2,13,-9,2,-9]]

theorem input25 : SitesOK tile25 := by decide +kernel

theorem inside25 : RowsOK tile25 left25 right25 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check25At0 : Selected tile25 left25 right25 0 := by decide +kernel

theorem check25At1 : Selected tile25 left25 right25 1 := by decide +kernel

theorem check25At2 : Selected tile25 left25 right25 2 := by decide +kernel

theorem check25At3 : Selected tile25 left25 right25 3 := by decide +kernel

theorem check25At4 : Selected tile25 left25 right25 4 := by decide +kernel

theorem check25At5 : Selected tile25 left25 right25 5 := by decide +kernel

theorem check25At6 : Selected tile25 left25 right25 6 := by decide +kernel

theorem check25At7 : Selected tile25 left25 right25 7 := by decide +kernel

theorem check25At8 : Selected tile25 left25 right25 8 := by decide +kernel

theorem check25At9 : Selected tile25 left25 right25 9 := by decide +kernel

theorem check25At10 : Selected tile25 left25 right25 10 := by decide +kernel

theorem accept25 : Ticket tile25 :=
  give_ticket input25 inside25
    (every_key (Selected tile25 left25 right25)
      check25At0 check25At1 check25At2 check25At3
      check25At4 check25At5 check25At6 check25At7
      check25At8 check25At9 check25At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 26. -/
abbrev left26 : Array11 := literalWords
  ![![-4,4,4,2,4,-6,0,6,-4,-2,-4],
    ![0,-2,6,-12,-4,16,-10,-8,8,2,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,6,-11,0,1,-13,8,15,3,0,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,-12,5,7,-1,8,6,-2,-11,-5,10],
    ![12,5,-10,5,11,2,-6,-8,1,-7,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-1,10,0,-3,-15,-8,13,-1,0,11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,0,-4,-2,-8,8,10,-16,4,12,-6]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 26. -/
abbrev right26 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,14,3,-8,3,3,-8,3,3,-8,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,-15,7,7,-4,-4,-4,7,7,-4],
    ![4,-7,4,-7,-7,4,4,4,-7,-7,15],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-14,-3,8,8,-3,-3,8,-3,-3,8,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input26 : SitesOK tile26 := by decide +kernel

theorem inside26 : RowsOK tile26 left26 right26 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check26At0 : Selected tile26 left26 right26 0 := by decide +kernel

theorem check26At1 : Selected tile26 left26 right26 1 := by decide +kernel

theorem check26At2 : Selected tile26 left26 right26 2 := by decide +kernel

theorem check26At3 : Selected tile26 left26 right26 3 := by decide +kernel

theorem check26At4 : Selected tile26 left26 right26 4 := by decide +kernel

theorem check26At5 : Selected tile26 left26 right26 5 := by decide +kernel

theorem check26At6 : Selected tile26 left26 right26 6 := by decide +kernel

theorem check26At7 : Selected tile26 left26 right26 7 := by decide +kernel

theorem check26At8 : Selected tile26 left26 right26 8 := by decide +kernel

theorem check26At9 : Selected tile26 left26 right26 9 := by decide +kernel

theorem check26At10 : Selected tile26 left26 right26 10 := by decide +kernel

theorem accept26 : Ticket tile26 :=
  give_ticket input26 inside26
    (every_key (Selected tile26 left26 right26)
      check26At0 check26At1 check26At2 check26At3
      check26At4 check26At5 check26At6 check26At7
      check26At8 check26At9 check26At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 27. -/
abbrev left27 : Array11 := literalWords
  ![![-2,2,2,-10,2,8,0,-8,-2,10,-2],
    ![7,-4,-5,7,2,-6,-3,3,4,-8,3],
    ![-2,10,-2,-8,0,8,2,-10,2,2,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,3,-4,0,8,-9,-3,8,6,-5,-10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-6,10,5,-6,-8,3,9,-8,0,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-10,2,2,-2,-2,10,-2,-8,0,8,2],
    ![4,-7,-3,8,-4,-3,3,6,-2,-7,5]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 27. -/
abbrev right27 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,6,-5,-5,6,6,-5,-5,6,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-7,4,4,4,-7,-7,4,4,-7,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,-4,7,-4,-4,7,7,-4,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,5,5,-6,-6,5,5,-6,-6,5,5]]

theorem input27 : SitesOK tile27 := by decide +kernel

theorem inside27 : RowsOK tile27 left27 right27 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check27At0 : Selected tile27 left27 right27 0 := by decide +kernel

theorem check27At1 : Selected tile27 left27 right27 1 := by decide +kernel

theorem check27At2 : Selected tile27 left27 right27 2 := by decide +kernel

theorem check27At3 : Selected tile27 left27 right27 3 := by decide +kernel

theorem check27At4 : Selected tile27 left27 right27 4 := by decide +kernel

theorem check27At5 : Selected tile27 left27 right27 5 := by decide +kernel

theorem check27At6 : Selected tile27 left27 right27 6 := by decide +kernel

theorem check27At7 : Selected tile27 left27 right27 7 := by decide +kernel

theorem check27At8 : Selected tile27 left27 right27 8 := by decide +kernel

theorem check27At9 : Selected tile27 left27 right27 9 := by decide +kernel

theorem check27At10 : Selected tile27 left27 right27 10 := by decide +kernel

theorem accept27 : Ticket tile27 :=
  give_ticket input27 inside27
    (every_key (Selected tile27 left27 right27)
      check27At0 check27At1 check27At2 check27At3
      check27At4 check27At5 check27At6 check27At7
      check27At8 check27At9 check27At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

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

/-- Left array of eleven integer coefficient rows for sector-seven representative 19. -/
abbrev left19 : Array11 := literalWords
  ![![-42,42,-12,-18,34,-22,0,22,-34,18,12],
    ![11,-7,1,1,-8,6,-2,0,0,8,-10],
    ![-6,-12,12,-10,0,10,-12,12,6,-18,18],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![13,-5,-7,13,-5,0,12,-18,15,-4,-14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,-13,14,4,-15,18,-12,0,5,-13,7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![12,6,-18,18,-6,-12,12,-10,0,10,-12],
    ![7,-11,10,-8,0,0,2,-6,8,-1,-1]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 19. -/
abbrev right19 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-17,5,5,-17,16,-6,-6,16,-6,-6,16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-15,7,7,-15,18,-4,-4,7,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![15,-7,4,4,-7,4,4,-18,15,-7,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,17,-16,6,6,-16,6,6,-16,17,-5]]

theorem input19 : SitesOK tile19 := by decide +kernel

theorem inside19 : RowsOK tile19 left19 right19 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check19At0 : Selected tile19 left19 right19 0 := by decide +kernel

theorem check19At1 : Selected tile19 left19 right19 1 := by decide +kernel

theorem check19At2 : Selected tile19 left19 right19 2 := by decide +kernel

theorem check19At3 : Selected tile19 left19 right19 3 := by decide +kernel

theorem check19At4 : Selected tile19 left19 right19 4 := by decide +kernel

theorem check19At5 : Selected tile19 left19 right19 5 := by decide +kernel

theorem check19At6 : Selected tile19 left19 right19 6 := by decide +kernel

theorem check19At7 : Selected tile19 left19 right19 7 := by decide +kernel

theorem check19At8 : Selected tile19 left19 right19 8 := by decide +kernel

theorem check19At9 : Selected tile19 left19 right19 9 := by decide +kernel

theorem check19At10 : Selected tile19 left19 right19 10 := by decide +kernel

theorem accept19 : Ticket tile19 :=
  give_ticket input19 inside19
    (every_key (Selected tile19 left19 right19)
      check19At0 check19At1 check19At2 check19At3
      check19At4 check19At5 check19At6 check19At7
      check19At8 check19At9 check19At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 20. -/
abbrev left20 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![10,4,3,-13,2,-5,12,0,-6,-4,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![8,-3,2,-4,-4,8,-6,4,-11,10,-4],
    ![-8,0,8,0,4,-18,6,-6,18,-4,0],
    ![-7,2,-7,14,-8,-3,0,5,5,-7,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![8,-2,2,-12,12,-2,2,-8,2,0,-2],
    ![-10,4,-8,8,-4,10,-6,2,0,-2,6],
    ![-1,-5,0,7,-2,10,-8,3,-8,7,-3]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 20. -/
abbrev right20 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,-2,-13,9,-2,9,-2,-2,-2,-2,9],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-2,9,-2,-2,-2,-2,-2,-2,9,-2,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,7,-4,-4,7,-4,7,-15,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,-3,8,-3,8,-14,8,-3,8,-3,-3]]

theorem input20 : SitesOK tile20 := by decide +kernel

theorem inside20 : RowsOK tile20 left20 right20 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check20At0 : Selected tile20 left20 right20 0 := by decide +kernel

theorem check20At1 : Selected tile20 left20 right20 1 := by decide +kernel

theorem check20At2 : Selected tile20 left20 right20 2 := by decide +kernel

theorem check20At3 : Selected tile20 left20 right20 3 := by decide +kernel

theorem check20At4 : Selected tile20 left20 right20 4 := by decide +kernel

theorem check20At5 : Selected tile20 left20 right20 5 := by decide +kernel

theorem check20At6 : Selected tile20 left20 right20 6 := by decide +kernel

theorem check20At7 : Selected tile20 left20 right20 7 := by decide +kernel

theorem check20At8 : Selected tile20 left20 right20 8 := by decide +kernel

theorem check20At9 : Selected tile20 left20 right20 9 := by decide +kernel

theorem check20At10 : Selected tile20 left20 right20 10 := by decide +kernel

theorem accept20 : Ticket tile20 :=
  give_ticket input20 inside20
    (every_key (Selected tile20 left20 right20)
      check20At0 check20At1 check20At2 check20At3
      check20At4 check20At5 check20At6 check20At7
      check20At8 check20At9 check20At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 21. -/
abbrev left21 : Array11 := literalWords
  ![![-32,32,-6,-20,28,-22,0,22,-28,20,6],
    ![2,-4,-8,19,-4,-15,15,-6,-5,14,-8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![19,-5,-2,3,-15,7,11,-6,8,-16,-4],
    ![0,-2,6,-10,4,14,-14,-4,10,-6,2],
    ![2,0,-2,6,-10,4,14,-14,-4,10,-6],
    ![5,-19,4,16,-8,6,-11,-7,15,-3,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-2,8,-14,5,6,-15,15,4,-19,8]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 21. -/
abbrev right21 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-16,6,6,-5,6,-5,-5,6,-5,6,6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![15,-7,4,-7,-7,15,-7,4,4,-18,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-15,-4,18,-4,-4,7,-15,7,7,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,16,-6,-6,5,-6,5,5,-6,5,-6]]

theorem input21 : SitesOK tile21 := by decide +kernel

theorem inside21 : RowsOK tile21 left21 right21 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check21At0 : Selected tile21 left21 right21 0 := by decide +kernel

theorem check21At1 : Selected tile21 left21 right21 1 := by decide +kernel

theorem check21At2 : Selected tile21 left21 right21 2 := by decide +kernel

theorem check21At3 : Selected tile21 left21 right21 3 := by decide +kernel

theorem check21At4 : Selected tile21 left21 right21 4 := by decide +kernel

theorem check21At5 : Selected tile21 left21 right21 5 := by decide +kernel

theorem check21At6 : Selected tile21 left21 right21 6 := by decide +kernel

theorem check21At7 : Selected tile21 left21 right21 7 := by decide +kernel

theorem check21At8 : Selected tile21 left21 right21 8 := by decide +kernel

theorem check21At9 : Selected tile21 left21 right21 9 := by decide +kernel

theorem check21At10 : Selected tile21 left21 right21 10 := by decide +kernel

theorem accept21 : Ticket tile21 :=
  give_ticket input21 inside21
    (every_key (Selected tile21 left21 right21)
      check21At0 check21At1 check21At2 check21At3
      check21At4 check21At5 check21At6 check21At7
      check21At8 check21At9 check21At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

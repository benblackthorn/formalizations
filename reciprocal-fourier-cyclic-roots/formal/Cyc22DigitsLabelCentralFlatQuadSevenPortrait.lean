module

public import Cyc22DigitsLabelCentralFlatQuadSevenRights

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

/-- Table of forty-one ordered mark pairs. -/
abbrev portrait : Fin 41 → ℕ × ℕ :=
  ![(20524,110208),(112336,12120),(11508,112924),(92924,182608),
    (167324,164008),(167325,164009),(120208,118924),(28308,45724),
    (33121,40936),(46636,62620),(39124,35808),(39125,35809),
    (36424,9408),(173024,96808),(173009,96825),(173008,96824),
    (55836,96420),(81208,71024),(80624,71608),(80625,71609),
    (61412,90816),(78212,74016),(59020,93236),(83840,68440),
    (48816,181612),(138420,92036),(186424,44008),(192840,37640),
    (44009,15125),(44008,15124),(43424,15708),(18636,40520),
    (40336,18821),(41012,18116),(15540,43640),(10909,62625),
    (10908,62624),(10324,63208),(61412,12116),(13715,64119),
    (13722,64139)]

/-- Two scale modes assigned to each tile. -/
abbrev modes : Fin 41 → Mode :=
  ![(false,true),(false,true),(false,true),(false,true),(false,true),(true,true),
    (false,true),(false,true),(true,true),(false,true),(false,true),(true,true),
    (false,true),(false,true),(true,true),(false,true),(false,true),(false,true),
    (false,true),(true,true),(false,true),(false,true),(false,true),(false,true),
    (false,true),(false,true),(false,true),(false,true),(true,true),(false,true),
    (false,true),(false,true),(true,true),(false,true),(false,true),(true,true),
    (false,true),(false,true),(false,true),(true,false),(true,false)]

/-- Readiness of a tile with the specified ordered mark pair. -/
abbrev Fidelity (s : Tile) (r : ℕ × ℕ) (m : Mode) :=
  Ready s m ∧ s.stamp = r

/-- Uniqueness of a portrait and exclusion of all reversed coincidences. -/
abbrev Alone (i : Fin 41) :=
  ∀ j : Fin 41, (portrait i = portrait j → i = j) ∧
    portrait i ≠ (portrait j).swap

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

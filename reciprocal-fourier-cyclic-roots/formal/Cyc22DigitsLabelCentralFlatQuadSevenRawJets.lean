module

public import Cyc22DigitsLabelCentralFlatQuadSevenReadout

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- Reverse the sign of each key; this is not a new choice of order. -/
abbrev opposite (y : Quartet) : Quartet := (-y.1,fun i => -y.2 i)

theorem opposite_slots (t : Quartet) : slots (opposite t) = -slots t := by
  funext i
  fin_cases i <;> rfl

theorem opposite_ok {t : Quartet} (ht : Separated t) : Separated (opposite t) := by
  simpa [Separated,opposite,Sites,Clean] using ht

/-- Determinant of the matrix of local polynomial packets. -/
abbrev raw (y : Quartet) (x : Row F) := (localGrid x y).det

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {y t : Quartet} {r s u h k l : F}

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

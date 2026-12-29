module

public import Cyc22DigitsLabelCentralFlatJetRows

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Coordinate waves evaluated at the scaled label residues. -/
abbrev wave (q : C22ProjectiveRoot) (y : Labels) (a : F) : Vec ℂ :=
  fun i => capWave q (a * y i)

/-- Integer sign negative on the selected set and positive outside. -/
@[expose] def ink (N : Keys) (a : F) : ℤ := if a ∈ N then -1 else 1

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

module

public import Cyc22PaleyCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Ten fixed positions of the reference column mask. -/
@[expose] def tenV : Shore := {4,7,12,13,14,16,17,19,20,21}

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

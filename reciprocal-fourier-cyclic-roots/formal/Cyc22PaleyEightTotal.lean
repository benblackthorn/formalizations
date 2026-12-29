module

public import Cyc22PaleyEightLabels
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Native (8,10) orientation only. It is not multiplied by any
complement, transpose, stabilizer, or choice of primitive root. -/
theorem eight_ten_count (q : C22ProjectiveRoot) :
    (positiveSites q 8 10).card = 16940 := by
  rw [eight_sites,firstEight_size]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22PaleyDoubleOrders

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- These identities hold as integer polynomial identities. No
division or truncation can lose a coefficient. -/
theorem delay_four (t u v i a : F) :
    stencil (fun x => x^4) t u v i - stencil (fun x => (x+a)^4) t u v i =
      -(4*a*stencil (fun x => x^3) t u v i) := by
  unfold stencil
  ring

theorem delay_five (t u v i a : F) :
    stencil (fun x => x^5) t u v i - stencil (fun x => (x+a)^5) t u v i =
      -(5*a*stencil (fun x => x^4) t u v i + 10*a^2*stencil (fun x => x^3) t u v i) := by
  unfold stencil
  ring

theorem delay_six (t u v i a : F) :
    stencil (fun x => x^6) t u v i - stencil (fun x => (x+a)^6) t u v i =
      -(6*a*stencil (fun x => x^5) t u v i + 15*a^2*stencil (fun x => x^4) t u v i +
        20*a^3*stencil (fun x => x^3) t u v i) := by
  unfold stencil
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

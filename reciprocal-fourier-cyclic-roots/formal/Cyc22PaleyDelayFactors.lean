module

public import Cyc22PaleyDelayPowers

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Linear coefficient involving the triple sum and the scaled displacement. -/
@[expose] def gapLower (t u v c d : F) : F := 2*(t+u+v) - 3*d*c

/-- Middle quadratic expression in the triple, displacement and centre. -/
@[expose] def gapMiddle (t u v c d : F) : F :=
  threeH t u v + 2*threeE t u v + 2*d*(t+u+v)*(1-c) - 4*d^2*c

/-- Quadratic expression with the displacement multiplied by the centre. -/
@[expose] def gapBottom (t u v c d : F) : F :=
  threeH t u v - 2*d*(t+u+v)*c + 2*d^2*c^2

/-- Gap kernel at zero and one multiplied by a monomial. -/
@[expose] def gapBlock (c : F) (j : ℕ) (i : F) : F := gapKernel 0 1 c i * i^j

theorem gap_form_four (t u v c d : F) :
    gapStencil (fun x => x^4) t u v c d = fun i =>
      ((-12)*d*threeVD t u v) * gapBlock c 0 i := by
  funext i
  rw [gapStencil,delay_four,form_three]
  unfold gapBlock gapKernel
  ring

theorem gap_form_five (t u v c d : F) :
    gapStencil (fun x => x^5) t u v c d = fun i =>
      ((-10)*d*threeVD t u v) * (shiftedLinear t u v d * gapBlock c 1 i +
        gapLower t u v c d * gapBlock c 0 i) := by
  funext i
  rw [gapStencil,delay_five,form_four,form_three]
  unfold gapBlock gapKernel shiftedLinear gapLower
  ring

theorem gap_form_six (t u v c d : F) :
    gapStencil (fun x => x^6) t u v c d = fun i =>
      ((-30)*d*threeVD t u v) * (shiftedQuadratic t u v d * gapBlock c 2 i +
        gapMiddle t u v c d * gapBlock c 1 i + gapBottom t u v c d * gapBlock c 0 i) := by
  funext i
  rw [gapStencil,delay_six,form_five,form_four,form_three]
  unfold gapBlock gapKernel shiftedQuadratic gapMiddle gapBottom
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

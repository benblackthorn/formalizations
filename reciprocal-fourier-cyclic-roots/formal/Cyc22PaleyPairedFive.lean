module

public import Cyc22PaleyCrossAtom

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem mix_order_five (t u v r s w : F) :
    mixedStencil (fun x => x^5) t u v r s w = fun i j =>
      crossAtom 5 1 4 t u v r s w i j +
      crossAtom 10 2 3 t u v r s w i j +
      crossAtom 10 3 2 t u v r s w i j +
      crossAtom 5 4 1 t u v r s w i j := by
  funext i j
  unfold mixedStencil crossAtom crossFactor
  ring

theorem paired_order_five (P N : Keys) (t u v d : F) :
    signPair P N (mixedStencil (fun x => x^5) t u v (t+d) (u+d) (v+d)) =
      5 * (shiftFactor 1 4 t u v d + shiftFactor 4 1 t u v d) *
        (wordPower P N 1 * wordPower P N 4) +
      10 * (shiftFactor 2 3 t u v d + shiftFactor 3 2 t u v d) *
        (wordPower P N 2 * wordPower P N 3) := by
  rw [mix_order_five]
  simp only [pair_plus,cross_read,shiftFactor]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

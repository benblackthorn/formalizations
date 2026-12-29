module

public import Cyc22PaleySixFieldArcs
public import Cyc22PaleySixFieldDivide
public import Cyc22PaleyNormalize
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Three-site set with endpoints zero and one. -/
@[expose] def tri (t : F) : Keys := {0,1,t}
/-- Monic cubic vanishing at zero, one and the chosen third key. -/
@[expose] def cubic (t x : F) : F := x*(x-1)*(x-t)

theorem map_back {p q : F} (hpq : p ≠ q) (S : Keys) :
    arcs p (q-p) (normalKeys p q S) = S := by
  have he : (fun x => p+x*(q-p)) = twoLift p q := by
    funext x
    rw [twoLift]
    ring
  rw [arcs,he,lift_normal hpq]

theorem unroll {p q r : F} (hpq : p ≠ q) :
    p+twoCoord p q r*(q-p) = r := by
  rw [twoCoord,div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)]
  ring

theorem three_chart {p q r : F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    twoCoord p q r ≠ 0 ∧ twoCoord p q r ≠ 1 ∧
      ({p,q,r} : Keys) = arcs p (q-p) (tri (twoCoord p q r)) := by
  have he : p+twoCoord p q r*(q-p) = r := unroll hpq
  have hq : p+(q-p) = q := by ring
  refine ⟨fun h => hpr ?_,fun h => hqr ?_,?_⟩
  · simpa only [h,zero_mul,add_zero] using he
  · simpa only [h,one_mul,hq] using he
  · simp only [arcs,tri,Finset.image_insert,Finset.image_singleton,zero_mul,
      add_zero,one_mul,hq,he]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

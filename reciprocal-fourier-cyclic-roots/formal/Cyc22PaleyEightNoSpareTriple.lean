module

public import Cyc22PaleyEightNoSpareCubes

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

/-- Vandermonde product of the row with the appended site. -/
abbrev weight (m : CentralFold.TripleJets.Labels) (u : F) := vand (border m u)
/-- Vandermonde product of the three fixed row entries. -/
abbrev factor (m : CentralFold.TripleJets.Labels) :=
  (m 1-m 0)*(m 2-m 0)*(m 2-m 1)

theorem product_weight (m : CentralFold.TripleJets.Labels) (u : F) :
    weight m u = factor m * (u-m 0)*(u-m 1)*(u-m 2) := by
  change (m 1-m 0)*(m 2-m 0)*(u-m 0)*(m 2-m 1)*(u-m 1)*(u-m 2) = _
  unfold factor
  ring

theorem live_weight {m : CentralFold.TripleJets.Labels} {x : F} (hm : Clean m)
    (e : x ∉ Sites m) : weight m x ≠ 0 := by
  have a : x ≠ m 0 := fun k => e (k.symm ▸ in_sites m 0)
  have b : x ≠ m 1 := fun k => e (k.symm ▸ in_sites m 1)
  have c : x ≠ m 2 := fun k => e (k.symm ▸ in_sites m 2)
  have d : factor m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hm.1.symm) (sub_ne_zero.mpr hm.2.1.symm))
      (sub_ne_zero.mpr hm.2.2.symm)
  rw [product_weight]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero d (sub_ne_zero.mpr a))
    (sub_ne_zero.mpr b)) (sub_ne_zero.mpr c)

theorem affine_weight (m : CentralFold.TripleJets.Labels) (x y z : F) (j : x+y+z = center3 m) :
    ∃ c d : F, weight m x = c*x+d ∧ weight m y = c*y+d ∧ weight m z = c*z+d := by
  let k := factor m
  let e := m 0*m 1+m 0*m 2+m 1*m 2
  refine ⟨k*(e-x*y-x*z-y*z),k*(x*y*z-m 0*m 1*m 2),?_⟩
  have v (u : F) : weight m u =
      k*(e-x*y-x*z-y*z)*u+k*(x*y*z-m 0*m 1*m 2)+k*(u-x)*(u-y)*(u-z) := by
    rw [product_weight]
    unfold center3 at j
    dsimp only [e,k]
    linear_combination factor m*u^2*j
  exact ⟨by simpa using v x,by simpa using v y,by simpa using v z⟩

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

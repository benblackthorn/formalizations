module

public import Cyc22PaleySixFieldQuadratic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Divide by the cubic through the *specified* three sites.
The coefficient of x survives as the degree-four coefficient. -/
theorem divide_three {A : Polynomial F} {p q r t : F} (hd : A.natDegree < 5)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : A.eval p = t) (hq : A.eval q = t) (hr : A.eval r = t) :
    ∃ b : F, ∀ x : F, A.eval x - t = (A.coeff 4*x+b)*((x-p)*(x-q)*(x-r)) := by
  let b := A.coeff 3+A.coeff 4*(p+q+r)
  let e := p*q+p*r+q*r
  let a₂ := A.coeff 2-A.coeff 4*e+b*(p+q+r)
  let a₁ := A.coeff 1+A.coeff 4*(p*q*r)-b*e
  let a₀ := A.coeff 0-t+b*(p*q*r)
  have he (x : F) :
      A.eval x - t - (A.coeff 4*x+b)*((x-p)*(x-q)*(x-r)) = a₂*x^2+a₁*x+a₀ := by
    rw [eval_quartic hd]
    dsimp only [a₂,a₁,a₀,e,b]
    ring
  have hu := he p
  have hv := he q
  have hw := he r
  simp only [hp,hq,hr,sub_self,zero_mul,mul_zero] at hu hv hw
  obtain ⟨h₂,h₁,h₀⟩ := zero_quadratic hpq hpr hqr hu.symm hv.symm hw.symm
  refine ⟨b,fun x => sub_eq_zero.mp ?_⟩
  rw [he,h₂,h₁,h₀]
  ring

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

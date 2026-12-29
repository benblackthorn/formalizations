module

public import Cyc22PaleySixFieldLacuna

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Lacuna

/-- Four coefficient equations and the missing degree-three coefficient.
The root set is the actual shifted larger column parity. -/
theorem quotient (L : Lacuna) (q : C22ProjectiveRoot) (r : Five)
    (hc : r.keys.card = 5) (hz : L.clears q r.keys) :
    let p := capWave q
    let t := L.beta q r
    L.a+t*r.sym5 p = 0 ∧
    L.b-t*r.sym4 p+L.f*r.sym5 p = 0 ∧
    L.c-L.f*r.sym4 p+t*r.sym3 p = 0 ∧
    L.f*r.sym3 p-t*r.sym2 p = 0 ∧
    L.d-L.f*r.sym2 p+t*r.sym1 p = 0 := by
  let p := capWave q
  let t := L.beta q r
  have ht : t = L.e + L.f*r.sym1 p := rfl
  refine cut_five (q := q) hc 3 (.inl rfl) (L.a+t*r.sym5 p)
    (L.b-t*r.sym4 p+L.f*r.sym5 p) (L.c-L.f*r.sym4 p+t*r.sym3 p)
    (L.f*r.sym3 p-t*r.sym2 p) (L.d-L.f*r.sym2 p+t*r.sym1 p) ?_
  intro u hu
  have h₁ : L.value (p u) = 0 := hz u hu
  have h₂ := r.vanishes p hu
  rw [value] at h₁
  rw [Five.via] at h₂
  change L.a+t*r.sym5 p + (L.b-t*r.sym4 p+L.f*r.sym5 p)*p u +
    (L.c-L.f*r.sym4 p+t*r.sym3 p)*p u^2 + (L.f*r.sym3 p-t*r.sym2 p)*p u^3 +
    (L.d-L.f*r.sym2 p+t*r.sym1 p)*p u^4 = 0
  linear_combination h₁ - (L.f*p u+t)*h₂ + (p u)^5*ht

end SixField.Lacuna

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

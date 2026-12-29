module

public import Cyc22PaleySixFieldFive

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

variable {K : Type} [CommRing K] (r : Five) (g : F → K)

/-- Elementary symmetric sum of degree 1 on the five transformed entries. -/
@[expose] def sym1 : K :=
  g r.a + g r.b + g r.c + g r.d + g r.e

/-- Elementary symmetric sum of degree 2 on the five transformed entries. -/
@[expose] def sym2 : K :=
  g r.a*g r.b + g r.a*g r.c + g r.a*g r.d + g r.a*g r.e + g r.b*g r.c + g r.b*g r.d +
  g r.b*g r.e + g r.c*g r.d + g r.c*g r.e + g r.d*g r.e

/-- Elementary symmetric sum of degree 3 on the five transformed entries. -/
@[expose] def sym3 : K :=
  g r.a*g r.b*g r.c + g r.a*g r.b*g r.d + g r.a*g r.b*g r.e + g r.a*g r.c*g r.d +
  g r.a*g r.c*g r.e + g r.a*g r.d*g r.e + g r.b*g r.c*g r.d + g r.b*g r.c*g r.e +
  g r.b*g r.d*g r.e + g r.c*g r.d*g r.e

/-- Elementary symmetric sum of degree 4 on the five transformed entries. -/
@[expose] def sym4 : K :=
  g r.a*g r.b*g r.c*g r.d + g r.a*g r.b*g r.c*g r.e + g r.a*g r.b*g r.d*g r.e +
  g r.a*g r.c*g r.d*g r.e + g r.b*g r.c*g r.d*g r.e

/-- Elementary symmetric sum of degree 5 on the five transformed entries. -/
@[expose] def sym5 : K :=
  g r.a*g r.b*g r.c*g r.d*g r.e

/-- Evaluation of the monic quintic formed from the five symmetric sums. -/
@[expose] def via (x : K) : K :=
  x^5 - r.sym1 g*x^4 + r.sym2 g*x^3 - r.sym3 g*x^2 + r.sym4 g*x - r.sym5 g

theorem product_form (x : K) :
    r.via g x = (x-g r.a)*(x-g r.b)*(x-g r.c)*(x-g r.d)*(x-g r.e) := by
  unfold via sym1 sym2 sym3 sym4 sym5
  ring

theorem vanishes {x : F} (hx : x ∈ r.keys) : r.via g (g x) = 0 := by
  rw [product_form]
  simp only [keys,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h|h|h <;> rw [h] <;> simp

theorem field_zero (x : F) : r.via id x = 0 ↔ x ∈ r.keys := by
  simp only [product_form,id_eq,mul_eq_zero,sub_eq_zero,keys,
    Finset.mem_insert,Finset.mem_singleton,or_assoc]

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

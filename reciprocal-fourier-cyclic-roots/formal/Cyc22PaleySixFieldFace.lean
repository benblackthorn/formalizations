module

import Cyc22PaleyQuarticPair
public import Cyc22PaleySixFieldPascal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

theorem actual_degree {a : ℕ} {A : Polynomial F} (ha : BelowDegree A a)
    (hp : 0 < a) : A.natDegree < a := by
  rcases ha with h|h
  · rw [h,Polynomial.natDegree_zero]
    exact hp
  · exact h

theorem quartic_face {P N : Keys} (hp : 0 < P.card) (h : Fault 5 1 P N) :
    Face 5 P N := by
  obtain ⟨A,B,ha,hb,he,h₁,h₂⟩ := h
  have hu : B.coeff 0 ≠ 0 := by
    intro hz
    exact he (bounded_roots hb hp (fun i _ => (constant_site hb i).trans hz))
  refine ⟨A,actual_degree ha (by decide),-B.coeff 0,neg_ne_zero.mpr hu,?_,?_⟩
  · intro i hi
    rw [← constant_site hb i]
    exact eq_neg_of_add_eq_zero_left (h₁ i hi)
  · intro i hi
    rw [neg_neg,← constant_site hb i]
    exact sub_eq_zero.mp (h₂ i hi)

theorem turn_face {a : ℕ} {P N : Keys} (h : Face a P N) : Face a N P := by
  obtain ⟨A,ha,t,ht,h₁,h₂⟩ := h
  refine ⟨A,ha,-t,neg_ne_zero.mpr ht,h₂,?_⟩
  intro i hi
  rw [neg_neg]
  exact h₁ i hi

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

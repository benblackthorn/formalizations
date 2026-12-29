module

public import Cyc22PaleySixFieldFace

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

/-- The second actual square rules out a quartic of exact degree four.
Its smaller block is a nonzero polynomial of degree at most one. -/
theorem cubic_face {P N : Keys} (hp : 0 < P.card) (hs : 6 ≤ (P ∪ N).card)
    (f : Fault 5 1 P N) (g : Fault 4 2 P N) : Face 4 P N := by
  obtain ⟨A,ha,t,ht,hp',hn'⟩ := quartic_face hp f
  obtain ⟨B,D,hb,hd,hd',h₁,h₂⟩ := g
  have hb' := actual_degree hb (by decide)
  have he : (Polynomial.C (-t)*B).natDegree < 4 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hb'
  have hdeg : BelowDegree (A*D - Polynomial.C (-t)*B) 6 := by
    have h := (Polynomial.natDegree_mul_le (p := A) (q := D)).trans_lt
      (show A.natDegree+D.natDegree < 6 by
        have := actual_degree hd (by decide)
        omega)
    exact .inr ((Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h (by omega)))
  have hz : A*D = Polynomial.C (-t)*B := by
    apply sub_eq_zero.mp
    apply bounded_roots hdeg hs
    intro x hx
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C]
    rcases Finset.mem_union.mp hx with hx|hx
    · rw [hp' x hx,eq_neg_of_add_eq_zero_left (h₁ x hx),neg_mul_neg,sub_self]
    · rw [hn' x hx,sub_eq_zero.mp (h₂ x hx),sub_self]
  have hn : A ≠ 0 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    intro he'
    apply ht
    rw [← hp' x hx,he',Polynomial.eval_zero]
  rw [← hz,Polynomial.natDegree_mul hn hd'] at he
  exact ⟨A,by omega,t,ht,hp',hn'⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

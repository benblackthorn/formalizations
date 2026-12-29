module

public import Cyc22DigitsLabelCentralFlatQuadNodal
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys}

/-- The identity is on the whole field. At x∈C the nodal
factor itself is zero; at x∈D one uses the signed equation. -/
theorem nodal_zero (hc : C.card = 6) (hd : D.card = 5)
    (hu : C ∪ D = Finset.univ) (ht : SignedTail C D 7 4) : footprint C 0 = 0 := by
  obtain ⟨P,Q,hp,hq,he,ho,hn⟩ := ht
  obtain ⟨c,hnc,hy⟩ := constant_quotient hc hd hp hq he ho hn
  have hl := hole_sum hq (by decide) C 0 (by omega)
  apply mul_left_cancel₀ hnc
  rw [mul_zero]
  calc
    _ = 2 * ∑ x : F, Q.eval x * ((nodesAt C).eval x * x^0) := by
      rw [footprint,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hm : x ∈ C ∪ D := hu.symm ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hm with h|h
      · rw [node_value h]; ring
      calc
        _ = c*(nodesAt C).eval x*((nodesAt C).eval x*x^0) := by ring
        _ = _ := by rw [hy x h,mul_assoc]
    _ = 0 := by rw [hl,mul_zero]

theorem partition_trace (ha : Disjoint C D) (hu : C ∪ D = Finset.univ)
    (i : ℕ) (hi : i < 10) : (∑ x ∈ C, x^i) = -(∑ x ∈ D, x^i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Finset.sum_union ha,hu,small_trace i hi]

theorem nodal_scatter (hc : C.card = 6) (hd : D.card = 5)
    (ha : Disjoint C D) (hu : C ∪ D = Finset.univ) (ht : SignedTail C D 7 4) :
    Scatter D := by
  have h₁ : (∑ x ∈ C, x) = -(∑ x ∈ D, x) := by
    simpa only [pow_one] using partition_trace ha hu 1 (by decide)
  have h₂ := nodal_zero hc hd hu ht
  rw [trace_second C 0 (by omega),h₁,partition_trace ha hu 2 (by decide),neg_sq] at h₂
  have hs : (∑ x ∈ D, x^2) = (-2)*(∑ x ∈ D, x)^2 := by
    have hh := sub_eq_zero.mp h₂
    rw [neg_mul,← hh,neg_neg]
  rw [Scatter,hs,hd,Nat.cast_ofNat,← mul_assoc,show (5 : F)*(-2) = 1 by decide,one_mul]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurSums

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

theorem strip_dead {D J : Keys} {x : F} (h : x ∉ (Low.fixed D J)ᶜ) : strip D J x = 0 := by
  have hx : x ∈ Low.fixed D J := by simpa using h
  rw [strip,Low.roots_at hx,mul_zero]

theorem restrict_single (D J : Keys) (p : F → F) :
    (∑ x, strip D J x * p x) =
    ∑ x ∈ (Low.fixed D J)ᶜ, strip D J x * p x := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [strip_dead hx,zero_mul]

theorem restrict_pairs (D J : Keys) (p : F → F → F) :
    (∑ x, ∑ v, strip D J x * strip D J v * (x-v)^2 * p x v) =
    ∑ x ∈ (Low.fixed D J)ᶜ, ∑ v ∈ ((Low.fixed D J)ᶜ).erase x,
      strip D J x * strip D J v * (x-v)^2 * p x v := by
  calc
    _ = ∑ x ∈ (Low.fixed D J)ᶜ, ∑ v,
        strip D J x * strip D J v * (x-v)^2 * p x v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [strip_dead hx,zero_mul,Finset.sum_const_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      by_cases h : v = x
      · simp [h]
      have hk : v ∉ (Low.fixed D J)ᶜ :=
        fun hi => hv (Finset.mem_erase.mpr ⟨h,hi⟩)
      rw [strip_dead hk,mul_zero,zero_mul,zero_mul]

theorem singleton_weight (D J : Keys) (x : F) :
    Sixth.kernel D J {x} = strip D J x := by
  simp only [Sixth.kernel,Finset.prod_singleton,Low.weight_one,strip,mark]

theorem pair_weight (D J : Keys) {x v : F} (h : x ≠ v) :
    Sixth.kernel D J {x,v} = -(strip D J x * strip D J v * (x-v)^2) := by
  have he : x ∉ ({v} : Keys) := by simpa using h
  rw [Sixth.kernel,Finset.prod_insert he,Finset.prod_singleton,Low.weight_two _ h]
  unfold strip mark
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

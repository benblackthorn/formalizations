module

import Cyc22DigitsLabelCentralFlatSynthesis
public import Cyc22PaleyEightNoSpareFourKeys

import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {q : C22ProjectiveRoot} {A S : Signal} {x : F} {d : ℂ}

theorem inverse_cost (u : F)
    (h : ∀ t, Cost q (ft q S x) (d * ft q S t)) :
    Cost q (ft q S x) (11*d*S u) := by
  have e : 11*d*S u = ∑ t, (d*ft q S t) * capWave q (-(t*u)) := by
    calc
      _ = d * synth q (ft q S) u := by rw [synth_ft]; ring
      _ = _ := by
        rw [synth,Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [e]
  exact cost_sum _ _ _ _ fun t _ => (h t).turn _

/-- The equality of S and A is needed **on the actual A layer**
only. The Fourier argument and the price use the same q. -/
theorem small_cost {E : Keys} (ha : Within E A) (he : ∀ u ∈ E, S u = A u)
    (h : ∀ t, Cost q (ft q S x) (d * ft q S t)) :
    Cost q (ft q S x) (11*d*ft q A x) := by
  have e : 11*d*ft q A x = ∑ u ∈ E, (11*d*S u) * capWave q (x*u) := by
    rw [ft_wave,Finset.mul_sum]
    have h₁ : (∑ u, 11*d*(A u*capWave q (x*u))) =
        ∑ u ∈ E, 11*d*(A u*capWave q (x*u)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      have hz : A u = 0 := Classical.byContradiction fun z => hu (ha u z)
      rw [hz,zero_mul,mul_zero]
    rw [h₁]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [he u hu,mul_assoc (11*d)]
  rw [e]
  exact cost_sum _ _ _ _ fun u _ => (inverse_cost u h).turn _

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

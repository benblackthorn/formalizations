module

import Cyc22DigitsLabelCentralFlatSynthesis
public import Cyc22PaleyEightNoSpareAllKeys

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

variable {q : C22ProjectiveRoot} {T : Keys} {A S : Signal} {d : ℂ}

theorem linear_inverse (u : F)
    (h : ∀ t, Combination q T (ft q S) (d * ft q S t)) :
    Combination q T (ft q S) (11*d*S u) := by
  have e : 11*d*S u = ∑ t, (d*ft q S t) * capWave q (-(t*u)) := by
    calc
      _ = d * synth q (ft q S) u := by rw [synth_ft]; ring
      _ = _ := by
        rw [synth,Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [e]
  exact lin_sum _ _ _ _ _ fun t _ => (h t).rotate _

theorem linear_layer {E : Keys} (ha : Within E A) (he : ∀ u ∈ E, S u = A u)
    (h : ∀ t, Combination q T (ft q S) (d * ft q S t)) (x : F) :
    Combination q T (ft q S) (11*d*ft q A x) := by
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
  exact lin_sum _ _ _ _ _ fun u _ => (linear_inverse u h).rotate _

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

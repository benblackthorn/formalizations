module

import Cyc22DigitsLabelCentralFlatSynthesis
public import Cyc22PaleyEightNoSpareThreeFree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

variable {q : C22ProjectiveRoot} {T : Keys} {Q S : Signal} {y z : CentralFold.TripleJets.Labels}

theorem DependEight.all (h : DependEight q y T Q (z 0) (z 1) (z 2))
    (e : Sites z = Tᶜ) (t : F) :
    Combination q T Q (minor q y (z 0) (z 1) (z 2) * Q t) := by
  by_cases ht : t ∈ T
  · exact direct T Q ht (integral_minor _ _ _ _ _)
  have hz : t ∈ Sites z := by rw [e]; exact Finset.mem_compl.mpr ht
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact h.first_key
  · rw [← minor_cycle q y (z 0) (z 1) (z 2)]
    exact h.cycle.first_key
  rw [← minor_cycle q y (z 0) (z 1) (z 2),← minor_cycle q y (z 1) (z 2) (z 0)]
  exact h.cycle.cycle.first_key

theorem eight_missing (q : C22ProjectiveRoot) (hz : Clean z)
    (e : Sites z = Tᶜ) (hy : ∀ i, S (y i) = 0) :
    DependEight q (-y) T (ft q S) (z 0) (z 1) (z 2) := by
  intro i
  let g := fun t => ft q S t * capWave q (-(t*y i))
  have w : (∑ t ∈ T, g t) + ∑ t ∈ Tᶜ, g t = 0 := by
    rw [Finset.sum_add_sum_compl T g]
    change synth q (ft q S) (y i) = 0
    rw [synth_ft,hy,mul_zero]
  have a : accumulated q (-y) T (ft q S) i = ∑ t ∈ T, g t := by
    simpa only [accumulated,g,col,CentralFold.TripleJets.wave,Pi.neg_apply,
        mul_neg] using Finset.sum_coe_sort T g
  rw [← e,three_sum hz] at w
  rw [a]
  simpa only [col,CentralFold.TripleJets.wave,Pi.neg_apply,mul_neg,g] using w

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

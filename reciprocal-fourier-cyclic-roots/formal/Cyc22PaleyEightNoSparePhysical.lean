module

public import Cyc22PaleyEightNoSpareEight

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

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem at_least_two (p : (U,V) ∈ positiveSites q 8 9) (h : doubles U = 0) :
    2 ≤ doubles V := by
  obtain ⟨hu,hv⟩ := sizes p
  obtain ⟨A,B,w⟩ := witness p
  have hxy : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans h))
  have hr : (keys U 0 ∪ keys U 1).card = 8 := by
    have := key_sizes U
    omega
  have hm := disjoint_layer_bound w hxy hr
  have := key_sizes V
  omega

/-- In the six-plus-two stratum the rows overlap once or twice.
In particular a construction on eight disjoint row keys cannot
contribute, even as a deletion of a ten-column parent. -/
theorem six_requires_overlap (p : (U,V) ∈ positiveSites q 8 9) (h : majority U = 6) :
    majority V = 5 ∧ doubles V ≤ 1 ∧ (doubles U = 1 ∨ doubles U = 2) := by
  have t := step_bound p
  have u := at_least_two p
  unfold Steps at t
  by_cases e : doubles U = 0
  · have := u e
    omega
  omega

theorem disjoint_row_profiles (p : (U,V) ∈ positiveSites q 8 9) (h : doubles U = 0) :
    ((majority U = 4 ∨ majority U = 5) ∧ majority V = 7 ∧ doubles V = 2) ∨
      (majority U = 4 ∧ majority V = 6 ∧ (doubles V = 2 ∨ doubles V = 3)) := by
  have t := step_bound p
  have u := at_least_two p h
  unfold Steps at t
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

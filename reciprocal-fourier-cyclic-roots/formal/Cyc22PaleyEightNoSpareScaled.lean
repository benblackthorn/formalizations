module

public import Cyc22PaleyEightNoSpareValues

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

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

theorem scale_two (t : Quartet) (m : CentralFold.TripleJets.Labels) (h x : F) :
    4 * (polyAt t m h x).coeff 2 =
    (2*h^2+3*curvature t)*(x^2*weight m x)
      - (2*center3 m*curvature t)*(x*weight m x)
      + (curvature t*offset m)*weight m x := by
  rw [value_at,term2]
  unfold curvature
  linear_combination weight m x * twice_div ((h*x)^2) +
    (7*(profile t).q*weight m x)*border_form m x

theorem scale_three (t : Quartet) (m : CentralFold.TripleJets.Labels) (h x : F) :
    12 * (polyAt t m h x).coeff 3 =
    (2*h^3+9*curvature t*h)*(x^3*weight m x)
      - (6*center3 m*curvature t*h)*(x^2*weight m x)
      + (3*curvature t*h*offset m)*(x*weight m x)
      + driftTerm t m x := by
  rw [value_at,term3]
  unfold curvature driftTerm
  linear_combination weight m x * six_div ((h*x)^3) +
    (21*(profile t).q*h*x*weight m x)*border_form m x

/-- Vanishing sums of polynomial coefficients through degree three. -/
abbrev agrees (Y : Keys) (t : Quartet) (m : CentralFold.TripleJets.Labels) (h : F) :=
  ∀ n : ℕ, n ≤ 3 → (∑ x ∈ Y, (polyAt t m h x).coeff n) = 0

theorem start_coeff {t : Quartet} {m : CentralFold.TripleJets.Labels} {h : F} {Y : Keys}
    (e : agrees Y t m h) :
    powerAt Y m 0 = 0 ∧ h * powerAt Y m 1 = 0 := by
  constructor
  · simpa only [powerAt,pow_zero,one_mul,value_at,term0,mul_one] using
      e 0 (by decide)
  have k := e 1 (by decide)
  simp only [value_at,term1] at k
  rw [powerAt,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) k
  intro x _
  ring

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

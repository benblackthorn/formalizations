module

public import Cyc22DigitsLabelCentralFlatQuadSevenLink

import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {sig : F → ℂ} {P Q : F → Row ℂ} {R H : Keys} {w : Row ℂ}
  {r s h k : F}

/-- Alternation removes the need to identify a preferred basis for
the two-dimensional quotient. Both copies are ordered by the very
same pair of potential extra keys. -/
theorem Link.pair (hp : Link sig P Q R H w) (hr : r ∈ R) (hs : s ∈ R)
    (hh : H = {h,k}) :
    (∑ x, ∑ t, (sig x * sig t) *
      (blade (P r) (P s) (P x) (P t) * blade (Q h) (Q k) (Q x) (Q t))) = 0 := by
  obtain ⟨z,hz⟩ := hp.active
  let p (x t : F) := blade (P r) (P s) (P x) (P t)
  let d (x t : F) := blade (Q h) (Q k) (Q x) (Q t)
  let b (x : F) := sig x * read w (P x)
  have side₁ : (∑ x, ∑ t, (sig x * p x z) * (b t * d x t)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [← Finset.mul_sum,show (∑ t, b t * d x t) = 0 from hp.kill_right hh x,mul_zero]
  have side₂ : (∑ x, ∑ t, (sig t * p z t) * (b x * d x t)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Finset.mul_sum,show (∑ x, b x * d x t) = 0 from hp.kill_left hh t,mul_zero]
  apply mul_left_cancel₀ hz
  rw [mul_zero]
  calc
    _ = (∑ x, ∑ t, (sig x * p x z) * (b t * d x t)) +
        (∑ x, ∑ t, (sig t * p z t) * (b x * d x t)) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have ht := two_pivot hp.nonzero (hp.doubles r hr) (hp.doubles s hs) hz (P x) (P t)
      change read w (P z) * (sig x * sig t * (p x t * d x t)) = _
      change read w (P z) * p x t = read w (P t) * p x z + read w (P x) * p z t at ht
      dsimp only [b]
      linear_combination (sig x * sig t * d x t) * ht
    _ = 0 := by rw [side₁,side₂,add_zero]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

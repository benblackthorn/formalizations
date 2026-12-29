module

public import Cyc22PaleyTripleGap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem gap_power_sum (S : Keys) (h k r : F) (j : ℕ) :
    (∑ i ∈ S, gapKernel h k r i * i^j) =
    unsignedPower S (j+3) - (h+k+r)*unsignedPower S (j+2) +
      (h*k+h*r+k*r)*unsignedPower S (j+1) - h*k*r*unsignedPower S j := by
  simp only [unsignedPower,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gapKernel,pow_add]
  ring

private theorem six_powers : ∀ j : Fin 6, unsignedPower Finset.univ j.val = 0 := by
  decide

private theorem gap_total {j : ℕ} (hj : j ≤ 2) (h k r : F) :
    (∑ i : F, gapKernel h k r i * i^j) = 0 := by
  have hh (m : ℕ) (hm : m < 6) : unsignedPower Finset.univ m = 0 := six_powers ⟨m,hm⟩
  rw [gap_power_sum,hh (j+3) (by omega),hh (j+2) (by omega),
    hh (j+1) (by omega),hh j (by omega)]
  ring

variable {P N : Keys} {h k r : F}

theorem half_moments (g : TripleGap P N h k r) (s : TripleMoments P N h k r)
    (j : ℕ) (hj : j ≤ 2) : (∑ i ∈ P, gapKernel h k r i * i^j) = 0 := by
  have he : (∑ i ∈ P ∪ N, gapKernel h k r i * i^j) = 0 := by
    rw [← gap_total hj h k r]
    exact Finset.sum_subset (Finset.subset_univ _)
      fun i _ hi => by rw [g.gone hi,zero_mul]
  have hf := s j hj
  rw [signSum,sub_eq_zero] at hf
  rw [Finset.sum_union g.apart,← hf,← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by decide : (2 : F) ≠ 0)

theorem gap_quadratic (g : TripleGap P N h k r) (s : TripleMoments P N h k r)
    (u v : F) : (∑ i ∈ P, gapKernel h k r i * (i-u)*(i-v)) = 0 := by
  have hh (i : F) : gapKernel h k r i * (i-u)*(i-v) =
      gapKernel h k r i * i^2 - (u+v)*(gapKernel h k r i * i^1) +
        (u*v)*(gapKernel h k r i * i^0) := by ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [half_moments g s 2 (by decide),half_moments g s 1 (by decide),
    half_moments g s 0 (by decide)]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

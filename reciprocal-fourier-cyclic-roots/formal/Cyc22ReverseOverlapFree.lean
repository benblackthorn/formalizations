module

public import Cyc22ReverseOverlapLive

/-! The four actual free coefficients reconstruct the positive signal by negative exponent. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- All frequencies are indexed, with the majority zeros retained for the diagonal term. -/
@[expose] noncomputable def amplitudes (q : C22ProjectiveRoot) (P : Signal) : Signal :=
  fun e => ft q P e / 11

variable {q : C22ProjectiveRoot} {C : Keys} {P : Signal}

theorem free_only (z : Zeros C (ft q P)) : Zeros C (amplitudes q P) := by
  intro e he
  rw [amplitudes, z e he, zero_div]

theorem inverse_free (z : Zeros C (ft q P)) (x : F) :
    P x = ∑ e ∈ Cᶜ, amplitudes q P e * phase q (-(x * e)) := by
  have all : (∑ e ∈ Cᶜ, amplitudes q P e * phase q (-(x * e))) =
      ∑ e : F, amplitudes q P e * phase q (-(x * e)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ n
    have eC : e ∈ C := by
      by_contra ne
      exact n (Finset.mem_compl.mpr ne)
    rw [free_only z e eC, zero_mul]
  have nz : (11 : ℂ) ≠ 0 := by norm_num
  rw [all]
  apply mul_left_cancel₀ nz
  rw [← inverse_left q P x, dual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Twelve.Eight.signal_link, amplitudes, ← mul_assoc, mul_comm (11 : ℂ),
    div_mul_cancel₀ _ nz]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

module

public import Cyc22SixSingleGap

/-! Projection and recovery of the genuine complex row coefficients. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M : Finset F} {y t r : F} (C : F → ℂ)

theorem signal_sum :
    (∑ w : F, signal q M y C w * capWave q (w*t)) =
      ∑ r ∈ M, C r * (∑ w : F, capWave q (w*(r-y+t))) := by
  have he (w r : F) : capWave q (w*(r-y)) * capWave q (w*t) =
      capWave q (w*(r-y+t)) := by rw [← capWave_add, mul_add]
  simp only [signal, Finset.sum_mul, mul_assoc, he, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem signal_recover (hr : r ∈ M) (h : ∀ w, signal q M y C w = 0) :
    C r = 0 := by
  have hh := signal_sum q (M := M) (y := y) (t := y-r) C
  simp only [h, zero_mul, Finset.sum_const_zero] at hh
  rw [Finset.sum_eq_single_of_mem r hr] at hh
  · rw [show r-y+(y-r) = 0 by ring, full_diagonal] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (by norm_num)
  intro s _ hs
  rw [show s-y+(y-r) = s-r by ring, capWave_sum q (sub_ne_zero.mpr hs), mul_zero]

theorem signal_misses (ht : ∀ r ∈ M, r-y+t ≠ 0) :
    (∑ w : F, signal q M y C w * capWave q (w*t)) = 0 := by
  rw [signal_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [capWave_sum q (ht r hr), mul_zero]

/-- The change of basis is on the shared row. The unshared minority
coefficient b still multiplies the signed row. -/
@[expose] noncomputable def mix (q : C22ProjectiveRoot) (M D : Finset F)
    (y k : F) (C : F → ℂ) (b : ℂ) (w : F) : ℂ :=
  signal q M y C w + b * (1 - 2 * digit D w) * capWave q (w*k)

/-- A genuine (unscaled) linear dependence: nonzero in the new basis. -/
@[expose] def SignedChild (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (C : F → ℂ) (a b : ℂ) : Prop :=
  (∀ w, w ≠ 0 → w ≠ l → a * digit D w = mix q M D y k C b w) ∧
    ¬ (a = 0 ∧ b = 0 ∧ ∀ r ∈ M, C r = 0)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end

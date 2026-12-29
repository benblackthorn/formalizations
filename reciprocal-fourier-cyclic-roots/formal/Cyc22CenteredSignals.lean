module

public import Cyc22CenteredInversion

/-! Two nontrivial physical channels, with no division by a sine. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Seed

/-- The signed inverse combination. All coefficients are in the original character. -/
@[expose] noncomputable def seedA (w : F → ℂ) : Signal :=
  sine w 2 • (weight w 2 • beam w 2 + weight w 5 • beam w 5 -
    weight w 3 • beam w 3 - weight w 4 • beam w 4) - tone w 2 • beam w 1

/-- Scaled second difference of pulses at minus one, zero and one. -/
@[expose] noncomputable def seedB (w : F → ℂ) : Signal :=
  ((11 : ℂ) * sine w 2) • (spike 1 + spike (-1) - (2 : ℂ) • spike 0)

theorem first_apply (w : F → ℂ) (x : F) :
    seedA w x = sine w 2 * tone w x - tone w 2 * sine w x := by
  simp only [seedA, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    beam, mul_one, tone]

theorem first_odd (w : F → ℂ) (x : F) : seedA w (-x) = -seedA w x := by
  rw [first_apply, first_apply w x, tone_neg, sine_neg]
  ring

theorem first_zero (w : F → ℂ) : seedA w 0 = 0 := by
  simp only [first_apply, tone, zero_mul, sine, neg_zero, sub_self, mul_zero, add_zero]

theorem first_two (w : F → ℂ) : seedA w 2 = 0 := by
  rw [first_apply, mul_comm, sub_self]

theorem first_three (q : C22ProjectiveRoot) : seedA (capWave q) 3 = 0 := by
  rw [first_apply, ← cross _ (capWave_add q), mul_comm, sub_self]

theorem second_one (q : C22ProjectiveRoot) : seedB (capWave q) 1 ≠ 0 := by
  simp only [seedB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, spike,
    ite_true, ite_eq_right (show (1 : F) ≠ -1 by decide),
      ite_eq_right (show (1 : F) ≠ 0 by decide),
    add_zero, mul_zero, sub_zero, mul_one]
  exact mul_ne_zero (by norm_num) (sine_two_ne q)

/-- The minus member of a signed frequency pair has positive Fourier coefficient. -/
@[expose] noncomputable def mark (a y : F) : ℂ := spike (-a) y - spike a y

theorem mark_odd (a y : F) : mark a (-y) = -mark a y := by
  simp only [mark, spike, neg_eq_iff_eq_neg, neg_sub, neg_neg]

theorem first_transform (q : C22ProjectiveRoot) (y : F) :
    ft q (seedA (capWave q)) y =
      11 * (sine (capWave q) 2 *
        (weight (capWave q) 2 * mark 2 y + weight (capWave q) 5 * mark 5 y -
         weight (capWave q) 3 * mark 3 y - weight (capWave q) 4 * mark 4 y) -
        tone (capWave q) 2 * mark 1 y) := by
  simp only [seedA, fourier_scale, fourier_add, fourier_sub, fourier_beam, mark]
  ring

theorem second_transform (q : C22ProjectiveRoot) (y : F) :
    ft q (seedB (capWave q)) y = 11 * sine (capWave q) 2 * weight (capWave q) y := by
  simp only [seedB, fourier_scale, fourier_add, fourier_sub, fourier_spike,
    mul_one, mul_neg, mul_zero, capWave_zero, weight, cosine]

theorem transformed_odd (q : C22ProjectiveRoot) (y : F) :
    ft q (seedA (capWave q)) (-y) = -ft q (seedA (capWave q)) y := by
  simp only [first_transform, mark_odd]
  ring

theorem plus_zero (q : C22ProjectiveRoot) (y : F)
    (hy : y = 0 ∨ y = 2 ∨ y = 5 ∨ y = -3 ∨ y = -4) :
    ft q (seedA (capWave q) + seedB (capWave q)) y = 0 := by
  rw [fourier_add, first_transform, second_transform]
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · simp (disch := decide) only [mark, spike, ite_eq_right, weight, cosine, neg_zero, capWave_zero]
    ring
  all_goals
    simp (disch := decide) only [mark, spike, ite_eq_left, ite_eq_right, weight_neg]
    ring

theorem minus_zero (q : C22ProjectiveRoot) (y : F)
    (hy : -y = 0 ∨ -y = 2 ∨ -y = 5 ∨ -y = -3 ∨ -y = -4) :
    ft q (seedA (capWave q) - seedB (capWave q)) y = 0 := by
  have h := plus_zero q (-y) hy
  rw [fourier_add, transformed_odd, second_transform, weight_neg] at h
  rw [fourier_sub, second_transform]
  calc
    _ = -(-ft q (seedA (capWave q)) y +
        11 * sine (capWave q) 2 * weight (capWave q) y) := by ring
    _ = 0 := by rw [h, neg_zero]

end Seed
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

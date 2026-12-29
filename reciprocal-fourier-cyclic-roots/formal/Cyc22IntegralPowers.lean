module

public import Cyc22IntegralGauge

/-! Weight diagonals in the large and small masks, read without a formal recurrence hypothesis. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Array of field coefficients indexed by level and power. -/
abbrev Digits := ℕ → ℕ → F

variable {U : Keys}

/-- Coefficient array obtained from the polynomials at each level. -/
@[expose] noncomputable def digits (u : IntegralDual U) (a : Weights) : Digits :=
  fun j k => (face u a j).coeff k

/-- Earlier factorially weighted digit used in the recurrence. -/
@[expose] def prior (f : Digits) (j n r : ℕ) : F :=
  if r < n ∧ r ≤ j then ((n - r).factorial : F) * f (j - r) (n - r - 1) else 0

theorem power_prior (u : IntegralDual U) (a : Weights) (ha : a 0 = 0)
    (hu : 0 < U.card) {n j : ℕ} (hn : n < U.card + j) (ht : n ≤ 10) (hj : j ≤ 4)
    (r : ℕ) :
    power u a (n + 10 - j) (n - r) = prior (digits u a) j n r := by
  rw [prior]
  by_cases hr : n ≤ r
  · rw [ite_eq_right (by omega : ¬ (r < n ∧ r ≤ j)), show n - r = 0 by omega,
      power_low u a _ hu, dial, ha]
    simp
  by_cases e : r ≤ j
  · rw [ite_eq_left (show r < n ∧ r ≤ j from ⟨by omega, e⟩), digits, face_coeff,
      ite_eq_left (by omega : n - r - 1 < 10),
      show n - r - 1 + 1 = n - r by omega, pick,
      show n - r + 10 - (j - r) = n + 10 - j by omega, ← mul_div_assoc]
    exact (eq_div_iff (factorial_live (by omega : n - r < 11))).mpr (mul_comm _ _)
  · rw [ite_eq_right (by omega : ¬ (r < n ∧ r ≤ j)),
      power_low u a _ (by omega : n - r < U.card), dial,
      ite_eq_right (by omega : ¬ n + 10 - j ≤ n - r + 10)]

theorem small_power (u : IntegralDual U) (a : Weights) (L E J : F)
    (he : ∀ x ∈ U, x ^ 3 = L * x ^ 2 - E * x + J)
    (h k : ℕ) : power u a h (k + 3) = L * power u a h (k + 2) -
      E * power u a h (k + 1) + J * power u a h k := by
  simp only [power_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [pow_add x k 3, he x hx]
  ring

theorem large_power (u : IntegralDual U) (a : Weights) (H u₂ v w A B : F)
    (he : ∀ x ∈ U, x ^ 6 = H * x ^ 5 - u₂ * x ^ 4 + v * x ^ 3 -
      w * x ^ 2 + A * x - B) (h k : ℕ) :
    power u a h (k + 6) = H * power u a h (k + 5) - u₂ * power u a h (k + 4) +
      v * power u a h (k + 3) - w * power u a h (k + 2) +
      A * power u a h (k + 1) - B * power u a h k := by
  simp only [power_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [pow_add x k 6, he x hx]
  ring

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

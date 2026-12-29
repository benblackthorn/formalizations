module

public import Cyc22IntegralLeading
public import Mathlib.Algebra.Polynomial.Derivative

/-! An exponential parameter through degree ten, proved by a polynomial differential identity. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

theorem sum_coeff {I : Type} (U : Finset I) (p : I → F[X]) (n : ℕ) :
    (∑ i ∈ U, p i).coeff n = ∑ i ∈ U, (p i).coeff n := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, ih]

/-- Polynomial series of reciprocal factorial coefficients through degree ten. -/
@[expose] noncomputable def series : F[X] :=
  ∑ n ∈ Finset.range 11, C ((n.factorial : F)⁻¹) * X ^ n

theorem series_coeff {j : ℕ} (hj : j < 11) : series.coeff j = (j.factorial : F)⁻¹ := by
  rw [series, sum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro i _ hi
    simp [coeff_C_mul, coeff_X_pow, Ne.symm hi]

theorem series_unit : series.coeff 0 = 1 := by
  rw [series_coeff (by decide), Nat.factorial_zero, Nat.cast_one, inv_one]

theorem differential (P : F[X]) (n : ℕ) :
    (derivative P).coeff n = ((n : F) + 1) * P.coeff (n + 1) := by
  simp only [coeff_derivative, mul_comm]

theorem diff_high : (X : F[X]) ^ 10 ∣ derivative series - series := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub, differential, series_coeff (by omega : n + 1 < 11),
    series_coeff (by omega : n < 11), sub_eq_zero]
  apply mul_right_cancel₀ (factorial_live (by omega : n + 1 < 11))
  rw [mul_assoc, inv_mul_cancel₀ (factorial_live (by omega : n + 1 < 11)), mul_one]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_left_comm,
    inv_mul_cancel₀ (factorial_live (by omega : n < 11)), mul_one]

theorem power_diff (m : ℕ) :
    (X : F[X]) ^ 10 ∣ derivative (series ^ m) - C (m : F) * series ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : derivative (series ^ (m + 1)) - C ((m + 1 : ℕ) : F) * series ^ (m + 1) =
        (derivative (series ^ m) - C (m : F) * series ^ m) * series +
          series ^ m * (derivative series - series) := by
      rw [pow_succ, derivative_mul, Nat.cast_succ, map_add, map_one]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right diff_high _)

theorem factorial_power (m n : ℕ) (hn : n < 11) :
    (n.factorial : F) * (series ^ m).coeff n = (m : F) ^ n := by
  induction n with
  | zero =>
    have e : (series ^ m).coeff 0 = 1 := by
      change (constantCoeff : F[X] →+* F) (series ^ m) = 1
      have h : (constantCoeff : F[X] →+* F) series = 1 := series_unit
      rw [map_pow, h, one_pow]
    rw [e, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero]
  | succ n ih =>
    have e := X_pow_dvd_iff.mp (power_diff m) n (by omega)
    rw [coeff_sub, differential, coeff_C_mul, sub_eq_zero] at e
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_right_comm, e, pow_succ', mul_assoc, mul_comm ((series ^ m).coeff n),
      ih (by omega)]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

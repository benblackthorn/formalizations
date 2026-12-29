module

public import Mathlib.Algebra.Field.ZMod
public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Derivative

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

/-- A polynomial, not an analytic exponential. Only its coefficients
through degree nine are used in the divided matrix. -/
@[expose] def expNine : F₁₁[X] :=
  ∑ k ∈ Finset.range 10, C ((k.factorial : F₁₁)⁻¹) * X^k

theorem expNine_coeff (k : ℕ) (hk : k < 10) :
    expNine.coeff k = (k.factorial : F₁₁)⁻¹ := by
  rw [expNine,finsetSum_coeff]
  simp [Finset.mem_range,hk]

theorem expNine_origin : X ∣ expNine-1 := by
  rw [X_dvd_iff,coeff_sub,expNine_coeff 0 (by decide)]
  simp

private theorem step_unit (k : ℕ) (hk : k < 9) : (k : F₁₁)+1 ≠ 0 := by
  have all : ∀ i : Fin 9, (i.val : F₁₁)+1 ≠ 0 := by decide
  exact all ⟨k,hk⟩

private theorem expNine_error : X^9 ∣ derivative expNine - expNine := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,coeff_derivative,expNine_coeff (k+1) (Nat.succ_lt_succ hk),
    expNine_coeff k (hk.trans (by decide)),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ (step_unit k hk),mul_one,sub_self]

private theorem power_error (n : ℕ) :
    X^9 ∣ derivative (expNine^n) - C (n : F₁₁) * expNine^n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ,Nat.cast_succ,pow_succ expNine m,← mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right expNine_error _

/-- The derivative of the nth power agrees with n times that power
through degree eight. This determines the ten required coefficients,
including for n ≥ 11; no characteristic-zero lift is used. -/
theorem expNine_power (n k : ℕ) (hk : k < 10) :
    (expNine^n).coeff k = (n : F₁₁)^k * (k.factorial : F₁₁)⁻¹ := by
  induction k with
  | zero =>
    change constantCoeff (expNine^n) = _
    rw [_root_.map_pow]
    change expNine.coeff 0 ^ n = _
    rw [expNine_coeff 0 (by decide)]
    simp
  | succ k ih =>
    have h : k < 9 := Nat.lt_of_succ_lt_succ hk
    have rel := X_pow_dvd_iff.mp (power_error n) k h
    rw [coeff_sub,coeff_derivative,coeff_C_mul,sub_eq_zero] at rel
    apply mul_right_cancel₀ (step_unit k h)
    rw [rel,ih (h.trans (by decide)),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      mul_inv_rev,pow_succ]
    simp only [mul_assoc,inv_mul_cancel₀ (step_unit k h),mul_one]
    ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

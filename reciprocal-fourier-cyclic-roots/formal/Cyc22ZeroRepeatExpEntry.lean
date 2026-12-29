module

public import Cyc22ZeroRepeatExpPowers

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Only the factorials 0!, …, 8! are inverted. -/
@[expose] noncomputable def expPoly8 (a : F) : F[X] :=
  ∑ k ∈ Finset.range 9, C (a^k * (k.factorial : F)⁻¹) * X^k

theorem expPoly8_coeff (a : F) (d : ℕ) :
    (expPoly8 a).coeff d = if d < 9 then a^d * (d.factorial : F)⁻¹ else 0 := by
  classical
  rw [expPoly8, finsetSum_coeff]
  split_ifs with hd
  · rw [Finset.sum_eq_single d]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
    · intro hmissing
      exact (hmissing (Finset.mem_range.mpr hd)).elim
  · apply Finset.sum_eq_zero
    intro k hk
    have hne : d ≠ k := fun e => hd (by simpa [e] using Finset.mem_range.mp hk)
    rw [coeff_C_mul_X_pow,ite_eq_right hne]

private theorem factorial_nonzero {d : ℕ} (hd : d < 9) : (d.factorial : F) ≠ 0 := by
  interval_cases d <;> decide

private theorem inverse_factorials {d k : ℕ} (hd : d < 9) (hk : k ≤ d) :
    ((k.factorial : F)⁻¹ * ((d-k).factorial : F)⁻¹) =
      (d.choose k : F) * (d.factorial : F)⁻¹ := by
  have h := congrArg (fun n : ℕ => (n : F)) (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.cast_mul] at h
  have h₁ := factorial_nonzero (lt_of_le_of_lt hk hd)
  have h₂ := factorial_nonzero (lt_of_le_of_lt (Nat.sub_le d k) hd)
  have h₃ := factorial_nonzero hd
  apply mul_right_cancel₀ h₃
  rw [mul_assoc (d.choose k : F), inv_mul_cancel₀ h₃, mul_one, ← h]
  calc
    _ = (d.choose k : F) * ((k.factorial : F)⁻¹ * (k.factorial : F)) *
        (((d-k).factorial : F)⁻¹ * ((d-k).factorial : F)) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ h₁,inv_mul_cancel₀ h₂,mul_one,mul_one]

/-- Binomial convolution in each degree below 9, over the residue field itself. -/
theorem expPoly8_mul_coeff (a b : F) {d : ℕ} (hd : d < 9) :
    (expPoly8 a * expPoly8 b).coeff d = (expPoly8 (a+b)).coeff d := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    expPoly8_coeff, ite_eq_left hd, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [expPoly8_coeff, ite_eq_left (lt_of_le_of_lt hk' hd), expPoly8_coeff,
    ite_eq_left (lt_of_le_of_lt (Nat.sub_le d k) hd)]
  calc
    _ = a^k * b^(d-k) * ((k.factorial : F)⁻¹ * ((d-k).factorial : F)⁻¹) := by ring
    _ = _ := by rw [inverse_factorials hd hk']; ring

private theorem expPoly8_zero : expPoly8 0 = 1 := by
  ext d
  change (expPoly8 0).coeff d = (1 : F[X]).coeff d
  rw [Polynomial.coeff_one]
  cases d with
  | zero => simp [expPoly8_coeff]
  | succ d => by_cases hd : d+1 < 9 <;> simp [expPoly8_coeff, hd]

/-- Powers of the one fixed truncation have the expected exponential
coefficients individually, without any inverse factorial in larger degrees. -/
theorem expPoly8_pow_coeff (n : ℕ) {d : ℕ} (hd : d < 9) :
    ((expPoly8 1)^n).coeff d = (expPoly8 (n : F)).coeff d := by
  induction n generalizing d with
  | zero => simp [expPoly8_zero]
  | succ n ih =>
    calc
      ((expPoly8 1)^(n+1)).coeff d =
          (expPoly8 (n : F) * expPoly8 1).coeff d := by
        rw [pow_succ, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hs := Finset.mem_antidiagonal.mp hij
        have h₁ : ij.1 ≤ d := by omega
        rw [ih (lt_of_le_of_lt h₁ hd)]
      _ = (expPoly8 ((n+1 : ℕ) : F)).coeff d := by
        rw [expPoly8_mul_coeff _ _ hd, Nat.cast_add, Nat.cast_one]

/-- Physical residue labels use the original nonnegative integer product. -/
theorem expPoly8_physical_entry (z l : F) {d : ℕ} (hd : d < 9) :
    ((expPoly8 1)^(z.val*l.val)).coeff d = (expPoly8 (z*l)).coeff d := by
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using
    expPoly8_pow_coeff (z.val*l.val) hd

end RF.CyclicRootRoles.At22.ZeroRepeat

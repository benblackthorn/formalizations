module

public import Cyc22ReverseExpDefect
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
noncomputable section
open Polynomial
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Differentiate first. The exponent-zero case needs no negative exponent. -/
theorem exp_power_defect (m : ℕ) :
    X^5 ∣ derivative (truncExp ^ m) - C (m : F) * truncExp ^ m := by
  cases m with
  | zero => simp
  | succ r =>
    rw [derivative_pow,Nat.succ_sub_one,pow_succ truncExp r,
      ← mul_assoc (C ((r.succ : ℕ) : F)) (truncExp ^ r) truncExp,← mul_sub]
    exact dvd_mul_of_dvd_right exp_defect _

theorem exp_coeff_step (a : F) (n : ℕ) (hn : n < 5) :
    (truncExp ^ a.val).coeff (n+1) * ((n : F)+1) = a * (truncExp ^ a.val).coeff n := by
  have h := X_pow_dvd_iff.mp (exp_power_defect a.val) n hn
  rw [coeff_sub,coeff_derivative,coeff_C_mul,ZMod.natCast_zmod_val] at h
  exact sub_eq_zero.mp h

theorem coeff_pow (a : F) {n : ℕ} (hn : n ≤ 5) :
    (truncExp ^ a.val).coeff n = a ^ n / (n.factorial : F) := by
  induction n with
  | zero =>
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,trunc_coeff 0 (by omega)]
    simp
  | succ n ih =>
    have hl : n < 5 := hn
    apply mul_right_cancel₀ (small_succ_ne n hl)
    rw [exp_coeff_step a n hl,ih (Nat.le_of_lt hl),pow_succ a n,div_eq_mul_inv,
      div_eq_mul_inv,mul_assoc (a ^ n * a),inv_factorial n hl]
    ring

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

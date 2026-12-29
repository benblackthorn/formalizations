module

public import Cyc22ReverseOverlapMoments
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
noncomputable section
open Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The degree-five truncation, in the same field of characteristic eleven. -/
def truncExp : Polynomial F :=
  ∑ j ∈ Finset.range 6, C ((j.factorial : F)⁻¹) * X^j

theorem trunc_coeff (n : ℕ) (hn : n ≤ 5) :
    truncExp.coeff n = (n.factorial : F)⁻¹ := by
  have hm : n ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  rw [truncExp,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp [hm]

theorem x_dvd : X ∣ truncExp - 1 := by
  rw [X_dvd_iff,coeff_sub,trunc_coeff 0 (by omega),coeff_one]
  simp

theorem small_succ_ne (n : ℕ) (hn : n < 5) : (n : F) + 1 ≠ 0 := by
  rw [← Nat.cast_succ]
  change ((n+1 : ℕ) : ZMod 11) ≠ 0
  intro hz
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (by omega) hdiv

theorem inv_factorial (n : ℕ) (hn : n < 5) :
    ((n+1).factorial : F)⁻¹ * ((n : F)+1) = (n.factorial : F)⁻¹ := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv,mul_right_comm,
    inv_mul_cancel₀ (small_succ_ne n hn),one_mul]

theorem exp_defect : X^5 ∣ derivative truncExp - truncExp := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub,coeff_derivative,trunc_coeff (n+1) (by omega),trunc_coeff n (by omega),
    inv_factorial n hn,sub_self]

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

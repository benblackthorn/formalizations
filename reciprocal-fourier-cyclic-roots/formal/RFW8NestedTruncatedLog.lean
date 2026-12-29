module

public import RFW8NestedVandermondeJet
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

/-- The ten logarithm coefficients in F11, all literal scalar units.
The odd-prime denominators are below 11. -/
@[expose] noncomputable def truncatedLog : K[X] :=
  X + C 5*X^2+C 4*X^3+C 8*X^4+C 9*X^5+
    C 9*X^6+C 8*X^7+C 4*X^8+C 5*X^9+X^10

theorem truncated_log_grade : (X : K[X]) ∣ truncatedLog := by
  refine ⟨1+C 5*X+C 4*X^2+C 8*X^3+C 9*X^4+
    C 9*X^5+C 8*X^6+C 4*X^7+C 5*X^8+X^9,?_⟩
  unfold truncatedLog
  ring

theorem truncated_log_coeff_zero : truncatedLog.coeff 0 = 0 := by
  simp [truncatedLog]

theorem truncated_log_coeff_one : truncatedLog.coeff 1 = 1 := by
  simp [truncatedLog]

/-- Exponential series through degree ten evaluated at a scaled truncated logarithm. -/
@[expose] noncomputable def expApprox (x : K) : K[X] :=
  ∑ k ∈ Finset.range 11, C (invFact k*x^k)*truncatedLog^k

/-- Scalar coefficient rows for powers zero through ten of the logarithm.
The convolution below verifies each row from its predecessor. -/
private def low : ℕ → ℕ → K
  | 0, j => (![1,0,0,0,0,0,0,0,0,0,0] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 1, j => (![0,1,5,4,8,9,9,8,4,5,1] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 2, j => (![0,0,1,10,0,1,4,7,0,7,9] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 3, j => (![0,0,0,1,4,10,5,10,9,3,6] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 4, j => (![0,0,0,0,1,9,1,2,6,6,9] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 5, j => (![0,0,0,0,0,1,3,6,7,2,10] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 6, j => (![0,0,0,0,0,0,1,8,3,2,6] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 7, j => (![0,0,0,0,0,0,0,1,2,3,2] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 8, j => (![0,0,0,0,0,0,0,0,1,7,6] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 9, j => (![0,0,0,0,0,0,0,0,0,1,1] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | 10, j => (![0,0,0,0,0,0,0,0,0,0,1] : Fin 11 → K) ⟨j%11, Nat.mod_lt _ (by decide)⟩
  | _, _ => 0

private theorem log_row (i : ℕ) (hi : i < 11) : truncatedLog.coeff i = low 1 i := by
  have h (r : Fin 11) : truncatedLog.coeff r.val = low 1 r.val := by
    fin_cases r <;>
      simp only [truncatedLog, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] <;> decide +kernel
  exact h ⟨i,hi⟩

private theorem low_step (k : Fin 10) (r : Fin 11) :
    (∑ i ∈ Finset.range (r.val + 1), low k.val i * low 1 (r.val-i)) = low (k.val+1) r.val := by
  fin_cases k <;> revert r <;> decide +kernel

private theorem low_power (k : ℕ) (hk : k < 11) (r : ℕ) (hr : r < 11) :
    (truncatedLog^k).coeff r = low k r := by
  induction k generalizing r with
  | zero =>
    have h (j : Fin 11) : ((1 : K[X]).coeff j.val) = low 0 j.val := by
      rw [coeff_one]
      revert j
      decide +kernel
    rw [pow_zero]
    exact h ⟨r,hr⟩
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Eq.trans (Finset.sum_congr rfl ?_) (low_step ⟨k,Nat.lt_of_succ_lt_succ hk⟩ ⟨r,hr⟩)
    intro i hi
    have hil := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr
    exact congrArg₂ (· * ·) (ih (Nat.lt_of_succ_lt hk) i hil)
      (log_row _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr))

private theorem low_read (u r : Fin 11) :
    (u.val.choose r.val : K) =
      ∑ k ∈ Finset.range 11, invFact k*(u.val : K)^k * low k r.val := by
  fin_cases u <;> revert r <;> decide +kernel

/-- Eleven scalar exponent residues and eleven low coefficients:
ordinary truncated binomial/logarithm identity, no matrix is tested. -/
theorem small_binomial_log_read (u r : Fin 11) :
    ((1+X : K[X])^u.val).coeff r.val = (expApprox (u.val : K)).coeff r.val := by
  rw [coeff_one_add_X_pow, low_read, expApprox, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_C_mul, low_power k (Finset.mem_range.mp hk) _ r.isLt]

private theorem eleven_binomial :
    (1+X : K[X])^11 = 1+X^11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [add_pow_char (1 : K[X]) X 11, one_pow]

private theorem shifted_high_power (n : ℕ) :
    (X : K[X])^11 ∣ (1+X^11)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 + X^11 : K[X]) n]
    have e : (1+X^11 : K[X])^n*(1+X^11)-1 =
        ((1+X^11)^n-1)+(1+X^11)^n*X^11 := by ring
    rw [e]
    exact dvd_add ih (dvd_mul_left _ _)

/-- For every actual natural exponent, binomial and truncated exponential
agree modulo X^11. This reduces only the scalar exponent modulo eleven. -/
theorem binomial_log_mod11 (n : ℕ) :
    (X : K[X])^11 ∣ (1+X)^n-expApprox (n : K) := by
  let r : Fin 11 := ⟨n%11,Nat.mod_lt _ (by decide)⟩
  have read : (n : K) = (r.val : K) := by
    rw [← ZMod.natCast_zmod_val (n : K),ZMod.val_natCast]
  have e : (1+X : K[X])^n =
      (1+X)^r.val*(1+X^11)^(n/11) := by
    rw [← eleven_binomial,← pow_mul,← pow_add]
    exact congrArg (fun k : ℕ => (1+X : K[X])^k) (Nat.mod_add_div n 11).symm
  have small : (X : K[X])^11 ∣ (1+X)^r.val-expApprox (r.val : K) := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub,small_binomial_log_read r ⟨k,hk⟩,sub_self]
  rw [read,e]
  have split : (1+X : K[X])^r.val*(1+X^11)^(n/11)-expApprox (r.val : K) =
      (1+X)^r.val*((1+X^11)^(n/11)-1)+
        ((1+X)^r.val-expApprox (r.val : K)) := by ring
  rw [split]
  exact dvd_add (dvd_mul_of_dvd_right (shifted_high_power (n/11)) _) small

end RF.Central11.W8Nested

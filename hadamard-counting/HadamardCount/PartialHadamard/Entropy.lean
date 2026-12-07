/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.PartialHadamard.PartialHadamardBasic
import HadamardCount.PartialHadamard.Classes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized entropy of partial Hadamard matrices

Bounds on the normalized entropy `log₂ max(1, N) / (tn)` of a count `N` of `t × n`
matrices and on its values for `H(t, n)` and `H_eq(t, n)`. The lower bound of
Theorem 4.4(2) bounds the normalized entropy of `H(t, n)` from below, and the order
`2^(t+n) t! n!` of the group of signed permutations bounds what is lost from `H(t, n)` to
`H_eq(t, n)`.
-/

public section

namespace HadamardCount.PartialHadamard

theorem normalizedEntropy_nonneg (count t n : ℕ) : 0 ≤ normalizedEntropy count t n := by
  unfold normalizedEntropy Real.logb
  have h : (1 : ℝ) ≤ (((max 1 count) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 count
  exact div_nonneg (div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num)))
    (by positivity)

theorem normalizedEntropy_mono {count₁ count₂ t n : ℕ} (h : count₁ ≤ count₂) :
    normalizedEntropy count₁ t n ≤ normalizedEntropy count₂ t n := by
  unfold normalizedEntropy
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : (0 : ℝ) < (((max 1 count₁) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 0 < (1 : ℕ) by decide) (le_max_left 1 count₁)
  have hle : (↑(max 1 count₁) : ℝ) ≤ (↑(max 1 count₂) : ℝ) := by
    exact_mod_cast max_le_max (le_refl (1 : ℕ)) h
  unfold Real.logb
  exact div_le_div_of_nonneg_right (Real.log_le_log hp hle) (Real.log_nonneg (by norm_num))

theorem partialHadamardEntropy_le_one {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    partialHadamardEntropy t n ≤ 1 := by
  have hpow : 1 ≤ 2^(t * n) := by
    have hh : 0 < (2 : ℕ)^(t*n) := by positivity
    omega
  have h := normalizedEntropy_mono (t := t) (n := n) (partialHadamardCount_le_two_pow t n)
  change partialHadamardEntropy t n ≤ _ at h
  refine h.trans_eq ?_
  unfold normalizedEntropy
  rw [max_eq_right hpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1), Nat.cast_mul]
  exact div_self (by positivity)

theorem partialHadamardClassEntropy_le {t n : ℕ} :
    partialHadamardClassEntropy t n ≤ partialHadamardEntropy t n :=
  normalizedEntropy_mono (partialHadamardClassCount_le t n)

theorem partialHadamardCount_pos_of_lower {t n : ℕ} (C : ℝ)
    (h : (2 : ℝ)^((t : ℝ) * (n : ℝ) -
      ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
      C * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤ (partialHadamardCount t n : ℝ)) :
    0 < partialHadamardCount t n := by
  have hp : (0 : ℝ) < (partialHadamardCount t n : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num) _).trans_le h
  exact_mod_cast hp

/-- The lower bound of Theorem 4.4(2) bounds the normalized entropy of `H(t, n)` below by
`1 - (t log n / n) / (4 log 2) - C(1/n + t²/n²)`, since `log(πn/8) ≤ log n` and
`t(t - 1) ≤ t²`. -/
theorem partialHadamardEntropy_lower {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (C : ℝ) (h : (2 : ℝ)^((t : ℝ) * (n : ℝ) -
      ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
      C * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤ (partialHadamardCount t n : ℝ)) :
    1 - heightRate t n / (4 * Real.log 2) -
      C * (1 / (n : ℝ) + ((t : ℝ) / (n : ℝ))^2) ≤ partialHadamardEntropy t n := by
  have hcount := partialHadamardCount_pos_of_lower C h
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < t := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he₀ : (0 : ℝ) < (t : ℝ) * n := mul_pos ht0 hn0
  have hm := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hm
  have hm' := (le_div_iff₀ hl2).2 hm
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'
  have hπn : Real.pi * (n : ℝ) / 8 ≤ n := by
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hn0.le
    linarith
  have hln := Real.log_le_log (by positivity : 0 < Real.pi * (n : ℝ) / 8) hπn
  have hL := div_le_div_of_nonneg_right hln hl2.le
  have h2 : 0 ≤ (t : ℝ) * ((t : ℝ) - 1) / 4 := by positivity
  have h3 : (t : ℝ) * ((t : ℝ) - 1) / 4 ≤ (t : ℝ)^2 / 4 := by
    nlinarith
  have h4 := (mul_le_mul_of_nonneg_left hL h2).trans
    (mul_le_mul_of_nonneg_right h3 (div_nonneg hlog0 hl2.le))
  unfold partialHadamardEntropy normalizedEntropy
  rw [max_eq_right (by omega : 1 ≤ partialHadamardCount t n)]
  apply (le_div_iff₀ he₀).2
  unfold heightRate
  calc
    (1 - (t : ℝ) * Real.log (n : ℝ) / (n : ℝ) / (4 * Real.log 2) -
        C * (1 / (n : ℝ) + ((t : ℝ) / (n : ℝ))^2)) * ((t : ℝ) * (n : ℝ)) =
        (t : ℝ) * (n : ℝ) - ((t : ℝ)^2 / 4) * (Real.log (n : ℝ) / Real.log 2) -
          C * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ)) := by field_simp
    _ ≤ (t : ℝ) * (n : ℝ) -
        ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
        C * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ)) := by
      unfold Real.logb
      linarith
    _ ≤ _ := hm'

private theorem monomial_order_le {t n : ℕ} (hn : 1 ≤ n) (htn : t ≤ n) :
    2^(t+n) * t.factorial * n.factorial ≤ (2*n)^(2*n) := by
  have h1 := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show t+n ≤ 2*n by omega))
    (Nat.factorial_le_pow t)
  have h2 : t^t ≤ n^n :=
    (Nat.pow_le_pow_left htn _).trans (Nat.pow_le_pow_right (by omega : 0 < n) htn)
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(2*n)) h2) (Nat.factorial_le_pow n)
  calc
    _ ≤ 2^(2*n) * t^t * n.factorial := Nat.mul_le_mul_right _ h1
    _ ≤ 2^(2*n) * n^n * n^n := h3
    _ = (2*n)^(2*n) := by rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega

/-- For `1 ≤ t ≤ n` and `n ≥ 2`, the normalized entropy of `H_eq(t, n)` is at least that of
`H(t, n)` minus `4 log n / (t log 2)`, since each class has at most
`2^(t+n) t! n! ≤ (2n)^(2n)` elements. -/
theorem partialHadamardClassEntropy_lower {t n : ℕ} (ht : 1 ≤ t) (hn : 2 ≤ n) (htn : t ≤ n) :
    partialHadamardEntropy t n - 4 * Real.log (n : ℝ) / ((t : ℝ) * Real.log 2) ≤
      partialHadamardClassEntropy t n := by
  let H := partialHadamardCount t n
  let Q := partialHadamardClassCount t n
  let G := (2*n)^(2*n)
  have hle : H ≤ Q * G := (partialHadamardCount_le_group_mul_classes t n).trans
    (Nat.mul_le_mul_left _ (monomial_order_le (by omega) htn))
  have hG : 1 ≤ G := by
    have hG0 : 0 < G := by dsimp [G]; positivity
    omega
  have hh : max 1 H ≤ max 1 Q * G := by
    apply max_le
    · simpa [Nat.mul_comm] using Nat.mul_le_mul hG (le_max_left 1 Q)
    · exact hle.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hcast : (↑(max 1 H) : ℝ) ≤ (↑(max 1 Q) : ℝ) * (G : ℝ) := by exact_mod_cast hh
  have hH0 : (0 : ℝ) < (↑(max 1 H) : ℝ) := by positivity
  have hQ0 : (0 : ℝ) < (↑(max 1 Q) : ℝ) := by positivity
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log hH0 hcast
  rw [Real.log_mul hQ0.ne' hG0.ne'] at hlog
  have hlg : Real.log (G : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
    dsimp [G]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, show (((2 : ℕ) : ℝ)) = 2 by norm_num,
      Real.log_mul (by norm_num) hn0.ne']
    have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hn₂
    nlinarith [mul_le_mul_of_nonneg_left h hn0.le]
  unfold partialHadamardEntropy partialHadamardClassEntropy normalizedEntropy Real.logb
  change Real.log (↑(max 1 H) : ℝ) / Real.log 2 / ((t : ℝ)*(n : ℝ)) -
    4 * Real.log (n : ℝ) / ((t : ℝ) * Real.log 2) ≤
    Real.log (↑(max 1 Q) : ℝ) / Real.log 2 / ((t : ℝ)*(n : ℝ))
  field_simp (disch := positivity)
  nlinarith

end HadamardCount.PartialHadamard

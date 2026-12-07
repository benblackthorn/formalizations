/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Davis's asymptotics in the `t × n` normalization

Davis [Davis 2026, arXiv:2603.30013v1] counts matrices with `4s` columns and writes his
reference count and error term in `s`. His Theorem 1.1 and Corollary 4.1, as properties
of a count `H`, are `DavisExpansion` and `DavisUniform`. This file proves that his
reference count equals `A_{t,n}` of Remark 4.5, and derives the same statements for
`t × n` matrices with `4 ∣ n` (`DavisExpansionInColumns`, `DavisUniformInColumns`).
-/

public section

namespace HadamardCount.PartialHadamard

private theorem chooseTwo_half (t : ℕ) (ht : 1 ≤ t) :
    (t.choose 2 : ℝ) / 2 = (t : ℝ) * ((t : ℝ) - 1) / 4 := by
  have hdiv : 2 ∣ t * (t - 1) := Nat.two_dvd_mul_sub_one t
  have hn : t.choose 2 * 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel hdiv]
  have hnr : (t.choose 2 : ℝ) * 2 = (t : ℝ) * ((t : ℝ) - 1) := by
    exact_mod_cast hn
  linarith

/-- For `t, n ≥ 1`, Davis's reference count equals `A_{t,n}`. -/
theorem davisReferenceCount_eq_partialHadamardApproximation (t n : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    davisReferenceCount t n = partialHadamardApproximation t n := by
  let d : ℕ := t.choose 2
  let a : ℕ := t * n - (t - 1)
  have htn : t ≤ t * n := by
    simpa using Nat.mul_le_mul_left t hn
  have hindex : t * n + 2 * d - t + 1 = a + 2 * d := by
    dsimp [a]
    omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  have hp : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hnpos
  have hp₂ : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ (2 * d) = (16 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    rw [show (((2 * d : ℕ) : ℝ)) = (4 : ℝ) * ((d : ℝ) / 2) by push_cast; ring]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbase : (16 : ℝ) / (2 * Real.pi * (n : ℝ)) = 8 / (Real.pi * (n : ℝ)) := by
    field_simp [hp.ne', hp₂.ne']
    ring
  change (2 : ℝ) ^ (t * n + 2 * d - t + 1) *
      (2 * Real.pi * (n : ℝ)) ^ (-(d : ℝ) / 2) =
    (2 : ℝ) ^ a * (8 / (Real.pi * (n : ℝ))) ^ ((t : ℝ) * ((t : ℝ) - 1) / 4)
  rw [hindex, pow_add, hpow, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hp₂.le, mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hp₂.le,
    hbase, chooseTwo_half t ht]

private theorem davisError_le_sixteen_mul (c : ℝ) (t s : ℕ) (hs : 1 ≤ s) :
    davisError c t s ≤ 16 * davisError c t (4*s) := by
  have hspos : (0 : ℝ) < (s : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hs
  have hf : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) from by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  unfold davisError
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hspos.le, hf, mul_pow]
  norm_num
  have h1 : 0 ≤ (t : ℝ)^2 / s := by positivity
  have h2 : 0 ≤ (t : ℝ)^((5 : ℝ)/2) / (s : ℝ)^((3 : ℝ)/2) := by positivity
  have h3 : 0 ≤ Real.exp (-(c * (t : ℝ)^2)) := (Real.exp_pos _).le
  have e1 : (t : ℝ) ^ 2 / (4 * (s : ℝ)) = ((t : ℝ)^2 / (s : ℝ)) / 4 := by ring
  have e2 : (t : ℝ)^((5 : ℝ)/2) / (8 * (s : ℝ)^((3 : ℝ)/2)) =
      ((t : ℝ)^((5 : ℝ)/2) / (s : ℝ)^((3 : ℝ)/2)) / 8 := by ring
  have e3 : (t : ℝ)^6 / (16 * (s : ℝ)^2) = ((t : ℝ)^6 / (s : ℝ)^2) / 16 := by ring
  rw [e1, e2, e3]
  linarith

/-- Davis's Theorem 1.1 for `H` implies the expansion for `t × n` matrices, with
`C_D = 4K` for his constant `K`, the same `c_D`, and sixteen times his constant `C`. -/
theorem davisExpansionInColumns_of_davisExpansion (H : ℕ → ℕ → ℕ)
    (hDavis : DavisExpansion H) : DavisExpansionInColumns H := by
  obtain ⟨K, c_D, C, t₀, hK, hc, hC, ht₀, h⟩ := hDavis
  refine ⟨4*K, c_D, 16*C, t₀, by positivity, hc, by positivity, ht₀, ?_⟩
  intro t n ht hn hd hsize
  obtain ⟨s, rfl⟩ := hd
  have hs : 1 ≤ s := by omega
  have ht₁ : 1 ≤ t := by omega
  have hdavis : K * (t : ℝ)^3 ≤ (s : ℝ) := by
    push_cast at hsize
    linarith
  have hbound := h t s ht hs hdavis
  rw [davisReferenceCount_eq_partialHadamardApproximation t (4*s) ht₁ hn] at hbound
  have hcor : 2 * (((4 * s : ℕ) : ℝ)) = 8 * (s : ℝ) := by push_cast; ring
  rw [hcor]
  calc
    _ ≤ C * davisError c_D t s := hbound
    _ ≤ C * (16 * davisError c_D t (4*s)) :=
      mul_le_mul_of_nonneg_left (davisError_le_sixteen_mul c_D t s hs) hC.le
    _ = _ := by ring

/-- Davis's Corollary 4.1 for `H` implies the uniform asymptotic for `t × n` matrices, with
four times his constant `K`. -/
theorem davisUniformInColumns_of_davisUniform (H : ℕ → ℕ → ℕ)
    (hDavis : DavisUniform H) : DavisUniformInColumns H := by
  intro ε hε
  obtain ⟨K, hK, hh⟩ := hDavis ε hε
  refine ⟨4*K, by positivity, ?_⟩
  intro t n ht hn hd hsize
  obtain ⟨s, rfl⟩ := hd
  have hs : 1 ≤ s := by omega
  have ht₁ : 1 ≤ t := by omega
  have hdavis : K * (t : ℝ)^3 ≤ (s : ℝ) := by
    push_cast at hsize
    linarith
  simpa only [davisReferenceCount_eq_partialHadamardApproximation t (4 * s) ht₁ hn] using
    hh t s ht hs hdavis

end HadamardCount.PartialHadamard

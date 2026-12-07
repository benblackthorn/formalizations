/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Good matrices

Facts about the objects of Section 4.2 behind Lemmas 4.2 and 4.3 (the net sum `𝓔`, the
phase sum `Ψ_k` and the nets `𝒩_S`, which make a matrix good through conditions (I1) and
(I2)): the net sum and the phase sum are nonnegative, the phase sum is at most `n`, and
`𝓔 = 1` for one row. `logRadiusSq` is the squared radius of Step 2 of the proof of
Lemma 4.3.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The squared radius `1200² k log n / n` of Step 2 of the proof of Lemma 4.3. -/
@[expose]
noncomputable def logRadiusSq (n k : ℕ) : ℝ :=
  (1200 : ℝ)^2 * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ)

theorem squaredNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ squaredNorm v := by
  unfold squaredNorm
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

theorem phaseSum_nonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (θ : Fin k → ℝ) : 0 ≤ phaseSum A θ := by
  exact Finset.sum_nonneg (fun j _ => sq_nonneg (Real.sin (columnPhase A θ j)))

theorem phaseSum_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (θ : Fin k → ℝ) : phaseSum A θ ≤ (n : ℝ) := by
  calc
    phaseSum A θ ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum (fun _ _ => Real.sin_sq_le_one _)
    _ = (n : ℝ) := by simp

theorem netSumWeight_nonneg (n t s : ℕ) : 0 ≤ netSumWeight n t s := by
  unfold netSumWeight
  positivity

theorem netSumAtDepth_nonneg {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : 0 ≤ netSumAtDepth nets A := by
  exact Finset.sum_nonneg (fun S _ => Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (netSumWeight_nonneg n t S.card) (Real.exp_nonneg _)))

theorem netSum_nonneg {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : 0 ≤ netSum nets A := by
  unfold netSum
  split_ifs
  · norm_num
  · exact netSumAtDepth_nonneg nets A

theorem netSum_one {n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin 1) (Fin n) ℤ) : netSum nets A = 1 := by
  simp [netSum]

theorem log_nat_ge_half_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ Real.log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hn0)
  rw [Real.log_inv] at hi
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn']

end HadamardCount.PartialHadamard

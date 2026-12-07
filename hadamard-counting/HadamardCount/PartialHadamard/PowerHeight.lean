/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import HadamardCount.PartialHadamard.PartialHadamardRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 4.4(2) at heights `1 ≤ t ≤ n^(1-δ)`

For fixed `δ > 0`, if `1 ≤ t ≤ n^(1-δ)` holds eventually as `n → ∞`, then
`t log n / n → 0`. If `4 ∣ n` also holds eventually, the normalized entropy of
`H(t, n)` tends to `1`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- Theorem 4.4(2) for `t ≤ n^(1-δ)`: along sequences with `n → ∞`, `4 ∣ n` and
`1 ≤ t ≤ n^(1-δ)` for a fixed `δ > 0`, the normalized entropy of `H(t, n)` tends to `1`. -/
theorem entropy_tendsto_one_of_power_height : EntropyTendstoOneOfPowerHeight := by
  intro n t hn h₄ ht δ hδ hpow
  apply entropy_tendsto_one hn h₄ ht
  have hn' : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlogpow : Tendsto (fun x : ℝ => Real.log x / x^δ) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hU : Tendsto (fun i => Real.log (n i : ℝ) / (n i : ℝ)^δ) atTop (𝓝 0) :=
    hlogpow.comp hn'
  have hL : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [hn.eventually_ge_atTop 2] with i hi
    have hni : (2 : ℝ) ≤ n i := by exact_mod_cast hi
    have hln : 0 ≤ Real.log (n i : ℝ) := Real.log_nonneg (by linarith)
    unfold heightRate
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hln) (Nat.cast_nonneg _)
  · filter_upwards [hn.eventually_ge_atTop 2, hpow] with i hi hti
    have hni : (2 : ℝ) ≤ n i := by exact_mod_cast hi
    have hn₀ : (0 : ℝ) < n i := by linarith
    have hln : 0 ≤ Real.log (n i : ℝ) := Real.log_nonneg (by linarith)
    unfold heightRate
    calc
      _ ≤ (n i : ℝ)^(1-δ) * Real.log (n i : ℝ) / (n i : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hti hln) hn₀.le
      _ = _ := by
        rw [Real.rpow_sub hn₀, Real.rpow_one]
        field_simp [hn₀.ne', (Real.rpow_pos_of_pos hn₀ δ).ne']

end HadamardCount.PartialHadamard

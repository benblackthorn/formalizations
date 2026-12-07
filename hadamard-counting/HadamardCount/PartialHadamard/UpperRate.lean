/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Asymptotics

/-!
# Normalized entropy from an upper bound on `H(t, n)`

A bound `H(t, n) ≤ 2^(C n² / log(n + 2))` gives
`log max(1, H(t, n)) ≤ 2C log 2 · n² / log(3n)`, and a bound of that form makes the
normalized entropy of `H(t, n)` tend to `0` when `t log n / n → ∞`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- If `H(t, n) ≤ 2^(C n² / log(n + 2))` for `1 ≤ t ≤ n`, then
`log max(1, H(t, n)) ≤ 2C log 2 · n² / log(3n)` for `1 ≤ t ≤ n`. -/
theorem log_upper_of_count {C : ℝ} (hC : 0 < C)
    (hcount : ∀ (t n : ℕ), 1 ≤ t → t ≤ n →
      (partialHadamardCount t n : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ)^2 / Real.log ((n : ℝ) + 2))) :
    ∀ (t n : ℕ), 1 ≤ t → t ≤ n →
      Real.log (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) ≤
        (2 * C * Real.log 2) * (n : ℝ)^2 / Real.log (3 * (n : ℝ)) := by
  intro t n ht htn
  have hln2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans ht htn)
  have hlogp : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hlogq : 0 < Real.log (3 * (n : ℝ)) := Real.log_pos (by linarith)
  let E : ℝ := C * (n : ℝ)^2 / Real.log ((n : ℝ) + 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcount' : (partialHadamardCount t n : ℝ) ≤ (2 : ℝ) ^ E :=
    hcount t n ht htn
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ E := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hE
  have hmax : (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by
    simpa only [Nat.cast_max, Nat.cast_one] using max_le hone hcount'
  have hmax_pos : (0 : ℝ) < (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show (0 : ℕ) < 1 by decide) (le_max_left _ _)
  have hlog := Real.log_le_log hmax_pos hmax
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hlogs : Real.log (3 * (n : ℝ)) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    calc
      Real.log (3 * (n : ℝ)) ≤ Real.log (((n : ℝ) + 2)^2) :=
        Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (n : ℝ)])
      _ = 2 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; norm_num
  apply hlog.trans
  dsimp [E]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hlogp hlogq]
  calc
    C * (n : ℝ)^2 * Real.log 2 * Real.log (3 * (n : ℝ)) ≤
        C * (n : ℝ)^2 * Real.log 2 * (2 * Real.log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = 2 * C * Real.log 2 * (n : ℝ)^2 * Real.log ((n : ℝ) + 2) := by ring

/-- If `log max(1, H(t, n)) ≤ C n² / log(3n)` for `1 ≤ t ≤ n`, then the normalized entropy of
`H(t, n)` tends to `0` along sequences with `n → ∞`, `1 ≤ t ≤ n` and `t log n / n → ∞`. -/
theorem entropy_tendsto_zero_of_upper {C : ℝ} (hC : 0 < C)
    (hUpper : ∀ (t n : ℕ), 1 ≤ t → t ≤ n →
      Real.log (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) ≤
        C * (n : ℝ)^2 / Real.log (3 * (n : ℝ)))
    {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hdim : ∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i)
    (hr : Tendsto (fun i => heightRate (t i) (n i)) atTop atTop) :
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 0) := by
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbot : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have htop : Tendsto (fun i => (C / Real.log 2) * (heightRate (t i) (n i))⁻¹) atTop
    (𝓝 0) := by
    simpa using hr.inv_tendsto_atTop.const_mul (C / Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop
  · exact Eventually.of_forall (fun _ => normalizedEntropy_nonneg _ _ _)
  · filter_upwards [hn.eventually_ge_atTop 2, hdim] with i hi hd
    have hn₂ : (2 : ℝ) ≤ n i := by exact_mod_cast hi
    have hn₀ : (0 : ℝ) < n i := by linarith
    have ht₀ : (0 : ℝ) < t i := by exact_mod_cast (show 0 < t i by omega)
    have hln : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
    have hlg := Real.log_le_log hn₀ (show (n i : ℝ) ≤ 3 * (n i : ℝ) by linarith)
    have hU := hUpper (t i) (n i) hd.1 hd.2
    have hU' := hU.trans (div_le_div_of_nonneg_left (by
      positivity : 0 ≤ C * (n i : ℝ)^2) hln hlg)
    unfold partialHadamardEntropy normalizedEntropy Real.logb
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hU' h2.le) (by positivity)).trans
    unfold heightRate
    apply le_of_eq
    field_simp [hn₀.ne', ht₀.ne', hln.ne', h2.ne']

end HadamardCount.PartialHadamard

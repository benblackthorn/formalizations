/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.NearPhase
public import HadamardCount.PartialHadamard.Survival.NetSumGrowth
import HadamardCount.PartialHadamard.Survival.ProcessPointwise

/-!
# Lemma 4.3 from the conclusions of Lemma 4.2

For `n ≥ 10^12` and `t ≤ c_* n / log n`, where `c_*` is `cStar`, the conclusions of
Lemma 4.2 for the row process give the estimates of the three steps of the proof of
Lemma 4.3, and so `P(τ ≤ t) ≤ 1/2`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- Lemma 4.3 from the conclusions of Lemma 4.2: for `n ≥ 10^12` and `t ≤ c_* n / log n`, the row
process stops by height `t` with probability at most `1/2`. -/
theorem stopped_process_survival_of_extension {n t : ℕ}
    (hn : columnThreshold ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (nets : SupportedNets n t) (L : ℕ → ℝ) (ext : ProcessExtensionHypotheses nets L) :
    1 - surviving (rowProcess nets).stopped t ≤ 1 / 2 := by
  have hn3 : 3 ≤ n := by unfold columnThreshold at hn; omega
  have hn2 : 2 ≤ n := by omega
  have hl := log_nat_ge_half_of_two_le hn2
  have ht' := (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).1 ht
  have htt : (t : ℝ) * (1 / 2) ≤ cStar * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t)).trans ht'
  have htn : t ≤ n := by
    have hh : (t : ℝ) ≤ n := by
      norm_num [cStar] at htt
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hh
  apply stopped_process_survival_of_estimates nets L ext _ hn3 htn
  constructor
  · intro k _ p
    exact rowProcess_netSum_step nets L ext k p
  · intro k _ hkt
    exact logRadiusSq_le_one_of_height hn2 hkt ht
  · intro k hk hkt p hv he θ _ hθ
    exact near_phase_of_netSum hn ht hk hkt hv.1 nets he θ hθ.le
  · intro k hk _ θ hθ
    exact rowProcess_pointwise_failure nets L ext (by omega) θ hθ.1

/-- The same bound as a sum: the masses that the row process loses at heights `k ≤ t`, that is,
the probabilities `P(τ = k)`, sum to at most `1/2`. -/
theorem stopped_first_failure_mass_le_half {n t : ℕ}
    (hn : columnThreshold ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (nets : SupportedNets n t) (L : ℕ → ℝ) (ext : ProcessExtensionHypotheses nets L) :
    (∑ k ∈ Finset.range (t+1), lost (rowProcess nets).stopped k) ≤ 1/2 := by
  have h := stopped_process_survival_of_extension hn ht nets L ext
  have hsum := surviving_add_total_loss (rowProcess nets).stopped (rowProcess_valid nets L ext) t
  linarith

end HadamardCount.PartialHadamard

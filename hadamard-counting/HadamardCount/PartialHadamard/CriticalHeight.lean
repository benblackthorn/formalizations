/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Asymptotics

/-!
# Theorem 4.4(2) at the height `⌊cn / log n⌋`

For `0 < c ≤ c_*`, the lower bound of Theorem 4.4(2) at `t = ⌊cn / log n⌋` gives
`log H(t, n) ≥ (c log 2 / 8) n² / log n` for every large `n` with `4 ∣ n`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- Theorem 4.4(2) at `t = ⌊cn / log n⌋`: if the lower bound holds with constants
`c_* < 2 log 2` and `C` (`HasCountLower`), then for `0 < c ≤ c_*`, along `n → ∞` with
`4 ∣ n`, eventually `log H(⌊cn / log n⌋, n) ≥ (c log 2 / 8) n² / log n`. -/
theorem critical_height_log_lower {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (h₄ : ∀ᶠ i in atTop, 4 ∣ n i)
    {cₛ C c : ℝ} (hc : 0 < c) (hcs : c ≤ cₛ) (hstar : cₛ < 2 * Real.log 2)
    (h : HasCountLower cₛ C) :
    ∀ᶠ i in atTop,
      (c * Real.log 2 / 8) * (n i : ℝ)^2 / Real.log (n i : ℝ) ≤
        Real.log (partialHadamardCount
          ⌊c * (n i : ℝ) / Real.log (n i : ℝ)⌋₊ (n i) : ℝ) := by
  let x (i : ℕ) := c * (n i : ℝ) / Real.log (n i : ℝ)
  let t (i : ℕ) := ⌊x i⌋₊
  have hnreal : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlogdiv : Tendsto (fun i => Real.log (n i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hnreal
  have hx₂ : ∀ᶠ i in atTop, (2 : ℝ) ≤ x i := by
    have hh := (tendsto_order.1 hlogdiv).2 (c/2) (by positivity)
    filter_upwards [hh, hn.eventually_ge_atTop 2] with i hi hni
    have hni₂ : (2 : ℝ) ≤ n i := by exact_mod_cast hni
    have hn₀ : (0 : ℝ) < n i := by linarith
    have hl : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
    have hi' := (div_lt_iff₀ hn₀).1 hi
    unfold x
    apply (le_div_iff₀ hl).2
    linarith
  have hfloor : ∀ᶠ i in atTop, x i / 2 ≤ (t i : ℝ) ∧ (t i : ℝ) ≤ x i := by
    filter_upwards [hx₂] with i hi
    exact ⟨by
      have hh := Nat.lt_floor_add_one (x i)
      change x i < (t i : ℝ) + 1 at hh
      linarith, Nat.floor_le (by linarith)⟩
  have ht : ∀ᶠ i in atTop, 1 ≤ t i := by
    filter_upwards [hx₂, hfloor] with i hi hf
    have hh : (1 : ℝ) ≤ t i := by linarith [hf.1]
    exact_mod_cast hh
  have hrate : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c := by
    filter_upwards [hn.eventually_ge_atTop 2, hfloor] with i hi hf
    have hn₂ : (2 : ℝ) ≤ n i := by exact_mod_cast hi
    have hn₀ : (0 : ℝ) < n i := by linarith
    have hlog : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
    unfold x at hf
    exact (div_le_iff₀ hn₀).2 ((le_div_iff₀ hlog).1 hf.2)
  have hfrac := entropy_ge_of_lower hn h₄ ht hcs h hrate
    (show 0 < (1/4 : ℝ) by norm_num)
  filter_upwards [hfrac, hfloor, ht, h₄, hn.eventually_ge_atTop 2] with i hf hfl hti h₄i hni
  have hl₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hni₂ : (2 : ℝ) ≤ n i := by exact_mod_cast hni
  have hn₀ : (0 : ℝ) < n i := by linarith
  have ht₀ : (0 : ℝ) < t i := by exact_mod_cast (show 0 < t i by omega)
  have hlg : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
  have hfrac' : (1/4 : ℝ) ≤ partialHadamardEntropy (t i) (n i) := by
    have hhalf : c / (4 * Real.log 2) ≤ (1/2 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log 2)).2
      linarith
    linarith
  have hheight : (t i : ℝ) ≤ cₛ * (n i : ℝ) / Real.log (n i : ℝ) :=
    hfl.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcs hn₀.le) hlg.le)
  have hcount := partialHadamardCount_pos_of_lower C (h (n i) (t i) h₄i hti hheight)
  unfold partialHadamardEntropy normalizedEntropy Real.logb at hfrac'
  rw [max_eq_right (by omega : 1 ≤ partialHadamardCount (t i) (n i))] at hfrac'
  have hlog := (le_div_iff₀ hl₂).1 ((le_div_iff₀ (mul_pos ht₀ hn₀)).1 hfrac')
  have hfl' := hfl.1
  have hg := mul_le_mul_of_nonneg_right hfl'
    (show 0 ≤ (n i : ℝ) * Real.log 2 / 4 by positivity)
  change (c * Real.log 2 / 8) * (n i : ℝ)^2 / Real.log (n i : ℝ) ≤
    Real.log (partialHadamardCount (t i) (n i) : ℝ)
  calc
    _ = (x i / 2) * ((n i : ℝ) * Real.log 2 / 4) := by dsimp [x]; ring
    _ ≤ (t i : ℝ) * ((n i : ℝ) * Real.log 2 / 4) := hg
    _ ≤ _ := by linarith

end HadamardCount.PartialHadamard

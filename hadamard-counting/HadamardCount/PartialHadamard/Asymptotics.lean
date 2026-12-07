/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Entropy
import Mathlib.Topology.Algebra.Order.Field

/-!
# Normalized entropy from the lower bound of Theorem 4.4(2)

Assume the lower bound of Theorem 4.4(2) with height-range constant `c_*`.
Consider sequences with `n → ∞` and with `4 ∣ n` and `1 ≤ t` eventually.
If `c_* > 0` and `t log n / n → 0`, the normalized entropy of `H(t, n)` tends to `1`.
The normalized entropy of `H_eq(t, n)` also tends to `1` if `t ≤ n` eventually and
`t / log n → ∞`. If `t log n / n ≤ c` eventually and `c ≤ c_*`, then for every
`ε > 0` the normalized entropy of `H(t, n)` is eventually at least
`1 - c / (4 log 2) - ε`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- The lower bound of Theorem 4.4(2) with constants `c` and `C`:
`H(t, n) ≥ 2^(tn - t(t - 1)/4 · log₂(πn/8) - C(t + t³/n))` whenever `4 ∣ n` and
`1 ≤ t ≤ cn / log n`. -/
@[expose]
def HasCountLower (c C : ℝ) : Prop :=
  ∀ n t : ℕ, 4 ∣ n → 1 ≤ t → (t : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) →
    (2 : ℝ)^((t : ℝ) * (n : ℝ) -
      ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
      C * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤ (partialHadamardCount t n : ℝ)

private theorem ratio_le_iff_height_le {t n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    heightRate t n ≤ c ↔ (t : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  unfold heightRate
  rw [div_le_iff₀ hn₀, le_div_iff₀ hlog]

private theorem finite_entropy_eventually {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h₄ : ∀ᶠ i in atTop, 4 ∣ n i) (ht : ∀ᶠ i in atTop, 1 ≤ t i)
    {c C : ℝ} (h : HasCountLower c C)
    (hr : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c) :
    ∀ᶠ i in atTop,
      1 - heightRate (t i) (n i) / (4 * Real.log 2) -
        C * (1 / (n i : ℝ) + ((t i : ℝ) / (n i : ℝ))^2) ≤
        partialHadamardEntropy (t i) (n i) := by
  filter_upwards [hn.eventually_ge_atTop 2, h₄, ht, hr] with i hi h₄i hti hri
  exact partialHadamardEntropy_lower hti (by omega) C
    (h (n i) (t i) h₄i hti ((ratio_le_iff_height_le hi c).1 hri))

private theorem height_ratio_to_zero {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℝ} (hr : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c) :
    Tendsto (fun i => (t i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hl : Tendsto (fun i => Real.log (n i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hc
  have hRate0 : ∀ᶠ i in atTop, (0 : ℝ) ≤ heightRate (t i) (n i) := by
    apply Eventually.of_forall
    intro i
    unfold heightRate
    positivity
  have h := tendsto_bdd_div_atTop_nhds_zero hRate0 hr hl
  apply h.congr'
  filter_upwards [hn.eventually_ge_atTop 2] with i hi
  have hni : (2 : ℝ) ≤ n i := by exact_mod_cast hi
  have hlog : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
  unfold heightRate
  field_simp

private theorem correction_to_zero {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℝ} (hr : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c) (C : ℝ) :
    Tendsto (fun i => C * (1 / (n i : ℝ) + ((t i : ℝ)/(n i : ℝ))^2)) atTop (𝓝 0) := by
  have hc : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ha : Tendsto (fun i => 1 / (n i : ℝ)) atTop (𝓝 0) := by
    have hinv := hc.inv_tendsto_atTop
    change Tendsto (fun i : ℕ => (n i : ℝ)⁻¹) atTop (𝓝 0) at hinv
    simpa only [one_div] using hinv
  have hb := (height_ratio_to_zero hn hr).pow 2
  simpa using (ha.add hb).const_mul C

/-- Theorem 4.4(2), given the lower bound: the normalized entropy of `H(t, n)` tends to `1`
when `t log n / n → 0`. -/
theorem entropy_tendsto_one_of_lower {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h₄ : ∀ᶠ i in atTop, 4 ∣ n i) (ht : ∀ᶠ i in atTop, 1 ≤ t i)
    {c C : ℝ} (hc : 0 < c) (h : HasCountLower c C)
    (hr : Tendsto (fun i => heightRate (t i) (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 1) := by
  have hr' : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c :=
    ((tendsto_order.1 hr).2 c hc).mono (fun _ hi => hi.le)
  have hfinite := finite_entropy_eventually hn h₄ ht h hr'
  have hcorr := correction_to_zero hn hr' C
  have hRate : Tendsto (fun i => heightRate (t i) (n i) / (4 * Real.log 2)) atTop (𝓝 0) := by
    simpa using hr.div_const (4 * Real.log 2)
  have hbot : Tendsto (fun i =>
      1 - heightRate (t i) (n i) / (4 * Real.log 2) -
        C * (1 / (n i : ℝ) + ((t i : ℝ) / (n i : ℝ))^2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRate).sub hcorr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot tendsto_const_nhds hfinite
  filter_upwards [hn.eventually_ge_atTop 1, ht] with i hi hti
  exact partialHadamardEntropy_le_one (by omega) (by omega)

/-- Theorem 4.4(2), given the lower bound: the normalized entropy of `H_eq(t, n)` tends to
`1` when `t log n / n → 0` and `t / log n → ∞`. -/
theorem classEntropy_tendsto_one_of_lower {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h₄ : ∀ᶠ i in atTop, 4 ∣ n i) (hdim : ∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i)
    {c C : ℝ} (hc : 0 < c) (h : HasCountLower c C)
    (hr : Tendsto (fun i => heightRate (t i) (n i)) atTop (𝓝 0))
    (hlarge : Tendsto (fun i => (t i : ℝ) / Real.log (n i : ℝ)) atTop atTop) :
    Tendsto (fun i => partialHadamardClassEntropy (t i) (n i)) atTop (𝓝 1) := by
  have ht := hdim.mono (fun _ hi => hi.1)
  have hfull := entropy_tendsto_one_of_lower hn h₄ ht hc h hr
  have hover : Tendsto (fun i => 4 * Real.log (n i : ℝ) / ((t i : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
    have h' := hlarge.inv_tendsto_atTop.const_mul (4 / Real.log 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h'
  have hbot : Tendsto (fun i =>
      partialHadamardEntropy (t i) (n i) - 4 * Real.log (n i : ℝ) / ((t i : ℝ) * Real.log 2))
      atTop (𝓝 1) := by simpa using hfull.sub hover
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot hfull
  · filter_upwards [hn.eventually_ge_atTop 2, hdim] with i hi hti
    exact partialHadamardClassEntropy_lower hti.1 hi hti.2
  · exact Eventually.of_forall (fun _ => partialHadamardClassEntropy_le)

/-- Theorem 4.4(2), given the lower bound with constant `c_*`: if `t log n / n ≤ c ≤ c_*`
eventually, then for every `ε > 0` the normalized entropy of `H(t, n)` is eventually at
least `1 - c / (4 log 2) - ε`. -/
theorem entropy_ge_of_lower {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h₄ : ∀ᶠ i in atTop, 4 ∣ n i) (ht : ∀ᶠ i in atTop, 1 ≤ t i)
    {cₛ C c : ℝ} (hcs : c ≤ cₛ) (h : HasCountLower cₛ C)
    (hr : ∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, 1 - c / (4 * Real.log 2) - ε ≤ partialHadamardEntropy (t i) (n i) := by
  have hfinite := finite_entropy_eventually hn h₄ ht h (hr.mono (fun _ hi => hi.trans hcs))
  have hcorr := correction_to_zero hn hr C
  have hc' := (tendsto_order.1 hcorr).2 ε hε
  filter_upwards [hfinite, hc', hr] with i hi hi' hRi
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcoe := div_le_div_of_nonneg_right hRi (by positivity : 0 ≤ 4 * Real.log 2)
  linarith

end HadamardCount.PartialHadamard

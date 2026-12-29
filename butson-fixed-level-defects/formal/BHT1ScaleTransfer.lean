module

public import BHT1TensorStatement

public import BHT1MomentEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section

/- Recover the whole ordinary sequence, not just one arithmetic
   progression. No regularity or monotonicity of signed moments is used. -/
namespace Butson.TensorScale

open Filter MeasureTheory
open scoped Topology

export BHT1TensorStatement (Law)

/-- Number of complete groups of twelve in a tensor power of length `r`. -/
private def chunk (r : ℕ) := r / 12

private theorem chunk_top : Tendsto chunk atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (12*b)] with r hr
  unfold chunk
  omega

private theorem chunk_positive : ∀ᶠ r in atTop, 0 < chunk r :=
  chunk_top.eventually (eventually_ge_atTop 1)

private theorem chunk_ratio :
    Tendsto (fun r : ℕ => (r : ℝ) / (chunk r : ℝ)) atTop (𝓝 12) := by
  have low : Tendsto (fun _ : ℕ => (12 : ℝ)) atTop (𝓝 12) := tendsto_const_nhds
  have high : Tendsto (fun r : ℕ => (12 : ℝ) + 11 / (chunk r : ℝ)) atTop (𝓝 12) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).comp chunk_top
    simpa only [Function.comp_apply, add_zero] using low.add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [chunk_positive] with r hr
    have p : 0 < (chunk r : ℝ) := by exact_mod_cast hr
    apply (le_div_iff₀ p).mpr
    exact_mod_cast (show 12*chunk r ≤ r by unfold chunk; omega)
  · filter_upwards [chunk_positive] with r hr
    have p : 0 < (chunk r : ℝ) := by exact_mod_cast hr
    apply (div_le_iff₀ p).mpr
    rw [add_mul,div_mul_cancel₀ _ p.ne']
    exact_mod_cast (show r ≤ 12*chunk r + 11 by unfold chunk; omega)

private theorem err_zero (K : ℝ) : Tendsto (err K) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  unfold err
  simpa only [Real.sqrt_zero,mul_zero] using h.const_mul (17*K)

private theorem paired_chunk {a A : ℝ} {P : ℕ → ℝ} (h : Law a P A) :
    Tendsto (fun r : ℕ => (chunk r : ℝ)^a * P (6*chunk r)) atTop
      (𝓝 (A/(6 : ℝ)^a)) := by
  have ht : Tendsto (fun r : ℕ => 6*chunk r) atTop atTop :=
    tendsto_atTop_mono (fun r : ℕ => (show chunk r ≤ 6*chunk r by omega)) chunk_top
  unfold Law at h
  refine ((h.comp ht).div_const ((6 : ℝ)^a)).congr' (Eventually.of_forall ?_)
  intro r
  change (((6*chunk r : ℕ) : ℝ)^a * P (6*chunk r)) / (6 : ℝ)^a =
    (chunk r : ℝ)^a * P (6*chunk r)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  apply (div_eq_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) a).ne').mpr
  ring

theorem transfer {a A K : ℝ} {P O : ℕ → ℝ} (h : Law a P A)
    (comparison : ∀ m k : ℕ, 0 < m → k < 12 →
      |O (12*m+k) - P (6*m)| ≤ err K m * P m) :
    Law a O (2^a * A) := by
  let X (r : ℕ) := (chunk r : ℝ)^a * O r
  let Y (r : ℕ) := (chunk r : ℝ)^a * P (6*chunk r)
  let E (r : ℕ) := err K (chunk r) * ((chunk r : ℝ)^a * P (chunk r))
  have y : Tendsto Y atTop (𝓝 (A/(6 : ℝ)^a)) := paired_chunk h
  have e : Tendsto E atTop (𝓝 0) := by
    unfold Law at h
    have h0 := ((err_zero K).comp chunk_top).mul (h.comp chunk_top)
    rw [zero_mul] at h0
    exact h0
  have b : ∀ᶠ r in atTop, |X r - Y r| ≤ E r := by
    filter_upwards [chunk_positive] with r hr
    have c := comparison (chunk r) (r % 12) hr (by omega)
    have eq : 12 * chunk r + r % 12 = r := by unfold chunk; omega
    rw [eq] at c
    have w : 0 ≤ (chunk r : ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold X Y E
    rw [← mul_sub,abs_mul,abs_of_nonneg w]
    exact (mul_le_mul_of_nonneg_left c w).trans_eq (by ring)
  have x : Tendsto X atTop (𝓝 (A/(6 : ℝ)^a)) := by
    have yl := y.sub e
    have yh := y.add e
    rw [sub_zero] at yl
    rw [add_zero] at yh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' yl yh ?_ ?_
    · filter_upwards [b] with r br
      linarith only [(abs_le.mp br).1]
    · filter_upwards [b] with r br
      linarith only [(abs_le.mp br).2]
  have t := (chunk_ratio.rpow_const (p := a) (Or.inl (by norm_num))).mul x
  have c : (12 : ℝ)^a * (A/(6 : ℝ)^a) = 2^a * A := by
    calc
      _ = ((12 : ℝ)^a / (6 : ℝ)^a) * A := by ring
      _ = _ := by
        rw [← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 12) (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num
  rw [c] at t
  unfold Law
  refine t.congr' ?_
  filter_upwards [chunk_positive] with r hr
  have p : 0 < (chunk r : ℝ) := by exact_mod_cast hr
  change ((r : ℝ)/(chunk r : ℝ))^a * ((chunk r : ℝ)^a * O r) = (r : ℝ)^a * O r
  rw [← mul_assoc,← Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) p.le) p.le,
    div_mul_cancel₀ _ p.ne']

theorem signed_of_paired {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (z : G → ℂ) (hz : Continuous z)
    {K a A : ℝ} (bound : ∀ g, PhaseBound K (z g)) (p : Law a (paired μ z) A) :
    Law a (signed μ z) (2^a * A) :=
  transfer (K := K) p (fun _ _ hm hk => compare_moments μ z hz bound hm hk)

end Butson.TensorScale

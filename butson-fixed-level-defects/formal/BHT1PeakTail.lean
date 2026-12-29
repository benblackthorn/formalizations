module

public import BHT1FamilyGauge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntegrableOn

public section

/- Local normalized trace integral → whole normalized rank. Only the
   compact strict peak, not a determinant estimate, is needed here. -/
namespace Butson.TensorScale.Local

open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ]

theorem outside {f : G → ℂ} (cf : Continuous f) (strict : ∀ g, g ≠ 1 → ‖f g‖ < 1)
    {Ω : Set G} (op : IsOpen Ω) (live : 1 ∈ Ω) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ r : ℕ,
      ‖(∫ x, f x ^ r ∂μ) - ∫ x, Ω.indicator (fun y => f y ^ r) x ∂μ‖ ≤ c ^ r := by
  obtain ⟨c,hn,hl,bd⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∉ Ω, ‖f x‖ ≤ c := by
    by_cases h : (Ωᶜ).Nonempty
    · obtain ⟨z,hz,top⟩ := op.isClosed_compl.isCompact.exists_isMaxOn h cf.norm.continuousOn
      exact ⟨‖f z‖,norm_nonneg _,strict z (by rintro rfl; exact hz live),
        fun x hx => (isMaxOn_iff.mp top) x hx⟩
    · exact ⟨0,le_rfl,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩
  refine ⟨c,hn,hl,fun r => ?_⟩
  have i : Integrable (fun x => f x ^ r) μ :=
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ
      ((continuous_pow r).comp cf).continuousOn)
  rw [← integral_sub i (i.indicator op.measurableSet)]
  refine (norm_integral_le_of_norm_le_const (C := c^r) ?_).trans_eq ?_
  · refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ Ω
    · rw [Set.indicator_of_mem h,sub_self,norm_zero]
      exact pow_nonneg hn _
    · rw [Set.indicator_of_notMem h,sub_zero,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bd x h) _
  · rw [probReal_univ,mul_one]

theorem local_to_rank {f : G → ℂ} (cf : Continuous f)
    (strict : ∀ g, g ≠ 1 → ‖f g‖ < 1) (R : ℕ → ℝ)
    (read : ∀ r, (∫ x, f x ^ r ∂μ) = (R r : ℂ))
    {Ω : Set G} (op : IsOpen Ω) (live : 1 ∈ Ω) (d : ℕ) {b : ℝ}
    (inside : Tendsto (fun r : ℕ => ((r : ℝ)^half d) •
      ∫ x, Ω.indicator (fun y => f y ^ r) x ∂μ) atTop (𝓝 (b : ℂ))) :
    Law (half d) R b := by
  obtain ⟨c,hn,hl,bd⟩ := outside μ cf strict op live
  let I (r : ℕ) := (∫ x, Ω.indicator (fun y => f y ^ r) x ∂μ).re
  have h : Tendsto (fun r : ℕ => (r : ℝ)^half d * I r) atTop (𝓝 b) := by
    have e := (Complex.continuous_re.tendsto (b : ℂ)).comp inside
    simpa only [Function.comp_def,Complex.smul_re,smul_eq_mul,Complex.ofReal_re,I] using e
  have decay := tendsto_pow_const_mul_const_pow_of_lt_one d hn hl
  have lo := h.sub decay
  have hi := h.add decay
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have err : ∀ᶠ r : ℕ in atTop,
      |(r : ℝ)^half d * (R r - I r)| ≤ (r : ℝ)^d * c^r := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have rp : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have dn : 0 ≤ (d : ℝ) := by positivity
    have dd : half d ≤ (d : ℝ) := by unfold half; linarith
    have w := Real.rpow_le_rpow_of_exponent_le rp dd
    rw [Real.rpow_natCast] at w
    have e := bd r
    rw [read r] at e
    have t : |R r - I r| ≤ c^r := by
      simpa only [Complex.sub_re,Complex.ofReal_re,I] using (Complex.abs_re_le_norm _).trans e
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) (half d))]
    exact mul_le_mul w t (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  unfold Law
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [err] with r e
    rw [mul_sub] at e
    linarith [(abs_le.mp e).1]
  · filter_upwards [err] with r e
    rw [mul_sub] at e
    linarith [(abs_le.mp e).2]

end Butson.TensorScale.Local

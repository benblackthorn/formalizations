module

public import BHC5PatchOverlap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Basic

public section

/-! The normalizing mass comes from one actual small ball. In particular
it is not a total volume on a possibly noncompact coordinate space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace Butson.SheetMeasure.LocalVolume.Chart

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (c : Chart V G)

theorem small_mass (m : Measure V) [Measure.IsOpenPosMeasure m]
    [IsFiniteMeasureOnCompacts m] (ν : Measure G) [Measure.IsOpenPosMeasure ν] :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : V) δ ⊆ c.U ∧
      c.patch m (Metric.ball 0 δ) ≠ 0 ∧ c.patch m (Metric.ball 0 δ) ≠ ∞ ∧
      ν (c.ψ '' Metric.ball 0 δ) ≠ 0 := by
  let a : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  let b : ℝ≥0 := ⟨(2 : ℝ), by norm_num⟩
  have ap : 0 < a := by change (0 : ℝ) < 1 / 2; norm_num
  have al : a < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have bl : 1 < b := by change (1 : ℝ) < 2; norm_num
  have mid : Set.Ioo a b ∈ 𝓝 (c.j 0) := by
    rw [c.jac_zero]
    exact Ioo_mem_nhds al bl
  have near : c.j ⁻¹' Set.Ioo a b ∈ 𝓝 (0 : V) := c.cj mid
  obtain ⟨δ, hp, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.op.mem_nhds c.zero) near)
  let B := Metric.ball (0 : V) δ
  have sb : B ⊆ c.U := fun x hx => (sub hx).1
  have op : IsOpen B := Metric.isOpen_ball
  have mb := op.measurableSet
  have mem : (0 : V) ∈ B := Metric.mem_ball_self hp
  have pos : m B ≠ 0 := IsOpen.measure_ne_zero (μ := m) op ⟨0, mem⟩
  have fin : m B < ∞ := Metric.isBounded_ball.measure_lt_top
  have lo : (a : ℝ≥0∞) * m B ≤ c.patch m B := by
    unfold patch
    rw [withDensity_apply _ mb, ← setLIntegral_const]
    apply setLIntegral_mono' mb
    exact fun x hx => ENNReal.coe_le_coe.mpr (le_of_lt (sub hx).2.1)
  have hi : c.patch m B ≤ (b : ℝ≥0∞) * m B := by
    unfold patch
    rw [withDensity_apply _ mb, ← setLIntegral_const]
    apply setLIntegral_mono' mb
    exact fun x hx => ENNReal.coe_le_coe.mpr (le_of_lt (sub hx).2.2)
  have lower := ENNReal.mul_pos (ne_of_gt (ENNReal.coe_pos.mpr ap)) pos
  have upper : (b : ℝ≥0∞) * m B < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top fin
  exact ⟨δ, hp, sb, ne_of_gt (lower.trans_le lo), ne_of_lt (hi.trans_lt upper),
    IsOpen.measure_ne_zero (μ := ν) (c.opens B sb op) ⟨1, 0, mem, c.base⟩⟩

end Butson.SheetMeasure.LocalVolume.Chart
end

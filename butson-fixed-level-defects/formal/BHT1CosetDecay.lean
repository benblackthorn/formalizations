module

public import BHT1CosetGram
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.Basic

public section

/- A fixed compact coset away from 1 has a strict maximum below 1.
   Choose the denominator band strictly between that maximum and 1. -/
namespace Butson.TensorScale.Index

open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] (C : Subgroup G) [CompactSpace C] [BorelSpace C]
  [MeasurableMul C] (μ : Measure C) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  (f : G → ℝ) (cf : Continuous f) (nn : ∀ x, 0 ≤ f x) (one : f 1 = 1)

theorem real_int {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {h : X → ℝ} (c : Continuous h) : Integrable h ν :=
  integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ c.continuousOn)

include cf nn one in
omit [MeasurableMul ↥C] in
theorem lower_band {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ r : ℕ, k * a^r ≤ offset C μ f r 1 := by
  let : Measure.IsOpenPosMeasure μ :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  let U : Set C := {x | a < f (x : G)}
  have op : IsOpen U := isOpen_lt continuous_const (cf.comp continuous_subtypeVal)
  have live : U.Nonempty := ⟨1,by change a < f 1; rwa [one]⟩
  have pos : 0 < μ.real U := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (fun h => (op.measure_pos μ live).ne'
      ((measureReal_eq_zero_iff (measure_ne_top μ U)).mp h)))
  refine ⟨μ.real U,pos,?_⟩
  intro r
  have low : (∫ x, U.indicator (fun _ => a^r) x ∂μ) ≤ ∫ x : C, f (x : G)^r ∂μ := by
    refine integral_mono_of_nonneg ?_ (real_int ((continuous_pow r).comp
      (cf.comp continuous_subtypeVal))) ?_
    · refine Eventually.of_forall fun x => ?_
      by_cases h : x ∈ U
      · rw [Set.indicator_of_mem h]
        exact pow_nonneg ha.le _
      · rw [Set.indicator_of_notMem h]
        exact le_rfl
    · refine Eventually.of_forall fun x => ?_
      by_cases h : x ∈ U
      · rw [Set.indicator_of_mem h]
        exact pow_le_pow_left₀ ha.le (le_of_lt (show a < f (x : G) from h)) r
      · rw [Set.indicator_of_notMem h]
        exact pow_nonneg (nn _) _
  rw [integral_indicator_const _ op.measurableSet,smul_eq_mul] at low
  simpa only [offset,mul_one] using low

include cf nn one in
omit [MeasurableMul ↥C] in
theorem denominator (r : ℕ) : 0 < offset C μ f r 1 := by
  obtain ⟨k,hk,low⟩ := lower_band C μ f cf nn one (a := 1/2) (by norm_num) (by norm_num)
  exact (mul_pos hk (pow_pos (by norm_num : (0 : ℝ) < 1/2) r)).trans_le (low r)

/-- Coset moment relative to the moment on the subgroup itself. -/
@[expose] noncomputable def relative (r : ℕ) (g : G) :=
  offset C μ f r g / offset C μ f r 1

include cf nn one in
omit [MeasurableMul ↥C] in
theorem off_decay (strict : ∀ x, x ≠ 1 → f x < 1) {g : G} (hg : g ∉ C) :
    Tendsto (fun r => relative C μ f r g) atTop (𝓝 0) := by
  let u (x : C) := f ((x : G)*g)
  have cu : Continuous u := cf.comp (continuous_subtypeVal.mul continuous_const)
  obtain ⟨y,_,top⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cu.continuousOn
  have hy : 0 ≤ u y := nn _
  have small : u y < 1 := by
    apply strict
    intro eq
    apply hg
    have e : g = (y : G)⁻¹ := by
      calc
        _ = (y : G)⁻¹ * ((y : G)*g) := by rw [inv_mul_cancel_left]
        _ = _ := by rw [eq,mul_one]
    rw [e]
    exact C.inv_mem y.property
  obtain ⟨a,lo,hi⟩ := exists_between small
  have ha := hy.trans_lt lo
  obtain ⟨k,hk,low⟩ := lower_band C μ f cf nn one ha hi
  have decay : Tendsto (fun r : ℕ => (u y/a)^r / k) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy ha.le)
        ((div_lt_one ha).mpr lo)).div_const k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay ?_ ?_
  · exact Eventually.of_forall fun r => div_nonneg
      (integral_nonneg fun _ => pow_nonneg (nn _) _) (denominator C μ f cf nn one r).le
  refine Eventually.of_forall fun r => ?_
  have pos : 0 < k*a^r := mul_pos hk (pow_pos ha r)
  have bound : offset C μ f r g ≤ u y ^ r := by
    calc
      _ ≤ ∫ _x : C, u y ^ r ∂μ := integral_mono
        (real_int ((continuous_pow r).comp cu)) (integrable_const _) fun x =>
          pow_le_pow_left₀ (nn _) ((isMaxOn_iff.mp top) x (Set.mem_univ x)) r
      _ = _ := by rw [integral_const,probReal_univ,one_smul]
  calc
    _ ≤ u y ^ r / offset C μ f r 1 :=
      div_le_div_of_nonneg_right bound (pos.le.trans (low r))
    _ ≤ u y ^ r / (k*a^r) := div_le_div_of_nonneg_left (pow_nonneg hy _) pos (low r)
    _ = _ := by rw [div_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end Butson.TensorScale.Index

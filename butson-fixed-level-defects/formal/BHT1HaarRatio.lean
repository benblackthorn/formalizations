module

public import BHT1CosetDecay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

/- Dominated convergence on G, not on a varying shrinking neighborhood.
   The denominator is strictly positive separately for each power. -/
namespace Butson.TensorScale.Index

open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (C : Subgroup G) [CompactSpace C] [BorelSpace C] [MeasurableMul C]
  (μ : Measure C) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  (f : G → ℝ) (cf : Continuous f) (nn : ∀ x, 0 ≤ f x) (one : f 1 = 1)
  (central : ∀ x y, f (x*y) = f (y*x))

omit [IsTopologicalGroup G] [MeasurableMul G] [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem measurable_subgroup : MeasurableSet (C : Set G) :=
  ((isCompact_iff_compactSpace (s := (C : Set G))).mpr
    (inferInstance : CompactSpace C)).isClosed.measurableSet

include central in
omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [MeasurableMul G] [CompactSpace ↥C] [BorelSpace ↥C] [IsProbabilityMeasure μ] in
theorem on_subgroup (r : ℕ) {g : G} (hg : g ∈ C) :
    offset C μ f r g = offset C μ f r 1 := by
  calc
    _ = ∫ x : C, f (g*(x : G))^r ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun t : ℝ => t^r) (central x.val g)
    _ = ∫ x : C, f (x : G)^r ∂μ :=
      integral_mul_left_eq_self (μ := μ) (fun x : C => f (x : G)^r) (⟨g,hg⟩ : C)
    _ = _ := by simp only [offset,mul_one]

variable [CompactSpace G] [SecondCountableTopology G]
  (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]

include cf in
omit [MeasurableMul G] [BorelSpace ↥C] [MeasurableMul ↥C]
    [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] in
theorem joint_int (r : ℕ) :
    Integrable (fun p : G × C => f ((p.2 : G)*p.1)^r) (ν.prod μ) :=
  real_int ((continuous_pow r).comp (cf.comp
    ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)))

include cf in
omit [BorelSpace ↥C] [MeasurableMul ↥C] [μ.IsMulLeftInvariant] in
theorem mean_relative (r : ℕ) :
    (∫ g, relative C μ f r g ∂ν) = (∫ x, f x ^ r ∂ν) / offset C μ f r 1 := by
  unfold relative
  rw [integral_div]
  have swap : (∫ g, offset C μ f r g ∂ν) =
      ∫ x : C, ∫ g, f ((x : G)*g)^r ∂ν ∂μ :=
    integral_integral_swap (f := fun (g : G) (x : C) => f ((x : G)*g)^r)
      (joint_int C μ f cf ν r)
  have row (x : C) : (∫ g, f ((x : G)*g)^r ∂ν) = ∫ g, f g^r ∂ν :=
    integral_mul_left_eq_self (μ := ν) (fun g => f g^r) (x : G)
  simp only [swap,row,integral_const,probReal_univ,one_smul]

include cf nn one central in
theorem haar_ratio (strict : ∀ x, x ≠ 1 → f x < 1)
    (cap : ∀ r g, 0 ≤ offset C μ f r g ∧ offset C μ f r g ≤ offset C μ f r 1) :
    Tendsto (fun r : ℕ => (∫ x, f x ^ r ∂ν) / (∫ x : C, f (x : G)^r ∂μ))
      atTop (𝓝 (ν.real (C : Set G))) := by
  have meas (r : ℕ) : AEStronglyMeasurable (relative C μ f r) ν :=
    ((joint_int C μ f cf ν r).integral_prod_left.div_const (offset C μ f r 1)).aestronglyMeasurable
  have bounded (r : ℕ) : ∀ᵐ g ∂ν, ‖relative C μ f r g‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun g => ?_
    have d := denominator C μ f cf nn one r
    rw [relative,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (cap r g).1 d.le)]
    exact (div_le_one d).mpr (cap r g).2
  let L := (C : Set G).indicator (fun _ => (1 : ℝ))
  have point (g : G) : Tendsto (fun r => relative C μ f r g) atTop (𝓝 (L g)) := by
    unfold L
    by_cases h : g ∈ C
    · rw [Set.indicator_of_mem h]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
      change 1 = relative C μ f r g
      rw [relative,on_subgroup C μ f central r h,div_self (denominator C μ f cf nn one r).ne']
    · rw [Set.indicator_of_notMem h]
      exact off_decay C μ f cf nn one strict h
  have t := tendsto_integral_of_dominated_convergence
    (μ := ν) (F := fun r => relative C μ f r) (f := L) (fun _ => (1 : ℝ))
    meas (integrable_const _) bounded (Eventually.of_forall point)
  have lim : (∫ x, L x ∂ν) = ν.real (C : Set G) := by
    unfold L
    rw [integral_indicator_const _ (measurable_subgroup C),smul_eq_mul,mul_one]
  rw [lim] at t
  refine t.congr' (Eventually.of_forall fun r => ?_)
  rw [mean_relative C μ f cf ν]
  simp only [offset,mul_one]

end Butson.TensorScale.Index

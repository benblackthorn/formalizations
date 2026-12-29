module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import BHT1HaarRatio
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Separation.Hausdorff

public section

/- The natural index convention assigns 0 to infinite index.
   Its real inverse is then 0 as required. No normality is used. -/
namespace Butson.TensorScale.Index

open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (C : Subgroup G) [CompactSpace C] [BorelSpace C] [MeasurableMul C]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

/-- Fibre of the quotient map above one coset. -/
def part (q : G ⧸ C) : Set G := {x | q = (x : G ⧸ C)}

/-- Real indicator of one coset for measuring its Haar mass. -/
noncomputable def light (q : G ⧸ C) := (part C q).indicator (fun _ => (1 : ℝ))

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableMul G] [CompactSpace ↥C] [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem part_id (q : G ⧸ C) : ∃ a : G, part C q = (fun x => a*x) ⁻¹' (C : Set G) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨a⁻¹,Set.ext fun _ => QuotientGroup.eq⟩

omit [MeasurableMul G] [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem part_meas (q : G ⧸ C) : MeasurableSet (part C q) := by
  obtain ⟨a,ha⟩ := part_id C q
  rw [ha]
  exact (show Continuous fun x : G => a*x from continuous_const.mul continuous_id).measurable
    (measurable_subgroup C)

omit [μ.IsMulLeftInvariant] in
omit [MeasurableMul G] [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem light_int (q : G ⧸ C) : Integrable (light C q) μ :=
  (integrable_const (1 : ℝ)).indicator (part_meas C q)

omit [IsProbabilityMeasure μ] in
omit [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem light_value (q : G ⧸ C) : (∫ x, light C q x ∂μ) = μ.real (C : Set G) := by
  unfold light
  rw [integral_indicator_const _ (part_meas C q),smul_eq_mul,mul_one]
  obtain ⟨a,ha⟩ := part_id C q
  rw [ha]
  exact congrArg ENNReal.toReal (measure_preimage_mul μ a (C : Set G))

omit [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem infinite_mass [Infinite (G ⧸ C)] : μ.real (C : Set G) = 0 := by
  let j := Infinite.natEmbedding (G ⧸ C)
  have point (x : G) : Tendsto (fun r => light C (j r) x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : ∃ i, j i = (x : G ⧸ C)
    · obtain ⟨i,hi⟩ := h
      filter_upwards [eventually_gt_atTop i] with r hr
      have no : x ∉ part C (j r) := fun e => hr.ne (j.injective (hi.trans
        (show j r = (x : G ⧸ C) from e).symm))
      simp only [light,Set.indicator_of_notMem no]
    · refine Eventually.of_forall fun r => ?_
      have no : x ∉ part C (j r) := fun e => h ⟨r,e⟩
      simp only [light,Set.indicator_of_notMem no]
  have bnd (r : ℕ) : ∀ᵐ x ∂μ, ‖light C (j r) x‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ part C (j r) <;> simp [light,h]
  have t := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun r => light C (j r)) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun r => (light_int C μ (j r)).aestronglyMeasurable) (integrable_const _)
    bnd (Eventually.of_forall point)
  simp only [light_value C μ,integral_zero] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

omit [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem finite_mass [Fintype (G ⧸ C)] : μ.real (C : Set G) = (C.index : ℝ)⁻¹ := by
  classical
  have cover (x : G) : (∑ q : G ⧸ C, light C q x) = 1 := by
    rw [Finset.sum_eq_single (x : G ⧸ C)]
    · simp only [light,Set.indicator_of_mem (show x ∈ part C (x : G ⧸ C) from rfl)]
    · intro q _ h
      simp only [light,Set.indicator_of_notMem (show x ∉ part C q from h)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have e := integral_finsetSum (μ := μ) Finset.univ (f := light C)
    (fun q _ => light_int C μ q)
  simp only [cover,light_value C μ,integral_const,probReal_univ,one_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  have idx : C.index = Fintype.card (G ⧸ C) := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  rw [idx]
  have nz : (Fintype.card (G ⧸ C) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (G ⧸ C) from ⟨(1 : G)⟩)).ne'
  exact mul_left_cancel₀ nz (e.symm.trans (mul_inv_cancel₀ nz).symm)

omit [BorelSpace ↥C] [MeasurableMul ↥C] in
theorem index_mass : μ.real (C : Set G) = (C.index : ℝ)⁻¹ := by
  by_cases h : C.index = 0
  · let : Infinite (G ⧸ C) := Subgroup.index_eq_zero_iff_infinite.mp h
    rw [infinite_mass C μ,h,Nat.cast_zero,inv_zero]
  · let : C.FiniteIndex := Subgroup.finiteIndex_iff.mpr h
    let : Fintype (G ⧸ C) := Subgroup.fintypeQuotientOfFiniteIndex (H := C)
    exact finite_mass C μ

end Butson.TensorScale.Index

module

public import BHT1EntryWords
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section

/- Right cosets of C. Their mixed Gram entry is an honest nonnegative
   moment. Both diagonal entries are the same at every power. -/
namespace Butson.TensorScale.Index

open MeasureTheory
open scoped ComplexConjugate

section Average

variable {X J : Type*} [Fintype J] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Coordinatewise mean of a family of complex vectors. -/
noncomputable def center (v : X → J → ℂ) (j : J) := ∫ x, v x j ∂μ

private theorem good {f : X → ℂ} (c : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ c.continuousOn)

theorem center_left (v : X → J → ℂ) (cv : ∀ i, Continuous fun x => v x i) (w : J → ℂ) :
    (∫ x, gram (v x) w ∂μ) = gram (center μ v) w := by
  unfold gram
  rw [integral_finsetSum Finset.univ (f := fun i x => v x i * conj (w i))
    (fun i _ => good μ ((cv i).mul continuous_const))]
  simp only [integral_mul_const,center]

theorem center_right (v : J → ℂ) (w : X → J → ℂ) (cw : ∀ i, Continuous fun x => w x i) :
    (∫ x, gram v (w x) ∂μ) = gram v (center μ w) := by
  unfold gram
  rw [integral_finsetSum Finset.univ (f := fun i x => v i * conj (w x i))
    (fun i _ => good μ (continuous_const.mul (Complex.continuous_conj.comp (cw i))))]
  simp only [integral_const_mul,integral_conj,center]

end Average

variable {G ι : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [Fintype ι] [DecidableEq ι]
  (C : Subgroup G) [CompactSpace C] [OpensMeasurableSpace C] [MeasurableMul C]
  (μ : Measure C) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  (A : G →* Matrix ι ι ℂ)

/-- Integral of the `r`th power over the right translate of the subgroup. -/
@[expose] noncomputable def offset (f : G → ℝ) (r : ℕ) (g : G) :=
  ∫ x : C, f ((x : G)*g)^r ∂μ

/-- Mean of the tensor vectors over the translated subgroup. -/
noncomputable def cloud (r : ℕ) (g : G) :=
  center μ (fun x : C => feature A r ((x : G)*g))

theorem cloud_gram (ca : ∀ i j, Continuous fun g => A g i j)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ)) (r : ℕ) (g h : G) :
    gram (cloud C μ A r g) (cloud C μ A r h) =
      (offset C μ (fun t => mass (traceValue A t)) r (g*h⁻¹) : ℂ) := by
  let v (u : G) (x : C) := feature A r ((x : G)*u)
  have cv (u : G) (i) : Continuous fun x : C => v u x i :=
    (feature_continuous A ca r i).comp (continuous_subtypeVal.mul continuous_const)
  let k (x : C) := mass (traceValue A ((x : G)*(g*h⁻¹)))^r
  have row (y : C) : gram (center μ (v g)) (v h y) = ((∫ x, k x ∂μ : ℝ) : ℂ) := by
    rw [← center_left μ (v g) (cv g)]
    calc
      _ = ∫ x : C, (k (y⁻¹*x) : ℂ) ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        unfold v k
        dsimp only
        rw [gram_feature A unit]
        change ((mass (traceValue A (((y : G)*h)⁻¹*((x : G)*g)))^r : ℝ) : ℂ) =
          ((mass (traceValue A (((y : G)⁻¹*(x : G))*(g*h⁻¹)))^r : ℝ) : ℂ)
        rw [mul_inv_rev,mul_assoc,cyclic A h⁻¹]
        simp only [mul_assoc]
      _ = ((∫ x : C, k (y⁻¹*x) ∂μ : ℝ) : ℂ) := integral_ofReal
      _ = _ := by rw [integral_mul_left_eq_self]
  change gram (center μ (v g)) (center μ (v h)) = ((∫ x, k x ∂μ : ℝ) : ℂ)
  rw [← center_right μ _ (v h) (cv h)]
  simp only [row,integral_const,probReal_univ,one_smul]

theorem offset_bounds (ca : ∀ i j, Continuous fun g => A g i j)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ)) (r : ℕ) (g : G) :
    0 ≤ offset C μ (fun t => mass (traceValue A t)) r g ∧
    offset C μ (fun t => mass (traceValue A t)) r g ≤
      offset C μ (fun t => mass (traceValue A t)) r 1 := by
  refine ⟨integral_nonneg (fun _ => pow_nonneg (mass_nonneg _) _),?_⟩
  have h := gram_le (cloud C μ A r g) (cloud C μ A r 1)
  simp only [cloud_gram C μ A ca unit,inv_one,mul_one,mul_inv_cancel,Complex.ofReal_re] at h
  linarith only [h]

end Butson.TensorScale.Index

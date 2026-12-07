/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.ConvexExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Submission.Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The measures `μ_S` of the convex extension

For a set `S` of columns, `V_S(θ) = ∑_{j∉S} f(c_j · θ)`, where `f` is the even convex
extension of `-log cos`; the weight `e^(-V_S)`, the normalizing integral
`Z_S = ∫ e^(-V_S)` over `ℝ^k`, and the measure `μ_S` with density `e^(-V_S) / Z_S`. If
`∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` with `α > 0`, then `V_S - (α/2) ‖θ‖²` is convex, `e^(-V_S)` is
integrable, `Z_S > 0`, and `μ_S` is a probability measure.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The Euclidean space `ℝ^k` of the angles `θ`. -/
abbrev ExtensionSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The phase `θ ↦ c_j · θ` of column `j`, as a linear functional. -/
@[expose]
def phaseLinear {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (j : Fin n) :
    ExtensionSpace k →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (A i j : ℝ) * (x i)
  map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    change (∑ i, (A i j : ℝ)*(r*x i)) = r*(∑ i, (A i j : ℝ)*x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- `V_S(θ) = ∑_{j∉S} f(c_j · θ)`, where `f` is the even convex extension of `-log cos`. -/
@[expose]
noncomputable def convexExtensionSum {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (x : ExtensionSpace k) : ℝ :=
  ∑ j ∈ Finset.univ \ S, convexExtension (phaseLinear A j x)

/-- `∑_{j∉S} (c_j · θ)²`, the sum over the columns outside `S`. -/
@[expose]
def retainedSquares {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (x : ExtensionSpace k) : ℝ :=
  ∑ j ∈ Finset.univ \ S, (phaseLinear A j x)^2

/-- The weight `e^(-V_S(θ))`. -/
@[expose]
noncomputable def convexExtensionWeight {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (x : ExtensionSpace k) : ℝ :=
  Real.exp (-convexExtensionSum A S x)

/-- The normalizing integral `Z_S = ∫ e^(-V_S(θ)) dθ` over `ℝ^k`. -/
@[expose]
noncomputable def convexExtensionPartition {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) : ℝ :=
  ∫ x, convexExtensionWeight A S x

/-- The density `e^(-V_S) / Z_S`. -/
@[expose]
noncomputable def convexExtensionDensity {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (x : ExtensionSpace k) : ℝ :=
  convexExtensionWeight A S x / convexExtensionPartition A S

/-- The measure `μ_S` with density `e^(-V_S) / Z_S` on `ℝ^k`. -/
@[expose]
noncomputable def convexExtensionMeasure {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) : Measure (ExtensionSpace k) :=
  volume.withDensity (fun x => ENNReal.ofReal (convexExtensionDensity A S x))

theorem convexExtensionSum_continuous {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) : Continuous (convexExtensionSum A S) := by
  have hP : Continuous convexExtension := by
    unfold convexExtension
    exact (by fun_prop : Continuous (fun x : ℝ => x^2/2)).add convexExtensionResidual_continuous
  unfold convexExtensionSum
  exact continuous_finsetSum _ (fun i _ =>
    hP.comp (phaseLinear A i).continuous_of_finiteDimensional)

theorem convexExtensionSum_even {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (x : ExtensionSpace k) :
    convexExtensionSum A S (-x) = convexExtensionSum A S x := by
  unfold convexExtensionSum
  simp [convexExtension, convexExtensionResidual_even]

theorem convexExtensionSum_lower {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (x : ExtensionSpace k) :
    retainedSquares A S x / 2 ≤ convexExtensionSum A S x := by
  unfold convexExtensionSum retainedSquares
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ =>
    le_add_of_nonneg_right (convexExtensionResidual_bounds (phaseLinear A i x)).1)

private theorem weightedSq_defect (r s a b : ℝ) (hab : a+b=1) :
    a*r^2+b*s^2-(a*r+b*s)^2 = a*b*(r-s)^2 := by
  have hb : b=1-a := by linarith
  rw [hb]
  ring

private theorem convexExtensionQuadratic_convex {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (α : ℝ)
    (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    ConvexOn ℝ Set.univ (fun x => retainedSquares A S x - α*‖x‖^2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have h₁ :
      a*retainedSquares A S x+b*retainedSquares A S y-
        retainedSquares A S (a • x + b • y) =
        a*b*retainedSquares A S (x-y) := by
    unfold retainedSquares
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => weightedSq_defect _ _ a b hab)
  have h₂ : a*‖x‖^2+b*‖y‖^2-‖a • x+b • y‖^2 = a*b*‖x-y‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change a*(x i)^2+b*(y i)^2-(a*x i+b*y i)^2 = a*b*(x i-y i)^2
    exact weightedSq_defect _ _ a b hab
  have h := mul_le_mul_of_nonneg_left (hGram (x-y)) (mul_nonneg ha hb)
  nlinarith only [h, h₁, h₂, congrArg (fun z : ℝ => α*z) h₂]

theorem convexExtensionSum_strongConvex {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (α : ℝ)
    (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    ConvexOn ℝ Set.univ (fun x => convexExtensionSum A S x - (α/2)*‖x‖^2) := by
  have hQ := convexExtensionQuadratic_convex A S α hGram
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hq := hQ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hq ⊢
  have hF (z : ExtensionSpace k) : convexExtensionSum A S z - (α/2)*‖z‖^2 =
      (retainedSquares A S z-α*‖z‖^2)/2+
        ∑ j ∈ Finset.univ \ S, convexExtensionResidual (phaseLinear A j z) := by
    unfold convexExtensionSum convexExtension retainedSquares
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  simp_rw [hF]
  have hr :
      (∑ j ∈ Finset.univ \ S,
        convexExtensionResidual (phaseLinear A j (a • x+b • y))) ≤
      a*(∑ j ∈ Finset.univ \ S, convexExtensionResidual (phaseLinear A j x))+
      b*(∑ j ∈ Finset.univ \ S, convexExtensionResidual (phaseLinear A j y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [map_add, map_smul, map_smul]
    exact convexExtensionResidual_convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  linarith

theorem convexExtensionWeight_integrable {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    Integrable (convexExtensionWeight A S) := by
  have hg : Integrable (fun x : ExtensionSpace k => Real.exp (-(α/2)*‖x‖^2)) :=
    Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm (α/2) (by positivity)
  apply hg.mono'
    (((convexExtensionSum_continuous A S).neg.rexp).aestronglyMeasurable)
  refine ae_of_all _ (fun x => ?_)
  change ‖Real.exp (-convexExtensionSum A S x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [hGram x, convexExtensionSum_lower A S x])

theorem convexExtensionPartition_pos {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    0 < convexExtensionPartition A S := by
  exact integral_exp_pos (convexExtensionWeight_integrable A S α hα hGram)

theorem convexExtensionDensity_integral {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (hp : 0 < convexExtensionPartition A S) :
    (∫ x, convexExtensionDensity A S x) = 1 := by
  unfold convexExtensionDensity
  rw [integral_div]
  exact div_self hp.ne'

theorem convexExtensionMeasure_probability {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    IsProbabilityMeasure (convexExtensionMeasure A S) := by
  have hz := convexExtensionPartition_pos A S α hα hGram
  have hi : Integrable (convexExtensionDensity A S) :=
    (convexExtensionWeight_integrable A S α hα hGram).div_const (convexExtensionPartition A S)
  constructor
  unfold convexExtensionMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
      div_nonneg (Real.exp_nonneg _) hz.le), convexExtensionDensity_integral A S hz,
        ENNReal.ofReal_one]

end HadamardCount.PartialHadamard

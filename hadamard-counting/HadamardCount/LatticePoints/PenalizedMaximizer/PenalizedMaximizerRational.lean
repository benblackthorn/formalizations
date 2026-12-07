/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerExistence
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerCovariance
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The lattice points in the span of a maximizer span it

A point of positive penalized weight lies in the span of `B`. At a maximizer `B`, the
covariance bound shows that the lattice points in the span of `B` span it over `ℝ`.
-/

public section

noncomputable section
open Set Module
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

theorem penalizedWeight_at_zero (s : ℝ) (B : Fin d → E) :
    penalizedWeight s B 0 = Real.exp (-2*Real.pi*s^2*familyTrace B) := by
  apply le_antisymm
  · simpa [familyQuadratic] using penalizedWeight_le_witness s B 0 0
  · apply le_ciInf
    intro v
    rw [inner_zero_left,mul_zero,sub_zero,Real.exp_le_exp]
    apply le_add_of_nonneg_right
    exact mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem penalizedGaussianMass_pos (T : (Fin n → ℝ) ≃L[ℝ] E) {s : ℝ} (hs : 0<s)
    (B : Fin d → E) :
    0 < penalizedGaussianMass T s B := by
  apply (summable_penalizedWeight T hs B).tsum_pos (fun _ => penalizedWeight_nonneg _ _ _) 0
  rw [map_zero,penalizedWeight_at_zero]
  exact Real.exp_pos _

/-- The real span of the family `B`. -/
@[expose]
def familySpan (B : Fin d → E) : Submodule ℝ E := Submodule.span ℝ (Set.range B)

private lemma mem_familySpan_orthogonal (B : Fin d → E) (y : E) :
    y ∈ (familySpan B)ᗮ ↔ ∀i, ⟪B i,y⟫_ℝ=0 := by
  constructor
  · intro h i
    exact (Submodule.mem_orthogonal _ _).mp h _ (Submodule.subset_span (Set.mem_range_self i))
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    have hsub : familySpan B ≤ (ℝ ∙ y)ᗮ := by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i)
    exact fun _ hx => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hsub hx)

private lemma inner_zero_of_quad_zero_of_positive {s : ℝ} (B : Fin d → E) {x y : E}
    (hp : 0<penalizedWeight s B x) (hq : familyQuadratic B y=0) : ⟪x,y⟫_ℝ=0 := by
  by_contra hn
  let p := penalizedWeight s B x
  let t := (-2*Real.pi*s^2*familyTrace B-Real.log p+1)/(2*Real.pi*⟪x,y⟫_ℝ)
  have hzero : familyQuadratic B (t • y)=0 := by
    apply (familyQuadratic_eq_zero_iff B _).mpr
    intro i
    rw [real_inner_smul_right,(familyQuadratic_eq_zero_iff B y).mp hq i,mul_zero]
  have h := penalizedWeight_le_witness s B x (t • y)
  rw [hzero,mul_zero,add_zero,real_inner_smul_right] at h
  have hh : -2*Real.pi*s^2*familyTrace B-2*Real.pi*(t*⟪x,y⟫_ℝ) = Real.log p-1 := by
    dsimp only [t]; field_simp [Real.pi_ne_zero,hn]; ring
  rw [hh] at h
  have he := Real.exp_lt_exp.mpr (show Real.log p-1 < Real.log p by linarith)
  rw [Real.exp_log hp] at he
  exact (not_lt_of_ge h) he

/-- A point of positive penalized weight for `B` lies in the span of `B`. -/
theorem mem_familySpan_of_penalizedWeight_pos [FiniteDimensional ℝ E]
    {s : ℝ} (B : Fin d → E) {x : E} (hp : 0<penalizedWeight s B x) : x ∈ familySpan B := by
  rw [← (familySpan B).orthogonal_orthogonal]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  exact inner_zero_of_quad_zero_of_positive B hp ((familyQuadratic_eq_zero_iff B y).mpr
    ((mem_familySpan_orthogonal B y).mp hy))

/-- At a maximizer `B`, the lattice points in the span of `B` span it over `ℝ`. -/
theorem maximizer_familySpan_rational [FiniteDimensional ℝ E]
    (T : (Fin n → ℝ) ≃L[ℝ] E) {s : ℝ} (hs : 0<s) (B : Fin d → E)
    (hbest : ∀ B' : Fin d → E, penalizedGaussianMass T s B' ≤ penalizedGaussianMass T s B) :
    Submodule.span ℝ (Set.range (basisIntegerMap T) ∩ (familySpan B : Set E)) = familySpan B := by
  let U := Submodule.span ℝ (Set.range (basisIntegerMap T) ∩ (familySpan B : Set E))
  have hUV : U ≤ familySpan B := Submodule.span_le.mpr Set.inter_subset_right
  apply le_antisymm hUV
  have horth : Uᗮ ≤ (familySpan B)ᗮ := by
    intro y hy
    have hzero (z : Fin n → ℤ) : penalizedWeight s B (basisIntegerMap T z) *
        ⟪basisIntegerMap T z,y⟫_ℝ^2 = 0 := by
      rcases eq_or_lt_of_le (penalizedWeight_nonneg s B (basisIntegerMap T z)) with hz|hz
      · simp [←hz]
      · have hmem : basisIntegerMap T z ∈ U := Submodule.subset_span
          ⟨Set.mem_range_self z,mem_familySpan_of_penalizedWeight_pos B hz⟩
        rw [(Submodule.mem_orthogonal _ _).mp hy _ hmem]
        ring
    have hsecond := maximizer_centered_second_ge T hs B hbest y
    simp only [hzero,tsum_zero] at hsecond
    have hθ := penalizedGaussianMass_pos T hs B
    have hop : familyOperator B y=0 := by
      by_contra hn
      exact (not_lt_of_ge hsecond) (mul_pos (mul_pos (by positivity)
        (sq_pos_of_pos (norm_pos_iff.mpr hn))) hθ)
    have hq : familyQuadratic B y = 0 := by rw [←familyOperator_inner_self,hop,inner_zero_left]
    exact (mem_familySpan_orthogonal B y).mpr ((familyQuadratic_eq_zero_iff B y).mp hq)
  have h := Submodule.orthogonal_le horth
  simpa only [Submodule.orthogonal_orthogonal] using h

end HadamardCount.LatticePoints

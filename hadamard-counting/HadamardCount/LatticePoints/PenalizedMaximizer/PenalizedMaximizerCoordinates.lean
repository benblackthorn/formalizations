/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerRational
public import HadamardCount.LatticePoints.Gaussian.FamilyOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerCovariance

/-!
# Whitening coordinates on the span of a family

On the span of `B`, the restriction `familyOperatorOnSpan B` of `familyOperator B` is
invertible. Its inverse followed by the coefficient map `x ↦ (⟨B_i, x⟩)_i` gives the
coordinates `familyWhitener B`,
in which the penalized weight of a point of the span is `e^{-2πs² familyTrace B}` times the
standard Gaussian `e^{-π‖familyWhitener B x‖²}`.
-/

public section

noncomputable section
open Set Module
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

theorem familyOperator_mem_familySpan (B : Fin d → E) (y : E) : familyOperator B y ∈ familySpan B :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The restriction of `familyOperator B` as an endomorphism of `familySpan B`. -/
@[expose]
def familyOperatorOnSpan (B : Fin d → E) : familySpan B →ₗ[ℝ] familySpan B where
  toFun y := ⟨familyOperator B y,familyOperator_mem_familySpan B y⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [familyOperator,Submodule.coe_add,inner_add_right,add_smul,Finset.sum_add_distrib]
  map_smul' c y := by
    apply Subtype.ext
    simp only [familyOperator, Submodule.coe_smul_of_tower, real_inner_smul_right,
      mul_smul, Finset.smul_sum]
    rfl

theorem familyOperatorOnSpan_injective (B : Fin d →
    E) : Function.Injective (familyOperatorOnSpan B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hop : familyOperator B x=0 := congrArg Subtype.val hx
  have hq : familyQuadratic B x=0 := by rw [←familyOperator_inner_self,hop,inner_zero_left]
  have hzero := (familyQuadratic_eq_zero_iff B x).mp hq
  have horth : (familySpan B) ≤ (ℝ ∙ (x:E))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hzero i)
  apply Subtype.ext
  have he := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (horth x.property)
  exact inner_self_eq_zero.mp he

theorem penalizedWeight_at_familyOperator (s : ℝ) (B : Fin d → E) (y : E) :
    penalizedWeight s B (familyOperator B y) =
      Real.exp (-2*Real.pi*s^2*familyTrace B)*Real.exp (-Real.pi*familyQuadratic B y) := by
  rw [←Real.exp_add]
  apply le_antisymm
  · refine (penalizedWeight_le_witness s B (familyOperator B y) y).trans_eq ?_
    rw [familyOperator_inner_self]; congr 1; ring
  · apply le_ciInf
    intro v
    rw [Real.exp_le_exp]
    have hq : 0 ≤ familyQuadratic B (v-(1:ℝ) • y) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [familyQuadratic_along] at hq
    nlinarith [mul_nonneg Real.pi_pos.le hq]

/-- The inner-product coordinate map sending `x ∈ familySpan B` to `(⟪B i, x⟫)_i`. -/
@[expose]
def familyCoeffs (B : Fin d → E) : familySpan B →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := (WithLp.equiv 2 _).symm (fun i => ⟪B i,(x:E)⟫_ℝ)
  map_add' x y := by ext i; exact inner_add_right _ _ _
  map_smul' c y := by ext i; exact real_inner_smul_right _ _ _

theorem familyCoeffs_inner (B : Fin d → E) (x y : familySpan B) :
    ⟪familyCoeffs B x,familyCoeffs B y⟫_ℝ = ⟪familyOperator B x,(y:E)⟫_ℝ := by
  rw [PiLp.inner_apply,familyOperator_inner]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪⟪B i,(x:E)⟫_ℝ,⟪B i,(y:E)⟫_ℝ⟫_ℝ = _
  change ⟪B i,(y:E)⟫_ℝ * ⟪B i,(x:E)⟫_ℝ = _; ring

theorem familyCoeffs_injective (B : Fin d → E) : Function.Injective (familyCoeffs B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply familyOperatorOnSpan_injective B
  rw [map_zero]
  apply Subtype.ext
  apply familyOperator_zero_of_familyQuadratic_zero
  rw [←familyOperator_inner_self, ←familyCoeffs_inner B x x,hx,inner_zero_left]

variable [FiniteDimensional ℝ E]

/-- `familyOperatorOnSpan B` upgraded to a continuous linear equivalence on `familySpan B`. -/
@[expose]
def familyOperatorOnSpanEquiv (B : Fin d → E) : familySpan B ≃L[ℝ] familySpan B :=
  (LinearEquiv.ofBijective (familyOperatorOnSpan B)
    ⟨familyOperatorOnSpan_injective B,
      LinearMap.injective_iff_surjective.mp
        (familyOperatorOnSpan_injective B)⟩).toContinuousLinearEquiv

/-- `familyCoeffs B` upgraded to a continuous linear equivalence onto its range. -/
@[expose]
def familyCoeffEquiv (B : Fin d → E) :
    familySpan B ≃L[ℝ] LinearMap.range (familyCoeffs B) :=
  (LinearEquiv.ofBijective (familyCoeffs B).rangeRestrict
    ⟨fun _ _ he => familyCoeffs_injective B (congrArg Subtype.val he),fun y =>
      let ⟨x,hx⟩ := y.property
      ⟨x,Subtype.ext hx⟩⟩).toContinuousLinearEquiv

/-- The whitening equivalence on `familySpan B` factoring `familyOperatorOnSpan B` through
`familyCoeffs B`. -/
@[expose]
def familyWhitener (B : Fin d → E) :
    familySpan B ≃L[ℝ] LinearMap.range (familyCoeffs B) :=
  (familyOperatorOnSpanEquiv B).symm.trans (familyCoeffEquiv B)

theorem familyOperatorOnSpanEquiv_symm_apply (B : Fin d → E) (x : familySpan B) :
    familyOperator B ((familyOperatorOnSpanEquiv B).symm x : familySpan B) = (x:E) :=
  congrArg Subtype.val ((familyOperatorOnSpanEquiv B).apply_symm_apply x)

theorem familyWhitener_inner (B : Fin d → E) (x y : familySpan B) :
    ⟪familyWhitener B x,familyWhitener B y⟫_ℝ =
      ⟪(x:E),((familyOperatorOnSpanEquiv B).symm y : familySpan B)⟫_ℝ := by
  change ⟪familyCoeffs B ((familyOperatorOnSpanEquiv B).symm x),
    familyCoeffs B ((familyOperatorOnSpanEquiv B).symm y)⟫_ℝ = _
  rw [familyCoeffs_inner,familyOperatorOnSpanEquiv_symm_apply]

/-- At a point `x` of the span of `B`, the penalized weight is
`e^{-2πs² familyTrace B} e^{-π‖familyWhitener B x‖²}`. -/
theorem penalizedWeight_eq_whitened (s : ℝ) (B : Fin d → E) (x : familySpan B) :
    penalizedWeight s B (x:E) =
      Real.exp (-2*Real.pi*s^2*familyTrace B)*Real.exp (-Real.pi*‖familyWhitener B x‖^2) := by
  let y := (familyOperatorOnSpanEquiv B).symm x
  have hw : familyOperator B (y:E) = (x:E) := familyOperatorOnSpanEquiv_symm_apply B x
  have hq : familyQuadratic B y = ‖familyWhitener B x‖^2 := by
    rw [←familyOperator_inner_self,hw,←real_inner_self_eq_norm_sq,familyWhitener_inner]
  rw [←hw,penalizedWeight_at_familyOperator,hq]

end HadamardCount.LatticePoints

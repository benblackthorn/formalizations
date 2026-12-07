/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerExistence
public import Mathlib.Algebra.Module.ZLattice.Basic
import HadamardCount.LatticePoints.Gaussian.IsotropicMassBound

/-!
# A nonzero maximizer of the penalized Gaussian mass

The zero family has penalized Gaussian mass one. For `t > 0`, the isotropic point
`isotropicPoint b t` has mass `e^{-2πs² dt}` times the Gaussian mass at precision `π/t`.
For a lattice of covolume at most one in positive dimension and `s > 0` with
`2πe s² ≤ 1/2`, the penalized Gaussian mass has a nonzero maximizer of mass at least one
(`exists_penalized_maximizer_of_covolume`): if some family has mass above one, the maximum
is attained at a nonzero family, and otherwise the isotropic point at `t = e` attains it.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped Real InnerProductSpace Topology
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E)

private lemma penalizedWeight_zero (s : ℝ) {x : E} (hx : x ≠ 0) :
    penalizedWeight s (0 : Fin d → E) x = 0 := by
  let w := penalizedWeight s (0 : Fin d → E) x
  have hnn : 0 ≤ w := penalizedWeight_nonneg _ _ _
  by_contra h
  have hp : 0 < w := lt_of_le_of_ne hnn (Ne.symm h)
  let t := (1-Real.log w)/(2*Real.pi*‖x‖^2)
  have hn := penalizedWeight_le_witness s (0 : Fin d → E) x (t • x)
  have ht : -(2*Real.pi)*⟪x,t • x⟫_ℝ = Real.log w-1 := by
    rw [real_inner_smul_self_right]
    dsimp [t]
    field_simp [Real.pi_ne_zero,norm_ne_zero_iff.mpr hx]; ring
  change w ≤ _ at hn
  simp only [familyTrace,Pi.zero_apply,norm_zero,familyQuadratic,inner_zero_left] at hn
  have hzero : (∑ _i:Fin d, (0:ℝ)^2)=0 := by simp
  rw [hzero, mul_zero, mul_zero, add_zero, zero_sub] at hn
  have hrewrite : -(2*Real.pi*⟪x,t • x⟫_ℝ) = Real.log w-1 := by linarith [ht]
  rw [hrewrite] at hn
  have hc := Real.exp_lt_exp.mpr (show Real.log w-1 < Real.log w by linarith)
  rw [Real.exp_log hp] at hc
  linarith

theorem penalizedGaussianMass_zero (s : ℝ) : penalizedGaussianMass T s (0 : Fin d → E) = 1 := by
  unfold penalizedGaussianMass
  rw [tsum_eq_single (0 : Fin n → ℤ)]
  · simp [map_zero,penalizedWeight,familyTrace,familyQuadratic]
  · intro z hz
    exact penalizedWeight_zero _ (fun he =>
      hz (basisIntegerMap_injective T (he.trans (basisIntegerMap T).map_zero.symm)))

/-- The isotropic point: `√t` times the orthonormal basis `b`. -/
@[expose]
def isotropicPoint (b : OrthonormalBasis (Fin d) ℝ E) (t : ℝ) (i : Fin d) : E := Real.sqrt t • b i

private lemma isotropicPoint_familyTrace (b : OrthonormalBasis (Fin d) ℝ E) {t : ℝ} (ht : 0<t) :
    familyTrace (isotropicPoint b t) = d*t := by
  simp only [familyTrace,isotropicPoint,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    b.norm_eq_one,mul_one,
    Real.sq_sqrt ht.le,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma isotropicPoint_familyQuadratic (b : OrthonormalBasis (Fin d) ℝ E) {t : ℝ} (ht : 0<t)
    (y : E) :
    familyQuadratic (isotropicPoint b t) y = t*‖y‖^2 := by
  simp only [familyQuadratic, isotropicPoint, real_inner_smul_left, mul_pow,
    Real.sq_sqrt ht.le, ← Finset.mul_sum]
  exact congrArg (fun r : ℝ => t * r) (b.sum_sq_inner_right y)

private theorem penalizedWeight_iso (b : OrthonormalBasis (Fin d) ℝ E) {t : ℝ} (ht : 0<t)
    (s : ℝ) (x : E) : penalizedWeight s (isotropicPoint b t) x =
      Real.exp (-2*Real.pi*s^2*(d*t)) * Real.exp (-(Real.pi/t)*‖x‖^2) := by
  rw [← Real.exp_add]
  apply le_antisymm
  · refine (penalizedWeight_le_witness s (isotropicPoint b t) x (t⁻¹ • x)).trans_eq ?_
    rw [isotropicPoint_familyTrace b ht,isotropicPoint_familyQuadratic b ht,
      real_inner_smul_self_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow]
    congr 1
    field_simp [ht.ne']; ring
  · apply le_ciInf
    intro y
    rw [isotropicPoint_familyTrace b ht,isotropicPoint_familyQuadratic b ht,Real.exp_le_exp]
    have h := sq_nonneg ‖x-t • y‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h
    have hq : -(‖x‖^2/t) ≤ -2*⟪x,y⟫_ℝ + t*‖y‖^2 := by
      rw [← neg_div]; apply (div_le_iff₀ ht).mpr; nlinarith
    have hq' := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
    have hpi_eq : Real.pi / t * ‖x‖ ^ 2 = Real.pi * (‖x‖ ^ 2 / t) := by ring
    linarith

theorem penalizedGaussianMass_iso (b : OrthonormalBasis (Fin d) ℝ E) {t : ℝ} (ht : 0<t) (s : ℝ) :
    penalizedGaussianMass T s (isotropicPoint b t) =
    Real.exp (-2*Real.pi*s^2*(d*t)) * basisGaussianMass T (Real.pi/t) 0 := by
  simp only [penalizedGaussianMass, penalizedWeight_iso b ht,
    tsum_mul_left, basisGaussianMass, add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a lattice of covolume at most one in positive dimension, and `s > 0` with
`2πe s² ≤ 1/2`, the penalized Gaussian mass has a nonzero maximizer, of mass at least one.
If no family has mass above one, the isotropic point, `√e` times an orthonormal basis, has
mass at least one and attains the maximum. -/
theorem exists_penalized_maximizer_of_covolume (b : Basis (Fin n) ℝ E)
    (hcovol : volume (ZSpan.fundamentalDomain b) ≤ 1) (hpos : 0 < finrank ℝ E)
    {s : ℝ} (hs : 0 < s) (hscale : 2*Real.pi*s^2*Real.exp 1 ≤ 1/2) :
    ∃ B : Fin (finrank ℝ E) → E, B ≠ 0 ∧ 1 ≤ penalizedGaussianMass b.equivFunL.symm s B ∧
      ∀ V : Fin (finrank ℝ E) → E, penalizedGaussianMass b.equivFunL.symm s V ≤
        penalizedGaussianMass b.equivFunL.symm s B := by
  let O := stdOrthonormalBasis ℝ E
  let A := isotropicPoint O (Real.exp 1)
  let m : ℝ := finrank ℝ E
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast hpos
  have htrial : 1 ≤ penalizedGaussianMass b.equivFunL.symm s A := by
    rw [show A=isotropicPoint O (Real.exp 1) from rfl,
      penalizedGaussianMass_iso _ _ (Real.exp_pos _) s]
    have h := (Real.le_log_iff_exp_le (basisGaussianMass_pos b.equivFunL.symm (Real.pi/Real.exp 1)
      (by positivity) 0)).mp (basisGaussian_exp_isotropic b hcovol)
    change 1 ≤ Real.exp (-2*Real.pi*s^2*(m*Real.exp 1)) * _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.one_le_exp_iff]
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hscale)]
  by_cases he : ∃ C : Fin (finrank ℝ E) → E, 1 < penalizedGaussianMass b.equivFunL.symm s C
  · obtain ⟨C, hC⟩ := he
    obtain ⟨B, hB, hmB⟩ := penalizedGaussianMass_attains_of_isotropic _ s hs C hC
    refine ⟨B, ?_, hB.le, hmB⟩
    intro h0
    rw [h0, penalizedGaussianMass_zero] at hB
    exact lt_irrefl _ hB
  · have hA : A ≠ 0 := by
      intro hh
      let i : Fin (finrank ℝ E) := ⟨0, hpos⟩
      have hi := congrFun hh i
      change Real.sqrt (Real.exp 1) • O i = 0 at hi
      exact (smul_ne_zero (Real.sqrt_pos.2 (Real.exp_pos 1)).ne'
        (O.orthonormal.ne_zero i)) hi
    exact ⟨A, hA, htrial, fun C => (le_of_not_gt (fun hc => he ⟨C, hc⟩)).trans htrial⟩

end HadamardCount.LatticePoints

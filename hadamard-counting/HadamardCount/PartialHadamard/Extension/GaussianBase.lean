/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.ConvexExtensionMeasure
public import Mathlib.Probability.Moments.MGFAnalytic
import Submission.Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# Isotropic Gaussian measures

For `m > 0`, the Gaussian weight `e^(-(m/2) ‖x‖²)` on `ℝ^k` has integral `(2π/m)^(k/2)`
and normalizes to the probability measure `N(0, m⁻¹ I)`. A translation gives its moment
generating function. Its derivatives give the fourth moment of a linear function. Also
`E[e^(-W)] ≥ e^(-b)` for an integrable `W ≥ 0` with `E[W] ≤ b`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-- The Gaussian weight `e^(-(m/2) ‖x‖²)`. -/
@[expose]
noncomputable def isotropicGaussianWeight {k : ℕ} (m : ℝ) (x : ExtensionSpace k) : ℝ :=
  Real.exp (-(m/2)*‖x‖^2)

/-- `(2π/m)^(k/2)`, the integral of the Gaussian weight over `ℝ^k` for `m > 0`. -/
@[expose]
noncomputable def isotropicGaussianIntegral (k : ℕ) (m : ℝ) : ℝ :=
  (2*Real.pi/m)^((k:ℝ)/2)

/-- For `m > 0`, the density of `N(0, m⁻¹ I)`. -/
@[expose]
noncomputable def isotropicGaussianDensity {k : ℕ} (m : ℝ) (x : ExtensionSpace k) : ℝ :=
  isotropicGaussianWeight m x / isotropicGaussianIntegral k m

/-- For `m > 0`, the isotropic Gaussian probability measure with
covariance `m⁻¹ I` and density relative to Lebesgue measure. -/
@[expose]
noncomputable def isotropicGaussian (k : ℕ) (m : ℝ) : Measure (ExtensionSpace k) :=
  volume.withDensity (fun x => ENNReal.ofReal (isotropicGaussianDensity m x))

theorem isotropicGaussianIntegral_pos (k : ℕ) {m : ℝ} (hm : 0 < m) :
    0 < isotropicGaussianIntegral k m := by
  unfold isotropicGaussianIntegral
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem isotropicGaussianWeight_integrable (k : ℕ) {m : ℝ} (hm : 0 < m) :
    Integrable (isotropicGaussianWeight (k := k) m) :=
  Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm (m/2) (by positivity)

theorem integral_isotropicGaussianWeight (k : ℕ) {m : ℝ} (hm : 0 < m) :
    (∫ x : ExtensionSpace k, isotropicGaussianWeight m x) = isotropicGaussianIntegral k m := by
  unfold isotropicGaussianWeight isotropicGaussianIntegral
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < m/2)]
  rw [show Real.pi/(m/2) = 2*Real.pi/m by ring]
  simp

private theorem isotropicGaussianDensity_integral_eq_one (k : ℕ) {m : ℝ} (hm : 0 < m) :
    (∫ x : ExtensionSpace k, isotropicGaussianDensity m x) = 1 := by
  change (∫ x : ExtensionSpace k, isotropicGaussianWeight m x / isotropicGaussianIntegral k m) = 1
  rw [integral_div, integral_isotropicGaussianWeight k hm,
    div_self (isotropicGaussianIntegral_pos k hm).ne']

theorem isotropicGaussian_probability (k : ℕ) {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (isotropicGaussian k m) := by
  have hMass := isotropicGaussianIntegral_pos k hm
  have hi : Integrable (isotropicGaussianDensity (k := k) m) :=
    (isotropicGaussianWeight_integrable k hm).div_const (isotropicGaussianIntegral k m)
  constructor
  unfold isotropicGaussian
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
      div_nonneg (Real.exp_nonneg _) hMass.le), isotropicGaussianDensity_integral_eq_one k hm,
        ENNReal.ofReal_one]

private theorem isotropicGaussianDensity_continuous (k : ℕ) (m : ℝ) :
    Continuous (isotropicGaussianDensity (k := k) m) := by
  unfold isotropicGaussianDensity isotropicGaussianWeight
  fun_prop

private theorem isotropicGaussianDensity_nonneg {k : ℕ} {m : ℝ} (hm : 0 < m)
    (x : ExtensionSpace k) : 0 ≤ isotropicGaussianDensity m x :=
  div_nonneg (Real.exp_nonneg _) (isotropicGaussianIntegral_pos k hm).le

private theorem isotropicGaussianDensity_toReal {k : ℕ} {m : ℝ} (hm : 0 < m)
    (x : ExtensionSpace k) :
    (ENNReal.ofReal (isotropicGaussianDensity m x)).toReal = isotropicGaussianDensity m x :=
  ENNReal.toReal_ofReal (isotropicGaussianDensity_nonneg hm x)

theorem isotropicGaussian_integral_eq_weight (k : ℕ) {m : ℝ} (hm : 0 < m)
    (f : ExtensionSpace k → ℝ) :
    (∫ x, f x ∂isotropicGaussian k m) =
      (∫ x, isotropicGaussianWeight m x * f x) / isotropicGaussianIntegral k m := by
  unfold isotropicGaussian
  rw [integral_withDensity_eq_integral_toReal_smul
    (by exact (isotropicGaussianDensity_continuous k m).measurable.ennreal_ofReal) (by simp)]
  simp only [isotropicGaussianDensity_toReal hm, smul_eq_mul]
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => div_mul_eq_mul_div _ _ _

private theorem gaussian_tilt_eq_translate {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u x : ExtensionSpace k) (t : ℝ) :
    isotropicGaussianDensity m x * Real.exp (t * ⟪u,x⟫_ℝ) =
      Real.exp ((‖u‖^2/(2*m))*t^2) * isotropicGaussianDensity m (x-(t/m) • u) := by
  have hEq : -(m/2)*‖x‖^2+t*⟪u,x⟫_ℝ =
      (‖u‖^2/(2*m))*t^2 + (-(m/2))*‖x-(t/m) • u‖^2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm x u]
    field_simp [hm.ne']
    ring
  unfold isotropicGaussianDensity isotropicGaussianWeight
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, hEq]

private theorem gaussian_integrable_tilt {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : ExtensionSpace k) (t : ℝ) :
    Integrable (fun x => Real.exp (t*⟪u,x⟫_ℝ)) (isotropicGaussian k m) := by
  unfold isotropicGaussian
  have hMeas :
      Measurable (fun x : ExtensionSpace k => ENNReal.ofReal (isotropicGaussianDensity m x)) :=
    (isotropicGaussianDensity_continuous k m).measurable.ennreal_ofReal
  have hFin : ∀ᵐ x ∂(volume : Measure (ExtensionSpace k)),
      ENNReal.ofReal (isotropicGaussianDensity m x) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  refine (integrable_withDensity_iff_integrable_smul' hMeas hFin).2 ?_
  simp only [isotropicGaussianDensity_toReal hm, smul_eq_mul]
  simp_rw [gaussian_tilt_eq_translate hm]
  have hD : Integrable (isotropicGaussianDensity (k := k) m) :=
    (isotropicGaussianWeight_integrable k hm).div_const (isotropicGaussianIntegral k m)
  exact (hD.comp_sub_right ((t/m) • u)).const_mul _

/-- The moment generating function of `N(0, m⁻¹ I)`, by a translation of Lebesgue measure. -/
theorem isotropicGaussian_mgf {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : ExtensionSpace k) (t : ℝ) :
    mgf (fun x => ⟪u,x⟫_ℝ) (isotropicGaussian k m) t =
      Real.exp ((‖u‖^2/(2*m))*t^2) := by
  unfold mgf isotropicGaussian
  rw [integral_withDensity_eq_integral_toReal_smul
    (by exact (isotropicGaussianDensity_continuous k m).measurable.ennreal_ofReal) (by simp)]
  simp only [isotropicGaussianDensity_toReal hm, smul_eq_mul]
  simp_rw [gaussian_tilt_eq_translate hm]
  rw [integral_const_mul]
  have hTrans :
      (∫ x, isotropicGaussianDensity m (x-(t/m) • u)) =
        ∫ x : ExtensionSpace k, isotropicGaussianDensity m x := by
    exact integral_sub_right_eq_self (μ := volume) (isotropicGaussianDensity m) ((t/m) • u)
  rw [hTrans, isotropicGaussianDensity_integral_eq_one k hm, mul_one]

private theorem fourth_deriv_exp_sq (a : ℝ) :
    iteratedDeriv 4 (fun x : ℝ => Real.exp (a*x^2)) 0 = 12*a^2 := by
  let f (x : ℝ) := Real.exp (a*x^2)
  have hf (x : ℝ) : HasDerivAt f (2*a*x*f x) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul a).exp
    change HasDerivAt f _ x at h
    convert h using 1
    simp [f, Pi.pow_apply]
    ring
  have h1 : deriv f = fun x => 2*a*x*f x := funext fun x => (hf x).deriv
  have h2 : deriv (fun x => 2*a*x*f x) = fun x => (2*a+4*a^2*x^2)*f x := by
    funext x
    have h := (((hasDerivAt_id x).const_mul (2*a)).mul (hf x))
    change HasDerivAt (fun y => 2*a*y*f y) _ x at h
    refine h.deriv.trans ?_
    simp
    ring
  have h3 : deriv (fun x => (2*a+4*a^2*x^2)*f x) =
      fun x => (12*a^2*x+8*a^3*x^3)*f x := by
    funext x
    have h := ((((hasDerivAt_id x).pow 2).const_mul (4*a^2)).const_add (2*a)).mul (hf x)
    change HasDerivAt (fun y => (2*a+4*a^2*y^2)*f y) _ x at h
    refine h.deriv.trans ?_
    simp [Pi.pow_apply]
    ring
  have h4 : deriv (fun x => (12*a^2*x+8*a^3*x^3)*f x) =
      fun x => (12*a^2+48*a^3*x^2+16*a^4*x^4)*f x := by
    funext x
    have h := (((hasDerivAt_id x).const_mul (12*a^2)).add
      (((hasDerivAt_id x).pow 3).const_mul (8*a^3))).mul (hf x)
    change HasDerivAt (fun y => (12*a^2*y+8*a^3*y^3)*f y) _ x at h
    refine h.deriv.trans ?_
    simp [Pi.pow_apply]
    ring
  change iteratedDeriv (3+1) f 0 = _
  rw [iteratedDeriv_succ, show (3:ℕ)=2+1 by decide, iteratedDeriv_succ,
    show (2:ℕ)=1+1 by decide, iteratedDeriv_succ, show (1:ℕ)=0+1 by decide,
    iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3, h4]
  simp [f]

/-- The fourth moment of `⟨u, x⟩` under `N(0, m⁻¹ I)`, from the derivatives of the moment
generating function. -/
theorem isotropicGaussian_fourth_moment {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : ExtensionSpace k) :
    (∫ x, (⟪u,x⟫_ℝ)^4 ∂isotropicGaussian k m) = 3*(‖u‖^2/m)^2 := by
  let X := fun x : ExtensionSpace k => ⟪u,x⟫_ℝ
  let M := isotropicGaussian k m
  have hS : integrableExpSet X M = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact gaussian_integrable_tilt hm u t
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X M) := by simp [hS]
  have hmgf : mgf X M = fun t => Real.exp ((‖u‖^2/(2*m))*t^2) :=
    funext fun t => isotropicGaussian_mgf hm u t
  change (∫ x, (X x)^4 ∂M) = _
  have hD := iteratedDeriv_mgf_zero h0 4
  simp only [Pi.pow_apply] at hD
  rw [← hD, hmgf, fourth_deriv_exp_sq]
  ring

theorem isotropicGaussian_projection_integrable_pow {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : ExtensionSpace k) (p : ℕ) :
    Integrable (fun x => (⟪u,x⟫_ℝ)^p) (isotropicGaussian k m) := by
  let X := fun x : ExtensionSpace k => ⟪u,x⟫_ℝ
  let M := isotropicGaussian k m
  have hS : integrableExpSet X M = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact gaussian_integrable_tilt hm u t
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X M) := by simp [hS]
  exact integrable_pow_of_mem_interior_integrableExpSet h0 p

/-- Under a probability measure, if `W` is integrable, nonnegative almost everywhere and has
mean at most `b`, then `E[e^(-W)] ≥ e^(-b)`. -/
theorem exp_neg_le_integral_of_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} (hi : Integrable W μ)
    (hW : ∀ᵐ x ∂μ, 0 ≤ W x) {b : ℝ} (hb : (∫ x, W x ∂μ) ≤ b) :
    Real.exp (-b) ≤ ∫ x, Real.exp (-W x) ∂μ := by
  have hExp : Integrable (fun x => Real.exp (-W x)) μ := by
    apply (integrable_const (1:ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hi.aestronglyMeasurable.neg)
    filter_upwards [hW] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hAFF : Integrable (fun x => Real.exp (-b)*(1+b-W x)) μ :=
    ((integrable_const (1+b)).sub hi).const_mul _
  have hpoint (x : Ω) : Real.exp (-b)*(1+b-W x) ≤ Real.exp (-W x) := by
    calc
      _ ≤ Real.exp (-b)*Real.exp (b-W x) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b-W x)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hh := integral_mono hAFF hExp hpoint
  rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_const] at hh
  have hn := mul_le_mul_of_nonneg_left (show 1 ≤ 1+b-∫ x, W x ∂μ by linarith)
    (Real.exp_nonneg (-b))
  simpa using hn.trans (by simpa using hh)

end HadamardCount.PartialHadamard

/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Submission.Commons.Analysis.Convex.prekopa_leindler_inequality
import Submission.Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm

/-!
# The subgaussian bound for even strongly log-concave densities

Let `f` be an even positive measurable density of mass one and let `α > 0`.
If `W(x) = -log f(x) - (α/2)‖x‖²` is convex, then `E[e^{t⟨u,Y⟩}] ≤ e^{t²‖u‖²/(2α)}`
for `Y` with density `f`, every `u` and every real `t`.
Completing the square gives the moment as `e^{t²‖u‖²/(2α)}` times the integral of
`e^{-W(x)} e^{-(α/2)‖x-(t/α)u‖²}`. The midpoint Prékopa–Leindler inequality
bounds this integral by the centred integral, which equals one.
The proof of Proposition 2.3 uses this bound with `α = 2π/e`. The Lean proof
of Lemma 4.2 uses it too.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped InnerProductSpace ENNReal

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sq_midpoint_le (x y : E) :
    ‖(1/2:ℝ) • x + (1/2:ℝ) • y‖^2 ≤ (1/2:ℝ)*‖x‖^2 + (1/2:ℝ)*‖y‖^2 := by
  have hxy : 0 ≤ ‖x‖^2 - 2*⟪x,y⟫_ℝ + ‖y‖^2 := by
    rw [←norm_sub_sq_real]
    exact sq_nonneg _
  rw [←smul_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow,norm_add_sq_real]
  nlinarith only [hxy]

/-- The midpoint Prékopa–Leindler inequality on a finite-dimensional real inner
product space. Let `F`, `G` and `H` be nonnegative functions integrable with respect to
volume. If `F(x)^{1/2} G(y)^{1/2} ≤ H((x + y)/2)` for all `x` and `y`, then
`(∫F)^{1/2} (∫G)^{1/2} ≤ ∫H`. The proof transports the inequality on Euclidean space
through an orthonormal basis, which preserves volume. -/
theorem prekopa_midpoint_euclidean (F G H : E → ℝ)
    (Fnonneg : ∀ x, 0 ≤ F x) (Gnonneg : ∀ x, 0 ≤ G x) (Hnonneg : ∀ x, 0 ≤ H x)
    (hF : Integrable F) (hG : Integrable G) (hH : Integrable H)
    (hp : ∀ x y, F x^(1/2:ℝ)*G y^(1/2:ℝ) ≤ H ((1/2:ℝ) • x + (1/2:ℝ) • y)) :
    (∫ x, F x)^(1/2:ℝ)*(∫ x, G x)^(1/2:ℝ) ≤ ∫ x, H x := by
  let b := stdOrthonormalBasis ℝ E
  let e := b.measurableEquiv.symm
  have he : MeasurePreserving e := b.measurePreserving_measurableEquiv.symm
  have hF' : Integrable (F ∘ e) := he.integrable_comp_of_integrable hF
  have hG' : Integrable (G ∘ e) := he.integrable_comp_of_integrable hG
  have hH' : Integrable (H ∘ e) := he.integrable_comp_of_integrable hH
  have hpoint (x y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      (F ∘ e) x^(1-(1/2):ℝ)*(G ∘ e) y^(1/2:ℝ) ≤
        (H ∘ e) ((1-(1/2):ℝ) • x + (1/2:ℝ) • y) := by
    rw [show (1:ℝ)-(1/2) = 1/2 by norm_num]
    change F (b.repr.symm x)^(1/2:ℝ)*G (b.repr.symm y)^(1/2:ℝ) ≤
      H (b.repr.symm ((1/2:ℝ) • x + (1/2:ℝ) • y))
    simp only [map_add,map_smul]
    exact hp (e x) (e y)
  have ht := Commons.Analysis.Convex.prekopa_leindler_inequality (F ∘ e) (G ∘ e) (H ∘ e)
    (1/2) (by norm_num) (by norm_num) (fun x => Fnonneg (e x))
    (fun x => Gnonneg (e x)) (fun x => Hnonneg (e x)) hF' hG' hH' hpoint
  simp only [show (1:ℝ)-(1/2)=1/2 by norm_num, Function.comp_def,
    he.integral_comp' F, he.integral_comp' G, he.integral_comp' H] at ht
  exact ht

/-- Let `f` be an even positive measurable density of mass one, `α > 0`, and
`-log f - (α/2)‖x‖²` convex. For the measure with density `f`, every `e^{t⟨u,x⟩}` is
integrable, with integral at most `e^{t²‖u‖²/(2α)}`. -/
theorem evenStrongLogConcave_mgf (f : E → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (heven : ∀ x, f (-x) = f x)
    (hmass : (∫ x, f x) = 1) (α : ℝ) (hα : 0 < α)
    (hconv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α/2)*‖x‖^2)) :
    ∀ (u : E) (t : ℝ),
      Integrable (fun x => Real.exp (t*⟪u,x⟫_ℝ))
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
      (∫ x, Real.exp (t*⟪u,x⟫_ℝ) ∂volume.withDensity (fun x => ENNReal.ofReal (f x))) ≤
        Real.exp (α⁻¹*t^2*‖u‖^2/2) := by
  let W (x : E) := -Real.log (f x) - (α/2)*‖x‖^2
  let k (a x : E) := Real.exp (-W x - (α/2)*‖x-a‖^2)
  have hWm : Measurable W := by
    dsimp only [W]
    exact (Real.measurable_log.comp hf).neg.sub
      (measurable_const.mul (continuous_norm.measurable.pow_const (2:ℕ)))
  have hWeven (x : E) : W (-x) = W x := by simp only [W,heven,norm_neg]
  have hWmid (x y : E) :
      W ((1/2:ℝ) • x + (1/2:ℝ) • y) ≤ (W x)/2 + (W y)/2 := by
    have hh := hconv.2 (x := x) (y := y) (Set.mem_univ _) (Set.mem_univ _)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+(1/2)=1 by norm_num)
    change W _ ≤ (1/2:ℝ)*W x + (1/2:ℝ)*W y at hh
    linarith only [hh]
  have hWmin (x : E) : W 0 ≤ W x := by
    have hh := hWmid x (-x)
    rw [smul_neg, add_neg_cancel, hWeven] at hh
    linarith only [hh]
  have hkpos (a x : E) : 0 < k a x := Real.exp_pos _
  have hkI (a : E) : Integrable (k a) := by
    have hi : Integrable (fun x : E => Real.exp (-(α/2)*‖x‖^2)) :=
      Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm _ (half_pos hα)
    have hj : Integrable (fun x : E => Real.exp (-W 0)*Real.exp (-(α/2)*‖x-a‖^2)) :=
      (hi.comp_sub_right a).const_mul _
    refine hj.mono' ?_ (Filter.Eventually.of_forall (fun x => ?_))
    · have hq : Measurable (fun x : E => ‖x-a‖^2) :=
        (continuous_id.sub continuous_const).norm.measurable.pow_const (2:ℕ)
      exact (Real.measurable_exp.comp
        (hWm.neg.sub (measurable_const.mul hq))).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (hkpos a x).le,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hWmin x])
  have hk0 (x : E) : k 0 x = f x := by
    calc
      k 0 x = Real.exp (Real.log (f x)) := by
        dsimp only [k,W]
        rw [sub_zero]
        congr 1
        ring
      _ = f x := Real.exp_log (hpos x)
  have hkm (a : E) : (∫ x, k (-a) x) = ∫ x, k a x := by
    calc
      (∫ x, k (-a) x) = ∫ x, k a (-x) := by
        apply integral_congr_ae
        filter_upwards with x
        have heq : ‖(-x)-a‖ = ‖x-(-a)‖ := by
          rw [←norm_neg ((-x)-a)]
          congr 1
          abel
        simp only [k,hWeven,heq]
      _ = _ := integral_neg_eq_self (k a) volume
  have hmid (a x y : E) :
      (k a x)^(1/2:ℝ)*(k (-a) y)^(1/2:ℝ) ≤
        k 0 ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
    have hN := norm_sq_midpoint_le (x-a) (y-(-a))
    have hshift : (1/2:ℝ) • (x-a) + (1/2:ℝ) • (y-(-a)) =
        (1/2:ℝ) • x + (1/2:ℝ) • y := by module
    rw [hshift] at hN
    have hn := mul_le_mul_of_nonneg_left hN (half_pos hα).le
    have hw := hWmid x y
    dsimp only [k]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp,←Real.exp_add,Real.exp_le_exp,sub_zero]
    nlinarith only [hw,hn]
  have hmassk (a : E) : (∫ x, k a x) ≤ 1 := by
    have hp := prekopa_midpoint_euclidean (k a) (k (-a)) (k 0)
      (fun x => (hkpos a x).le) (fun x => (hkpos (-a) x).le) (fun x => (hkpos 0 x).le)
      (hkI a) (hkI (-a)) (hkI 0) (hmid a)
    have hz : 0 ≤ (∫ x, k a x) := integral_nonneg (fun x => (hkpos a x).le)
    rw [hkm] at hp
    simp only [←Real.sqrt_eq_rpow,←sq,Real.sq_sqrt hz,hk0,hmass] at hp
    exact hp
  intro u t
  let a := (t/α) • u
  let C := α⁻¹*t^2*‖u‖^2/2
  have hcomplete (x : E) : f x*Real.exp (t*⟪u,x⟫_ℝ) = Real.exp C*k a x := by
    calc
      _ = Real.exp (Real.log (f x) + t*⟪u,x⟫_ℝ) := by
        rw [Real.exp_add,Real.exp_log (hpos x)]
      _ = Real.exp (C + (-W x - (α/2)*‖x-a‖^2)) := by
        congr 1
        dsimp only [W,C,a]
        rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x u,norm_smul,
          Real.norm_eq_abs,mul_pow,sq_abs]
        field_simp [hα.ne']
        ring
      _ = _ := Real.exp_add _ _
  have I : Integrable (fun x => f x*Real.exp (t*⟪u,x⟫_ℝ)) :=
    ((hkI a).const_mul (Real.exp C)).congr (Filter.Eventually.of_forall
      (fun x => (hcomplete x).symm))
  have hdensity : Measurable (fun x => ENNReal.ofReal (f x)) := hf.ennreal_ofReal
  have hfinite : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (f x) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  constructor
  · apply (integrable_withDensity_iff hdensity hfinite).2
    simpa only [ENNReal.toReal_ofReal (hpos _).le,mul_comm] using I
  · rw [integral_withDensity_eq_integral_toReal_smul hdensity hfinite]
    simp only [ENNReal.toReal_ofReal (hpos _).le,smul_eq_mul,hcomplete,integral_const_mul]
    calc
      _ ≤ Real.exp C * 1 := mul_le_mul_of_nonneg_left (hmassk a) (Real.exp_pos _).le
      _ = _ := mul_one _

end HadamardCount.LatticePoints

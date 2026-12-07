/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An even convex extension of `-log cos`

`convexExtension x = x²/2 + R(|x|)`, where `R(r)` is the integral from `0` to `r` of the
function that equals `tan x - x` on `[0, π/4]` and increases with slope one beyond `π/4`.
It is even and convex, equals `-log cos x` for `|x| ≤ π/4`, and
`0 ≤ R(|x|) ≤ min(x²/2, x⁴/6)`. The proof of Lemma 4.2 builds its measures from it.
-/

public section

namespace HadamardCount.PartialHadamard

open Set
open MeasureTheory

/-- The bound `π/4` on the phases `|c_j · θ|` that defines the major region. -/
@[expose]
noncomputable def phaseBound : ℝ := Real.pi / 4

private theorem phaseBound_pos : 0 < phaseBound :=
  div_pos Real.pi_pos (by norm_num)

private theorem phaseBound_square : (1 : ℝ) ≤ 2 * phaseBound^2 := by
  unfold phaseBound
  nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr Real.pi_gt_three) Real.pi_pos]

/-- `tan x - x`. -/
@[expose]
noncomputable def tanResidual (x : ℝ) : ℝ := Real.tan x - x

private theorem phaseBound_cos_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    0 < Real.cos x := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [hx.1, Real.pi_pos]
  · exact hx.2.trans_lt (by unfold phaseBound; linarith [Real.pi_pos])

private theorem phaseBound_cos_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    (1 : ℝ)/2 ≤ Real.cos x^2 := by
  have h : 0 ≤ Real.cos (2*x) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [hx.1, Real.pi_pos]
    · have hh := hx.2
      unfold phaseBound at hh
      linarith
  rw [Real.cos_two_mul] at h
  linarith

private theorem hasDerivAt_tanResidual {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    HasDerivAt tanResidual (1 / Real.cos x^2 - 1) x :=
  (Real.hasDerivAt_tan (phaseBound_cos_pos hx).ne').sub (hasDerivAt_id x)

private theorem tanResidual_continuousOn :
    ContinuousOn tanResidual (Icc (0 : ℝ) phaseBound) :=
  fun _x hx => (hasDerivAt_tanResidual hx).continuousAt.continuousWithinAt

private theorem tanResidual_deriv_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    0 ≤ 1 / Real.cos x^2 - 1 ∧
    1 / Real.cos x^2 - 1 ≤ 1 ∧ 1 / Real.cos x^2 - 1 ≤ 2*x^2 := by
  have hp : 0 < Real.cos x^2 := sq_pos_of_pos (phaseBound_cos_pos hx)
  have hsc := Real.sin_sq_add_cos_sq x
  have he : 1 / Real.cos x^2 - 1 = Real.sin x^2 / Real.cos x^2 := by
    apply (eq_div_iff hp.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  rw [he]
  have hcs := phaseBound_cos_sq hx
  refine ⟨div_nonneg (sq_nonneg _) hp.le, ?_, ?_⟩
  · apply (div_le_iff₀ hp).2
    nlinarith
  · apply (div_le_iff₀ hp).2
    have hs := Real.sin_sq_le_sq (x := x)
    have hprod := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2*x^2 by positivity)
    nlinarith

private theorem tanResidual_mono : MonotoneOn tanResidual (Icc (0 : ℝ) phaseBound) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) tanResidual_continuousOn
    (fun _x hx => (hasDerivAt_tanResidual (interior_subset hx)).hasDerivWithinAt)
    (fun _x hx => (tanResidual_deriv_bounds (interior_subset hx)).1)

private theorem tanResidual_zero : tanResidual 0 = 0 := by
  simp [tanResidual]

private theorem tanResidual_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    0 ≤ tanResidual x ∧ tanResidual x ≤ x ∧ tanResidual x ≤ (2/3 : ℝ)*x^3 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) phaseBound := ⟨le_rfl, phaseBound_pos.le⟩
  have hlin : MonotoneOn (fun y : ℝ => y - tanResidual y) (Icc 0 phaseBound) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_id.continuousOn.sub tanResidual_continuousOn)
      (fun x hx => ((hasDerivAt_id x).sub
        (hasDerivAt_tanResidual (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (tanResidual_deriv_bounds (interior_subset hx)).2.1)
  have hcub : MonotoneOn (fun y : ℝ => (2/3 : ℝ)*y^3 - tanResidual y)
    (Icc 0 phaseBound) := by
    have hc : Continuous (fun y : ℝ => (2/3 : ℝ)*y^3) := by fun_prop
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y =>
      2*y^2 - (1 / Real.cos y^2 - 1)) (convex_Icc ..)
      (hc.continuousOn.sub tanResidual_continuousOn) ?_ ?_
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => (2/3:ℝ)*z^3) (2*y^2) y := by
        have he : (2:ℝ)*y^2 = (2/3:ℝ)*((3:ℝ)*y^2*1) := by ring
        rw [he]
        exact ((hasDerivAt_id y).pow 3).const_mul (2/3:ℝ)
      exact (hd.fun_sub (hasDerivAt_tanResidual (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      exact sub_nonneg.mpr (tanResidual_deriv_bounds (interior_subset hy)).2.2
  have hl := hlin h0 hx hx.1
  have hc := hcub h0 hx hx.1
  have hn := tanResidual_mono h0 hx hx.1
  simp only [tanResidual_zero, sub_zero, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero] at hl hc hn
  exact ⟨hn, sub_nonneg.mp hl, sub_nonneg.mp hc⟩

/-- `x` clamped to `[0, π/4]`. -/
@[expose]
noncomputable def convexExtensionClamp (x : ℝ) : ℝ :=
  max 0 (min x phaseBound)

private theorem convexExtensionClamp_mem (x : ℝ) : convexExtensionClamp x ∈ Icc 0 phaseBound :=
  ⟨le_max_left _ _, max_le phaseBound_pos.le (min_le_right _ _)⟩

private theorem convexExtensionClamp_mono : Monotone convexExtensionClamp :=
  fun _ _ h => max_le_max_left _ (min_le_min_right _ h)

private theorem convexExtensionClamp_continuous : Continuous convexExtensionClamp := by
  unfold convexExtensionClamp
  fun_prop

/-- The derivative of `R` on `[0, ∞)`: `tan x - x` on `[0, π/4]`, increasing with slope one
beyond `π/4`. -/
@[expose]
noncomputable def convexExtensionSlope (x : ℝ) : ℝ :=
  tanResidual (convexExtensionClamp x) + max 0 (x - phaseBound)

private theorem convexExtensionSlope_continuous : Continuous convexExtensionSlope := by
  unfold convexExtensionSlope
  have hclamp : Continuous (fun x => tanResidual (convexExtensionClamp x)) := by
    rw [← continuousOn_univ]
    exact tanResidual_continuousOn.comp convexExtensionClamp_continuous.continuousOn
      (fun x _ => convexExtensionClamp_mem x)
  have hslope : Continuous (fun x : ℝ => max 0 (x - phaseBound)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  exact hclamp.add hslope

private theorem convexExtensionSlope_mono : Monotone convexExtensionSlope := by
  intro x y h
  exact add_le_add (tanResidual_mono (convexExtensionClamp_mem x) (convexExtensionClamp_mem y)
    (convexExtensionClamp_mono h)) (max_le_max_left _ (sub_le_sub_right h _))

private theorem convexExtensionSlope_nonneg (x : ℝ) : 0 ≤ convexExtensionSlope x :=
  add_nonneg (tanResidual_bounds (convexExtensionClamp_mem x)).1 (le_max_left _ _)

private theorem convexExtensionSlope_on_interval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) phaseBound) :
    convexExtensionSlope x = tanResidual x := by
  simp [convexExtensionSlope, convexExtensionClamp, min_eq_left hx.2, max_eq_right hx.1,
    max_eq_left (sub_nonpos.mpr hx.2)]

private theorem convexExtensionSlope_upper {x : ℝ} (hx : 0 ≤ x) :
    convexExtensionSlope x ≤ x ∧ convexExtensionSlope x ≤ (2/3 : ℝ)*x^3 := by
  by_cases hb : x ≤ phaseBound
  · rw [convexExtensionSlope_on_interval ⟨hx, hb⟩]
    exact (tanResidual_bounds ⟨hx, hb⟩).2
  · have ha : phaseBound ≤ x := (lt_of_not_ge hb).le
    have hd := (tanResidual_bounds ⟨phaseBound_pos.le, le_rfl⟩).2
    have hs : 0 ≤ x - phaseBound := sub_nonneg.mpr ha
    have hh : 0 ≤ (2/3 : ℝ)*(x^2+x*phaseBound+phaseBound^2)-1 := by
      have hxx := (sq_le_sq₀ phaseBound_pos.le hx).mpr ha
      have hxa := mul_le_mul_of_nonneg_right ha phaseBound_pos.le
      nlinarith [phaseBound_square]
    simp only [convexExtensionSlope, convexExtensionClamp, min_eq_right ha,
      max_eq_right phaseBound_pos.le, max_eq_right hs]
    exact ⟨by linarith [hd.1], by nlinarith [hd.2, mul_nonneg hs hh]⟩

/-- `R(x)`, the integral of `convexExtensionSlope` from `0` to `x`. -/
@[expose]
noncomputable def convexExtensionPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, convexExtensionSlope t

private theorem convexExtensionPrimitive_deriv (x : ℝ) :
    HasDerivAt convexExtensionPrimitive (convexExtensionSlope x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (convexExtensionSlope_continuous.intervalIntegrable _ _)
    convexExtensionSlope_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    convexExtensionSlope_continuous.continuousAt

private theorem convexExtensionPrimitive_convex : ConvexOn ℝ Set.univ convexExtensionPrimitive := by
  apply Monotone.convexOn_univ_of_deriv
    (fun x => (convexExtensionPrimitive_deriv x).differentiableAt)
  simpa only [show deriv convexExtensionPrimitive = convexExtensionSlope from
    funext fun x => (convexExtensionPrimitive_deriv x).deriv] using convexExtensionSlope_mono

private theorem convexExtensionPrimitive_mono : Monotone convexExtensionPrimitive :=
  monotone_of_hasDerivAt_nonneg convexExtensionPrimitive_deriv convexExtensionSlope_nonneg

/-- `R(|x|) = convexExtension x - x²/2`, an even convex function. -/
@[expose]
noncomputable def convexExtensionResidual (x : ℝ) : ℝ := convexExtensionPrimitive |x|

/-- The even convex extension of `-log cos`: `x²/2 + R(|x|)`. -/
@[expose]
noncomputable def convexExtension (x : ℝ) : ℝ := x^2/2 + convexExtensionResidual x

theorem convexExtensionResidual_continuous : Continuous convexExtensionResidual :=
  (show Differentiable ℝ convexExtensionPrimitive from
    fun x => (convexExtensionPrimitive_deriv x).differentiableAt).continuous.comp continuous_abs

theorem convexExtensionResidual_even (x : ℝ) :
    convexExtensionResidual (-x) = convexExtensionResidual x := by
  simp [convexExtensionResidual]

theorem convexExtensionResidual_convex : ConvexOn ℝ Set.univ convexExtensionResidual := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  change convexExtensionPrimitive |a * x + b * y| ≤
    a * convexExtensionPrimitive |x| + b * convexExtensionPrimitive |y|
  have habs : |a*x+b*y| ≤ a*|x| + b*|y| := by
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (convexExtensionPrimitive_mono habs).trans
    (convexExtensionPrimitive_convex.2 (Set.mem_univ |x|) (Set.mem_univ |y|) ha hb hab)

theorem convexExtensionResidual_bounds (x : ℝ) :
    0 ≤ convexExtensionResidual x ∧
    convexExtensionResidual x ≤ x^2/2 ∧ convexExtensionResidual x ≤ x^4/6 := by
  let r := |x|
  have hr : 0 ≤ r := abs_nonneg x
  have hlow := convexExtensionPrimitive_mono hr
  have hprim0 : convexExtensionPrimitive 0 = 0 := by simp [convexExtensionPrimitive]
  rw [hprim0] at hlow
  have hquad : convexExtensionPrimitive r ≤ r^2/2 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..r, t ^ (1 : ℕ) :=
        intervalIntegral.integral_mono_on hr
          (convexExtensionSlope_continuous.intervalIntegrable _ _)
          ((show Continuous (fun t : ℝ => t^(1:ℕ)) by fun_prop).intervalIntegrable _ _)
          (fun y hy => by simpa using (convexExtensionSlope_upper hy.1).1)
      _ = _ := by rw [integral_pow]; norm_num
  have hquart : convexExtensionPrimitive r ≤ r^4/6 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..r, (2/3 : ℝ)*t^3 :=
        intervalIntegral.integral_mono_on hr
          (convexExtensionSlope_continuous.intervalIntegrable _ _)
          ((show Continuous (fun t : ℝ => (2/3 : ℝ)*t^3) by fun_prop).intervalIntegrable _ _)
          (fun y hy => (convexExtensionSlope_upper hy.1).2)
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have hpow : r^4 = x^4 := by
    change |x|^4 = x^4
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
  exact ⟨hlow, by simpa [convexExtensionResidual, r, sq_abs] using hquad, hpow ▸ hquart⟩

/-- `convexExtension x = -log cos x` for `|x| ≤ π/4`. -/
theorem convexExtension_eq_neg_log_cos (x : ℝ) (hx : |x| ≤ phaseBound) :
    convexExtension x = -Real.log (Real.cos x) := by
  let r := |x|
  have hr : 0 ≤ r := abs_nonneg x
  have hf (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) r) :
      HasDerivAt (fun w : ℝ => -Real.log (Real.cos w) - w^2/2) (convexExtensionSlope y) y := by
    rw [uIcc_of_le hr] at hy
    have hcut : y ∈ Icc (0 : ℝ) phaseBound := ⟨hy.1, hy.2.trans hx⟩
    have hcos : Real.cos y ≠ 0 := (phaseBound_cos_pos hcut).ne'
    have hlog := (Real.hasDerivAt_log hcos).comp y (Real.hasDerivAt_cos y)
    have hh := hlog.fun_neg.fun_sub (((hasDerivAt_id y).pow 2).div_const 2)
    have hderiv : HasDerivAt (fun w : ℝ => -Real.log (Real.cos w) - w^2/2)
        (-((Real.cos y)⁻¹ * -Real.sin y) - ((2:ℝ)*y*1)/2) y := by
      simpa [Function.comp_def] using hh
    have he : -((Real.cos y)⁻¹ * -Real.sin y) - ((2:ℝ)*y*1)/2 =
        tanResidual y := by
      unfold tanResidual
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
      ring
    rw [convexExtensionSlope_on_interval hcut, ← he]
    exact hderiv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hf
    (convexExtensionSlope_continuous.intervalIntegrable 0 r)
  change x^2/2 + convexExtensionPrimitive r = -Real.log (Real.cos x)
  rw [convexExtensionPrimitive, he]
  have hq : r^2 = x^2 := sq_abs x
  have hc : Real.cos r = Real.cos x := Real.cos_abs x
  rw [hq, hc]
  simp

end HadamardCount.PartialHadamard

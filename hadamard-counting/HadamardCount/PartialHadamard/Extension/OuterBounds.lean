/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.RegionGeometry
public import HadamardCount.PartialHadamard.Extension.TiltProduct
import HadamardCount.PartialHadamard.Good
import HadamardCount.PartialHadamard.Survival.VoronoiPhase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Step 4 of the proof of Lemma 4.2: the outer region

Assume `n > 0` and `|v_j| ≤ 1` for every coordinate. On `𝓕_k`, the phase bound (I2) with
`κ = 1/1000` bounds the norm of the integrand by
`exp(-n min(‖θ‖², 1)/2000 + 0.7 ‖v‖²)`.

On the part of `𝓕_k` outside the ball of radius `300 √(k/n)`,
`outerRegion_explicit_bound` bounds the absolute value of the integral of the real part.
The bound is `e^(‖v‖²)` times the sum of a Gaussian term
`e^(-45k/2) (4000π/n)^(k/2)` and a volume term `π^k e^(-n/2000)`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal

private theorem unweighted_gaussian_factor {k : ℕ} (b : ℝ) (θ : Fin k → ℝ) :
    Real.exp (-b*squaredNorm θ) = ∏ i, Real.exp (-b*(θ i)^2) := by
  simp only [squaredNorm, Finset.mul_sum, Real.exp_sum]

theorem unweighted_gaussian_integrable (k : ℕ) {b : ℝ} (hb : 0<b) :
    Integrable (fun θ : Fin k → ℝ => Real.exp (-b*squaredNorm θ)) := by
  simp_rw [unweighted_gaussian_factor]
  exact Integrable.fintype_prod (f := fun _ : Fin k => fun x : ℝ => Real.exp (-b*x^2))
    (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)

/-- For `b > 0`, the Gaussian integral over `Fin k → ℝ` is
`∫ e^(-b ‖θ‖²) dθ = (π/b)^(k/2)`. -/
theorem unweighted_gaussian_integral (k : ℕ) {b : ℝ} (hb : 0<b) :
    (∫ θ : Fin k → ℝ, Real.exp (-b*squaredNorm θ)) =
      (Real.pi/b)^((k:ℝ)/2) := by
  simp_rw [unweighted_gaussian_factor]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun x : ℝ => Real.exp (-b*x^2)),
    integral_gaussian, Fintype.card_fin,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem outer_abs_pointwise {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (hv : ∀ j, |v j|≤1) (hn : (0:ℝ)<n)
    (hPhase : ∀ θ ∈ voronoiCell k,
      (n:ℝ)/1000*min (squaredNorm θ) 1 ≤
        ∑ j, (Real.sin (columnPhase A θ j))^2)
    (θ : Fin k → ℝ) (hθ : θ ∈ voronoiCell k \ rkBall k n) :
    |(tiltIntegrand A v θ).re| ≤ Real.exp (squaredNorm v) * (
        Real.exp (-(45:ℝ)*(k:ℝ)/2)*Real.exp (-((n:ℝ)/4000)*squaredNorm θ) +
        Real.exp (-(n:ℝ)/2000)) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (tilt_norm_le_phaseSum A v θ hv).trans
  unfold phaseSum
  have hG := hPhase θ hθ.1
  have hu := squaredNorm_nonneg v
  have hR : 90000*((k:ℝ)/(n:ℝ)) ≤ squaredNorm θ := by
    have hR' : (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2 ≤ squaredNorm θ :=
      le_of_not_gt hθ.2
    rwa [mul_pow, Real.sq_sqrt (by positivity : 0≤(k:ℝ)/(n:ℝ)),
      show (300:ℝ)^2=90000 by norm_num] at hR'
  by_cases h : squaredNorm θ≤1
  · rw [min_eq_left h] at hG
    have hh := mul_le_mul_of_nonneg_left hR (show 0≤(n:ℝ)/4000 by positivity)
    have he : (n:ℝ)/4000*(90000*((k:ℝ)/(n:ℝ))) = (45:ℝ)*(k:ℝ)/2 := by
      field_simp [hn.ne']
      ring
    rw [he] at hh
    calc
      _ ≤ Real.exp (squaredNorm v-(45:ℝ)*(k:ℝ)/2-((n:ℝ)/4000)*squaredNorm θ) :=
        Real.exp_le_exp.mpr (by linarith [hu, hG, hh])
      _ = Real.exp (squaredNorm v) *
          (Real.exp (-(45:ℝ)*(k:ℝ)/2)*Real.exp (-((n:ℝ)/4000)*squaredNorm θ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _))
        (Real.exp_nonneg _)
  · rw [min_eq_right (le_of_not_ge h)] at hG
    calc
      _ ≤ Real.exp (squaredNorm v-(n:ℝ)/2000) :=
        Real.exp_le_exp.mpr (by linarith [hu, hG])
      _ = Real.exp (squaredNorm v)*Real.exp (-(n:ℝ)/2000) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by
        positivity)) (Real.exp_nonneg _)

/-- Assume `n > 0`, `‖v‖_∞ ≤ 1` and `Ψ_k(θ) ≥ (n/1000) min(‖θ‖², 1)` on `𝓕_k`.
The absolute value of the integral of the real part over the outer region is at most
`e^(‖v‖²) (e^(-45k/2) (4000π/n)^(k/2) + π^k e^(-n/2000))`. -/
theorem outerRegion_explicit_bound {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) (hv : ∀ j, |v j|≤1) (hn : 0<n)
    (hPhase : ∀ θ ∈ voronoiCell k,
      (n:ℝ)/1000*min (squaredNorm θ) 1 ≤
        ∑ j, (Real.sin (columnPhase A θ j))^2) :
    |regionIntegral A v (voronoiCell k \ rkBall k n)| ≤
      Real.exp (squaredNorm v) *
      (Real.exp (-(45:ℝ)*(k:ℝ)/2)*(4000*Real.pi/(n:ℝ))^((k:ℝ)/2) +
        Real.pi^k*Real.exp (-(n:ℝ)/2000)) := by
  let D := voronoiCell k \ rkBall k n
  let Q : Set (Fin k → ℝ) := Set.Icc (fun _ => -(Real.pi/2)) (fun _ => Real.pi/2)
  let f (θ : Fin k → ℝ) := (tiltIntegrand A v θ).re
  let g (θ : Fin k → ℝ) := Real.exp (-((n:ℝ)/4000)*squaredNorm θ)
  let c := Real.exp (-(45:ℝ)*(k:ℝ)/2)
  let d := Real.exp (-(n:ℝ)/2000)
  let t := Real.exp (squaredNorm v)
  have hsub : D⊆Q := fun θ hθ =>
    ⟨fun i => (abs_le.mp (voronoiCell_coordinate_bound hθ.1 i)).1,
      fun i => (abs_le.mp (voronoiCell_coordinate_bound hθ.1 i)).2⟩
  have hQ : IsCompact Q := by
    change IsCompact (Set.Icc (fun _ : Fin k => -(Real.pi/2)) (fun _ => Real.pi/2))
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hfinite : volume D < ∞ := (measure_mono hsub).trans_lt hQ.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hD : MeasurableSet D :=
    (voronoiCell_isClosed k).measurableSet.diff (rkBall_measurable k n)
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hg : Integrable g := unweighted_gaussian_integrable k (b := (n:ℝ)/4000)
    (div_pos hn' (by norm_num))
  have hc : Continuous f := by
    change Continuous (fun θ => (tiltIntegrand A v θ).re)
    unfold tiltIntegrand columnPhase
    fun_prop
  have hI : IntegrableOn (fun θ => c*g θ+d) D :=
    (hg.const_mul c).integrableOn.add (integrable_const d)
  have hIp := hI.const_mul t
  have hb : ∀ᵐ θ ∂volume.restrict D, ‖f θ‖≤t*(c*g θ+d) := by
    filter_upwards [ae_restrict_mem hD] with θ hθ
    rw [Real.norm_eq_abs]
    exact outer_abs_pointwise A v hv (by exact_mod_cast hn) hPhase θ hθ
  have hf : IntegrableOn f D := hIp.mono' hc.aestronglyMeasurable hb
  have hbox : volume.real Q = Real.pi^k := by
    unfold Measure.real Q
    rw [Real.volume_Icc_pi_toReal (fun _ => by linarith [Real.pi_pos])]
    simp [show Real.pi/2- -(Real.pi/2)=Real.pi by ring]
  have hMd : volume.real D≤Real.pi^k := (measureReal_mono hsub hQ.measure_lt_top.ne).trans_eq hbox
  have hIg : (∫ θ in D, g θ) ≤ (4000*Real.pi/(n:ℝ))^((k:ℝ)/2) := by
    have hi : (∫ θ in D, g θ) ≤ ∫ θ, g θ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => Real.exp_nonneg _)) hg
    have he := unweighted_gaussian_integral k (b := (n:ℝ)/4000) (by positivity)
    change (∫ θ, g θ) = _ at he
    rw [show Real.pi/((n:ℝ)/4000)=4000*Real.pi/(n:ℝ) by ring] at he
    exact hi.trans_eq he
  unfold regionIntegral
  change |∫ θ in D, f θ| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ θ in D, ‖f θ‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ θ in D, t*(c*g θ+d) := integral_mono_ae hf.norm hIp hb
    _ = t*(c*(∫ θ in D, g θ)+d*volume.real D) := by
      rw [integral_const_mul, integral_add (hg.const_mul c).integrableOn (integrable_const d),
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real D)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hIg (Real.exp_nonneg _))
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hMd (Real.exp_nonneg _))

end HadamardCount.PartialHadamard

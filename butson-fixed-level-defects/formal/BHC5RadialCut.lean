module

public import BHC5ChartSecant
public import BHC5ChartIntegral
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Separation.Basic

public section

/-! The rescaled cutoff is a fixed open ball in the *original*
coordinates. This is a local Euclidean statement. Neither existence
of a Lie chart nor its Haar integration formula is an assumption hidden
in the notation: both still have to be provided by an application. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local density at the rescaled point with zero outside the chart ball. -/
@[expose] def radialCut (J : V → ℝ) (ρ : ℝ) (t : ℕ → ℝ) (r : ℕ) (x : V) : ℝ :=
  (Metric.ball (0 : V) ρ).indicator J (t r • x)

theorem chart_det_germ (U : V → Matrix ι ι ℂ) (base : U 0 = 1)
    (D : ι → ι → V →L[ℝ] ℂ)
    (diff : ∀ i j, HasFDerivAt (fun x => U x i j) (D i j) 0)
    (signs : ∀ᶠ y in 𝓝 (0 : V), (U y).det ∈ ({1, -1} : Set ℂ)) :
    ∀ᶠ y in 𝓝 (0 : V), (U y).det = 1 := by
  have c : ContinuousAt U 0 := by
    change ContinuousAt (fun x : V => fun i j => U x i j) 0
    exact continuousAt_pi.mpr (fun i => continuousAt_pi.mpr fun j =>
      (diff i j).continuousAt)
  have det : Continuous (fun M : Matrix ι ι ℂ => M.det) := continuous_id.matrix_det
  have near : Tendsto (fun y => (U y).det) (𝓝 (0 : V)) (𝓝 1) := by
    have h : Tendsto (fun y => (U y).det) (𝓝 (0 : V)) (𝓝 (U 0).det) :=
      (det.tendsto (U 0)).comp c.tendsto
    rw [base, Matrix.det_one] at h
    exact h
  refine (signs.and (near.eventually_ne (show (1 : ℂ) ≠ -1 by norm_num))).mono ?_
  rintro y ⟨h, hn⟩
  change (U y).det = 1 ∨ (U y).det = -1 at h
  exact h.resolve_right hn

theorem ray_to_zero (x : V) :
    Tendsto (fun s : ℝ => s • x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have c : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [zero_smul] using c.tendsto 0

theorem radialCut_limit {J : V → ℝ} (cj : ContinuousAt J 0) {ρ : ℝ} (hr : 0 < ρ)
    {t : ℕ → ℝ} (shrink : Tendsto t atTop (𝓝[≠] (0 : ℝ))) (x : V) :
    Tendsto (fun r => radialCut J ρ t r x) atTop (𝓝 (J 0)) := by
  have hit : Tendsto (fun r => t r • x) atTop (𝓝 0) := (ray_to_zero x).comp shrink
  have inside : ∀ᶠ r in atTop, t r • x ∈ Metric.ball (0 : V) ρ :=
    hit.eventually (show ∀ᶠ y in 𝓝 (0 : V), y ∈ Metric.ball (0 : V) ρ from
      Metric.ball_mem_nhds _ hr)
  refine (cj.tendsto.comp hit).congr' (inside.mono ?_)
  intro r h
  simp only [Function.comp_apply, radialCut, Set.indicator, ite_eq_left h]

omit [DecidableEq ι] in
theorem radialCut_measurable [MeasurableSpace V] [BorelSpace V]
    (U : V → Matrix ι ι ℂ) (a : Measurable (fun y => meanTrace (U y)))
    {J : V → ℝ} (mj : Measurable J) (ρ : ℝ) (t : ℕ → ℝ) (r : ℕ) :
    Measurable (chartTerm U t (radialCut J ρ t) r) := by
  have scale : Continuous (fun x : V => t r • x) := continuous_const.smul continuous_id
  have w : Measurable (radialCut J ρ t r) :=
    (mj.indicator Metric.isOpen_ball.measurableSet).comp scale.measurable
  exact (Complex.continuous_ofReal.measurable.comp w).mul
    ((a.comp scale.measurable).pow_const r)

/-- A single radius works for every r and every sign of t. -/
theorem radialCut_control (U : V → Matrix ι ι ℂ) {J : V → ℝ} (cj : ContinuousAt J 0)
    (detone : ∀ᶠ y in 𝓝 (0 : V), (U y).det = 1) {b : ℝ}
    {u : Set ℝ} (op : IsOpen u) (zero : 0 ∈ u)
    (bound : ∀ r : ℕ, 0 < r → ∀ s : ℝ, (r : ℝ) * s ^ 2 = 1 →
      ∀ x : V, s * ‖x‖ ∈ u → (U (s • x)).det = 1 →
        ‖meanTrace (U (s • x)) ^ r‖ ≤ Real.exp (-b * ‖x‖ ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, ρ ≤ δ → ∀ t : ℕ → ℝ, ∀ r : ℕ, 0 < r →
      (r : ℝ) * (t r) ^ 2 = 1 → ∀ x : V,
      ‖radialCut J ρ t r x‖ ≤ ‖J 0‖ + 1 ∧ (radialCut J ρ t r x ≠ 0 →
        ‖meanTrace (U (t r • x)) ^ r‖ ≤ Real.exp (-b * ‖x‖ ^ 2)) := by
  have local_bound : ∀ᶠ y in 𝓝 (0 : V), ‖J y‖ < ‖J 0‖ + 1 :=
    (tendsto_order.mp cj.tendsto.norm).2 _ (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds zero)
  obtain ⟨η, hη, safe⟩ := Metric.mem_nhds_iff.mp
    (show {y : V | (U y).det = 1 ∧ ‖J y‖ < ‖J 0‖ + 1} ∈ 𝓝 0 from detone.and local_bound)
  refine ⟨min ε η, lt_min he hη, ?_⟩
  intro ρ hρ t r hr scale x
  by_cases h : t r • x ∈ Metric.ball (0 : V) ρ
  · have small := Metric.mem_ball.mp h
    have jgood : (U (t r • x)).det = 1 ∧ ‖J (t r • x)‖ < ‖J 0‖ + 1 :=
      safe (Metric.mem_ball.mpr (small.trans_le (hρ.trans (min_le_right ε η))))
    have support : t r * ‖x‖ ∈ u := by
      apply ball
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
      rw [dist_zero_right, norm_smul] at small
      exact small.trans_le (hρ.trans (min_le_left ε η))
    refine ⟨?_, fun _ => bound r hr (t r) scale x support jgood.1⟩
    simpa only [radialCut, Set.indicator, ite_eq_left h] using jgood.2.le
  · have vanish : radialCut J ρ t r x = 0 := by
      simp only [radialCut, Set.indicator, ite_eq_right h]
    rw [vanish, norm_zero]
    exact ⟨add_nonneg (norm_nonneg _) zero_le_one, fun no => (no rfl).elim⟩

end Butson.SheetMeasure
end

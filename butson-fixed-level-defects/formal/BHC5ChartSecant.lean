module

public import BHC5ChartControl
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

/-! One real Fréchet derivative at the identity, entry by entry, gives
both the joint secant hypothesis of chart_envelope and the punctured
velocities of chart_signed_limit. There is no C¹ or atlas hypothesis. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}

/-- Matrix of entry differentials evaluated on one parameter vector. -/
@[expose] def chartLinear (D : ι → ι → V →L[ℝ] ℂ) (x : V) : Matrix ι ι ℂ :=
  Matrix.of fun i j => D i j x

private theorem error_size (U : V → Matrix ι ι ℂ) (D : ι → ι → V →L[ℝ] ℂ)
    (i j : ι) (s : ℝ) (w : V) :
    ‖chartDiff U (chartLinear D) s w i j - D i j w‖ =
      (‖s • w‖⁻¹ * ‖U (s • w) i j - U 0 i j - D i j (s • w)‖) * ‖w‖ := by
  by_cases hs : s = 0
  · simp [hs, chartDiff, chartLinear]
  by_cases hw : w = 0
  · simp [hw, chartDiff, hs]
  have eq : chartDiff U (chartLinear D) s w i j - D i j w =
      (s : ℂ)⁻¹ * (U (s • w) i j - U 0 i j - D i j (s • w)) := by
    have real_mul : D i j (s • w) = (s : ℂ) * D i j w := by
      rw [map_smul]
      exact Algebra.smul_def s (D i j w)
    simp only [chartDiff, ite_eq_right hs, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, real_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_mul]
  rw [eq, Complex.norm_mul, norm_inv, Complex.norm_real, norm_smul]
  field_simp [norm_ne_zero_iff.mpr hs, norm_ne_zero_iff.mpr hw]

theorem secant_at (U : V → Matrix ι ι ℂ) (D : ι → ι → V →L[ℝ] ℂ)
    (diff : ∀ i j, HasFDerivAt (fun x => U x i j) (D i j) 0) (w : V) :
    ContinuousAt (fun p : ℝ × V => chartDiff U (chartLinear D) p.1 p.2) (0, w) := by
  have move : Tendsto (fun p : ℝ × V => p.1 • p.2) (𝓝 (0, w)) (𝓝 0) := by
    have c : Continuous (fun p : ℝ × V => p.1 • p.2) := continuous_fst.smul continuous_snd
    simpa only [zero_smul] using c.tendsto (0, w)
  have snd : Tendsto (fun p : ℝ × V => p.2) (𝓝 (0, w)) (𝓝 w) :=
    continuous_snd.tendsto _
  change Tendsto (fun p : ℝ × V => fun i j => chartDiff U (chartLinear D) p.1 p.2 i j)
    (𝓝 (0, w)) (𝓝 (fun i j => chartDiff U (chartLinear D) 0 w i j))
  rw [show chartDiff U (chartLinear D) 0 w = chartLinear D w by simp [chartDiff]]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have remainder : Tendsto (fun y : V => ‖y‖⁻¹ * ‖U y i j - U 0 i j - D i j y‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [sub_zero] using hasFDerivAt_iff_tendsto.mp (diff i j)
  have err : Tendsto (fun p : ℝ × V =>
      chartDiff U (chartLinear D) p.1 p.2 i j - D i j p.2) (𝓝 (0, w)) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right, error_size]
    have lim := (remainder.comp move).mul snd.norm
    rw [zero_mul] at lim
    exact lim
  have together := err.add (((D i j).continuous.tendsto w).comp snd)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, chartLinear,
    Matrix.of_apply] using together

theorem secant_ray (U : V → Matrix ι ι ℂ) (D : ι → ι → V →L[ℝ] ℂ)
    (diff : ∀ i j, HasFDerivAt (fun x => U x i j) (D i j) 0) (x : V) :
    Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (U (s • x) - U ((0 : ℝ) • x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (chartLinear D x)) := by
  have line : Tendsto (fun s : ℝ => (s, x)) (𝓝[≠] (0 : ℝ)) (𝓝 (0, x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (continuous_id.tendsto 0).prodMk_nhds tendsto_const_nhds
  have lim := (secant_at U D diff x).tendsto.comp line
  change Tendsto (fun s => chartDiff U (chartLinear D) s x)
    (𝓝[≠] (0 : ℝ)) (𝓝 (chartDiff U (chartLinear D) 0 x)) at lim
  rw [show chartDiff U (chartLinear D) 0 x = chartLinear D x by simp [chartDiff]] at lim
  have nz : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 :=
    eventually_mem_nhdsWithin (s := ({(0 : ℝ)} : Set ℝ)ᶜ)
  exact lim.congr' (nz.mono (fun s hs => by simp only [chartDiff, ite_eq_right hs, zero_smul]))

end Butson.SheetMeasure
end

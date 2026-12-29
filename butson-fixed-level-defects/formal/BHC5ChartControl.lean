module

public import BHC5TraceQuadratic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.Matrix

import BHC5TailTube
import BHC5SkewTangent
import BHC5DetTangent
import Mathlib.Analysis.Normed.Module.RCLike.Basic

public section

/-! Transform the compact direction estimate to the Cartesian bound
on the support of a rescaled cutoff. Joint continuity at (0,w) is
essential: raywise velocities alone do not give a uniform radius. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Difference quotient along `w`, with its differential value at zero scale. -/
@[expose] def chartDiff (U X : V → Matrix ι ι ℂ) (s : ℝ) (w : V) : Matrix ι ι ℂ :=
  if s = 0 then X w else (s : ℂ)⁻¹ • (U (s • w) - U 0)

theorem chart_envelope (U X : V → Matrix ι ι ℂ) (base : U 0 = 1)
    (velocity : ∀ x : V, Tendsto (fun s : ℝ =>
      (s : ℂ)⁻¹ • (U (s • x) - U ((0 : ℝ) • x))) (𝓝[≠] (0 : ℝ)) (𝓝 (X x)))
    (unitary : ∀ x : V, ∀ᶠ s in 𝓝[≠] (0 : ℝ), U (s • x) * (U (s • x)).conjTranspose = 1)
    (detone : ∀ x : V, ∀ᶠ s in 𝓝[≠] (0 : ℝ), (U (s • x)).det = 1)
    {b : ℝ} (hb : 0 < b) (iso : ∀ x, curvature (X x) = b * ‖x‖ ^ 2)
    (joint : ∀ w : V, ‖w‖ = 1 →
      ContinuousAt (fun p : ℝ × V => chartDiff U X p.1 p.2) (0, w)) :
    ∃ u : Set ℝ, IsOpen u ∧ 0 ∈ u ∧ ∀ r : ℕ, 0 < r → ∀ t : ℝ, (r : ℝ) * t ^ 2 = 1 →
      ∀ x : V, t * ‖x‖ ∈ u → (U (t • x)).det = 1 →
      ‖meanTrace (U (t • x)) ^ r‖ ≤ Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
  let K := {w : V | ‖w‖ = 1}
  have compact : IsCompact K := by
    have eq : K = Metric.sphere (0 : V) 1 := by
      apply Set.ext
      intro x
      simp only [K, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    rw [eq]
    exact isCompact_sphere _ _
  have init : ∀ w ∈ K, (chartDiff U X 0 w).conjTranspose = -chartDiff U X 0 w ∧
      (chartDiff U X 0 w).trace = 0 ∧ curvature (chartDiff U X 0 w) = b := by
    intro w hw
    change ‖w‖ = 1 at hw
    have base' : U ((0 : ℝ) • w) = 1 := by rw [zero_smul, base]
    simp only [chartDiff, ite_true]
    refine ⟨unitary_tangent_skew (fun s => U (s • w)) (X w) base' (velocity w) (unitary w),
      finite_det_trace (fun s => U (s • w)) (X w) base' (velocity w) {1}
        (Set.finite_singleton _) ((detone w).mono (fun _ h => h)), ?_⟩
    rw [iso, hw, one_pow, mul_one]
  obtain ⟨u, op, zero, estimate⟩ := tail_tube compact (chartDiff U X) hb joint init
  refine ⟨u, op, zero, ?_⟩
  intro r hr t scale x hx unit
  by_cases z : x = 0
  · have nz : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
    rw [z, smul_zero, base, meanTrace, Matrix.trace_one, div_self nz, one_pow, norm_one,
      norm_zero, pow_two, mul_zero, mul_zero, Real.exp_zero]
  let w := (‖x‖⁻¹ : ℝ) • x
  let s := t * ‖x‖
  have hw : w ∈ K := by
    change ‖w‖ = 1
    simpa [w] using (norm_smul_inv_norm (𝕜 := ℝ) z)
  have scaled : (r : ℝ) * s ^ 2 = ‖x‖ ^ 2 := by
    rw [show s = t * ‖x‖ from rfl, mul_pow, ← mul_assoc, scale, one_mul]
  have ns : s ≠ 0 := by
    intro hs
    have pos := pow_ne_zero 2 (norm_ne_zero_iff.mpr z)
    rw [hs, pow_two, mul_zero, mul_zero] at scaled
    exact pos scaled.symm
  have move : s • w = t • x := by
    unfold s w
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr z), mul_one]
  have same : 1 + (s : ℂ) • chartDiff U X s w = U (t • x) := by
    rw [chartDiff, ite_eq_right ns, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ns),
      one_smul, base, add_comm, sub_add_cancel, move]
  have result := estimate s hx w hw r hr ((congrArg Matrix.det same).trans unit)
  rw [same, scaled] at result
  exact result

end Butson.SheetMeasure
end

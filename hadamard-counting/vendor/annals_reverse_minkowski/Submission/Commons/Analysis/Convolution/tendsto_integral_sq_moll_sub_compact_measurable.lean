-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement to derive the scalar estimate from the vector estimate.
-- Modified for the Hadamard counting supplement. The approximation estimate omits the radius
-- nonnegativity premise.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Submission.Commons.Analysis.Convolution.tendsto_integral_sq_moll_sub_compact_vec_measurable

/-! # Local L² convergence of real-valued mollifications -/

@[expose] public section

namespace Commons.Analysis.Convolution

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

theorem tendsto_integral_sq_moll_sub_compact_measurable {n : ℕ} {ι : Type*} {l : Filter ι}
    (ρ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (R : ι → ℝ)
    (hρnn : ∀ i x, 0 ≤ ρ i x) (hρi : ∀ i, MeasureTheory.Integrable (ρ i) (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hρ1 : ∀ i, ∫ x, ρ i x ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) = 1)
    (hR : Filter.Tendsto R l (nhds 0))
    (hRs : ∀ i x, R i < ‖x‖ → ρ i x = 0)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (humeas : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hu : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MeasureTheory.IntegrableOn (fun x => u x ^ 2) K (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    Filter.Tendsto (fun i => ∫ x in K,
        ((∫ y, ρ i y • u (x - y) ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) - u x) ^ 2
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) l (nhds 0) := by
  let e : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (PiLp.single (β := fun _ : Fin 1 => ℝ) 2 0 (1 : ℝ))
      norm_map' := by
        intro x
        change ‖x • (PiLp.single (β := fun _ : Fin 1 => ℝ) 2 0 (1 : ℝ))‖ = ‖x‖
        simp [norm_smul, PiLp.norm_single] }
  have hlocal : ∀ K' : Set (EuclideanSpace ℝ (Fin n)), IsCompact K' →
      IntegrableOn (fun x => ‖e (u x)‖ ^ 2) K' := by
    intro K' hK'
    simpa only [e.norm_map, Real.norm_eq_abs, sq_abs] using hu K' hK'
  have hvec := tendsto_integral_sq_moll_sub_compact_vec_measurable ρ R hρnn hρi hρ1
    hR hRs (fun x => e (u x)) (e.continuous.comp_aestronglyMeasurable humeas) hlocal K hK
  refine hvec.congr' (Eventually.of_forall fun i => ?_)
  apply integral_congr_ae
  filter_upwards with x
  have hconv : (∫ y, ρ i y • e (u (x - y))) = e (∫ y, ρ i y • u (x - y)) := by
    simpa only [map_smul] using e.integral_comp_comm (μ := volume)
      (fun y => ρ i y • u (x - y))
  rw [hconv, ← map_sub, e.norm_map, Real.norm_eq_abs, sq_abs]

end Commons.Analysis.Convolution

module

public import BHRamificationPhases

import BHRamificationFrame
import BHRamificationReciprocal
import BHRamificationAssembly
import BHRamificationCubic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Seed Point)
open BHPrintedPair.P8 (base)
open Filter
open scoped Topology

private def interior (H : Seed) : Quad := ![H 1 1,H 1 2,H 2 1,H 2 2]

private theorem interior_assemble (z : Quad) (x p : Triple) :
    interior (assemble z x p) = z := by
  funext i
  fin_cases i <;> rfl

private def ratio (H : Seed) (i : Fin 4) : ℂ :=
  if i = 3 then H 1 3 * H 1 4 * H 1 5 / w (interior H)
  else interior H i / z0 i

/-- The first three angular displacements in the frame and the near-zero
argument of the product of the horizontal coordinates divided by w. -/
def recover (H : Seed) : Point := fun i => (Complex.log (ratio (frame H) i)).im

private theorem ratio_assemble (v : Point) (θ : ℝ) (x p : Triple)
    (prod : x 0 * x 1 * x 2 = productRoot (phases v θ) (v 3))
    (ne : w (phases v θ) ≠ 0) (i : Fin 4) :
    ratio (assemble (phases v θ) x p) i = turn (v i) := by
  unfold ratio
  rw [interior_assemble]
  split
  · rename_i e
    subst i
    change x 0 * x 1 * x 2 / w (phases v θ) = _
    rw [prod, productRoot, mul_div_cancel_left₀ _ ne]
  · rename_i ne'
    have first : phases v θ i = z0 i * turn (v i) := by
      fin_cases i <;> first | rfl | exact (ne' rfl).elim
    rw [first, mul_div_cancel_left₀ _ (seed_torus.ne i)]

private theorem ratio_seed (h : seedTests) (i : Fin 4) : ratio (frame base) i = 1 := by
  have t := horizontal h
  have prod := root_product (labels_distinct t.2.2.2.2.2.2) t.2.2.2.2.1
  have eq := ratio_assemble 0 0 x0 p0
    (by rw [phases_zero, Pi.zero_apply, product_at_seed h]; exact prod)
    (by rw [phases_zero, w_at_seed h]; exact w0_ne) i
  rw [phases_zero, assemble_seed h, Pi.zero_apply, turn_zero] at eq
  exact eq

private theorem analytic_interior : AnalyticAt ℝ (fun H => interior (frame H)) base := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analytic_frame_entry 1 1
  · exact analytic_frame_entry 1 2
  · exact analytic_frame_entry 2 1
  · exact analytic_frame_entry 2 2

private theorem analytic_ratio (h : seedTests) (i : Fin 4) :
    AnalyticAt ℝ (fun H => ratio (frame H) i) base := by
  have e : interior (frame base) = z0 := by rw [← assemble_seed h, interior_assemble]
  unfold ratio
  by_cases b : i = 3
  · simp only [b, ↓reduceIte]
    have product := ((analytic_frame_entry 1 3).mul (analytic_frame_entry 1 4)).mul
      (analytic_frame_entry 1 5)
    have denom := (analytic_w h).comp_of_eq analytic_interior e
    exact product.div denom (show w (interior (frame base)) ≠ 0 from by
      rw [e, w_at_seed h]; exact w0_ne)
  · simp only [b, ↓reduceIte]
    exact (analyticAt_pi_iff.mp analytic_interior i).div_const

theorem analytic_recover (h : seedTests) : AnalyticAt ℝ recover base := by
  apply AnalyticAt.pi
  intro i
  have L : AnalyticAt ℂ Complex.log 1 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane] with z hz
    exact Complex.differentiableAt_log hz
  have log : AnalyticAt ℝ (fun H => Complex.log (ratio (frame H) i)) base :=
    L.restrictScalars.comp_of_eq (analytic_ratio h i) (ratio_seed h i)
  exact (Complex.imCLM.analyticAt _).comp log

theorem recover_near :
    ∀ᶠ v in 𝓝 (0 : Point), ∀ (θ : ℝ) (x p : Triple) (H : Seed),
      frame H = assemble (phases v θ) x p →
      x 0 * x 1 * x 2 = productRoot (phases v θ) (v 3) →
      w (phases v θ) ≠ 0 → recover H = v := by
  have bounds : ∀ᶠ v in 𝓝 (0 : Point), ∀ i, -Real.pi < v i ∧ v i < Real.pi := by
    apply eventually_all.mpr
    intro i
    exact (axis i).continuousAt.eventually
      (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
  filter_upwards [bounds] with v hv
  intro θ x p H E prod ne
  funext i
  rw [recover, E, ratio_assemble v θ x p prod ne, turn, Complex.log_exp]
  · simp
  · simpa using (hv i).1
  · simpa using (hv i).2.le

end BHRamification
end

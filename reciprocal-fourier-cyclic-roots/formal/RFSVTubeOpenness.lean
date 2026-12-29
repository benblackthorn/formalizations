module

public import RFSVTubeSeparator
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Order.Filter.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Filter Topology

namespace Realizes

variable {A σ ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι]
variable {π : (A →ₐ[ℂ] ℂ) → σ → ℂ}

/-- A uniform local projection statement for a prescribed finite list of
observables. The lift can vary discontinuously with the base point. -/
theorem lift_close (h : Realizes π) (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (π χ₀), ∃ χ : A →ₐ[ℂ] ℂ, π χ = z ∧
      ∀ i, ‖χ (x i) - χ₀ (x i)‖ < δ := by
  obtain ⟨b, hb, hzero⟩ := h.separate χ₀ x
  let c := ‖χ₀ b‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hb)
  have hsmall : ∀ᶠ z in 𝓝 (π χ₀), ∀ i, ∀ χ : A →ₐ[ℂ] ℂ, π χ = z →
      ‖χ (b * (x i - algebraMap ℂ A (χ₀ (x i))))‖ < c * δ := by
    exact eventually_all.mpr fun i => h.small _ _ (hzero i) _ (mul_pos hc hδ)
  filter_upwards [h.large b χ₀ hb, hsmall] with z hbig hs
  obtain ⟨χ, hχ, hge⟩ := hbig
  refine ⟨χ, hχ, fun i => ?_⟩
  have hi := hs i χ hχ
  rw [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, norm_mul] at hi
  by_contra hn
  exact (not_le.mpr hi) (mul_le_mul hge (le_of_not_gt hn) hδ.le (norm_nonneg _))

theorem lift_open (h : Realizes π) (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A)
    (O : Set (ι → ℂ)) (ho : IsOpen O) (hp : (fun i => χ₀ (x i)) ∈ O) :
    ∀ᶠ z in 𝓝 (π χ₀), ∃ χ : A →ₐ[ℂ] ℂ, π χ = z ∧ (fun i => χ (x i)) ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho _ hp
  filter_upwards [h.lift_close χ₀ x δ hδ] with z hz
  obtain ⟨χ, hχ, hdist⟩ := hz
  refine ⟨χ, hχ, hsub ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  rw [dist_eq_norm]
  exact hdist i

end Realizes

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

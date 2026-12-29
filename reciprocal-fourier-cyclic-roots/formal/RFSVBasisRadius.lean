module

public import RFSVBasisEquiv
public import RFSVFiniteUniform
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

open Filter Topology

theorem character_bound (ε : ℂ) (χ : AtLevel ε B →ₐ[ℂ] ℂ) (K : Fin n → ℝ)
    (hk : ∀ i, ‖observe χ (β i)‖ < K i) (c : Col n) :
    ‖χ (fibreBasis β ε c)‖ ≤ ∑ i, ‖c i‖ * K i := by
  rw [fibreBasis_apply, _root_.map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [_root_.map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hk i).le (norm_nonneg _)

theorem weight_ball (a : Col n) (K : Fin n → ℝ) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Col n, dist c a < r → ∑ i, ‖(c - a) i‖ * K i < δ := by
  let f := fun c : Col n => ∑ i, ‖(c - a) i‖ * K i
  have hc : Continuous f := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun c : Col n => c i - a i) :=
      (continuous_apply i).sub continuous_const
    exact h.norm.mul continuous_const
  have hz : f a < δ := by simp [f, hd]
  have h : ∀ᶠ c in 𝓝 a, f c < δ := hc.continuousAt.eventually (gt_mem_nhds hz)
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r, hr, fun _ hc => hh hc⟩

/-- One radius works for every nearby parameter and every character of its
fibre. This argument also covers a zero-dimensional coordinate space. -/
theorem nearby_ball [Module.Finite ℂ[X] B] (a : Col n) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ ε : ℂ in 𝓝 0, ∀ (χ : AtLevel ε B →ₐ[ℂ] ℂ) (c : Col n),
      dist c a < r → ‖χ (fibreBasis β ε c) - χ (fibreBasis β ε a)‖ < δ := by
  choose K _hpos hK using fun i => bounded (β i)
  obtain ⟨r, hr, hh⟩ := weight_ball a K δ hd
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_all.mpr hK] with ε hε
  intro χ c hc
  rw [← map_sub, ← map_sub]
  exact lt_of_le_of_lt (character_bound β ε χ K (fun i => hε i χ) (c - a)) (hh c hc)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

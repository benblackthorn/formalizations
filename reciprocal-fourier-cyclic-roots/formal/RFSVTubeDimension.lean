module

public import RFSVTubeOpenness
import Mathlib.Topology.Algebra.Module.PerfectSpace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Filter Topology

variable {A σ ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι]

/-- If an isolated character existed on a positive-dimensional normalization,
moving all normalized coordinates by a small nonzero scalar would contradict it. -/
theorem empty_base {π : (A →ₐ[ℂ] ℂ) → σ → ℂ} (h : Realizes π)
    (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A) (O : Set (ι → ℂ)) (ho : IsOpen O)
    (hp : (fun i => χ₀ (x i)) ∈ O)
    (hi : ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (x i)) ∈ O → χ = χ₀) :
    IsEmpty σ := by
  constructor
  intro j
  let path : ℂ → σ → ℂ := fun u i => π χ₀ i + u
  have hc : Continuous path := continuous_pi fun _ => continuous_const.add continuous_id
  have hz : path 0 = π χ₀ := by funext i; simp [path]
  have ht : Tendsto path (𝓝[≠] (0 : ℂ)) (𝓝 (π χ₀)) := by
    rw [← hz]
    exact hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 := self_mem_nhdsWithin
  obtain ⟨u, ⟨χ, he, hu⟩, hne⟩ := ((ht.eventually (h.lift_open χ₀ x O ho hp)).and hn).exists
  rw [hi χ hu] at he
  have hsum : π χ₀ j + u = π χ₀ j + 0 := by
    rw [add_zero]
    exact (congrFun he j).symm
  exact hne (add_left_cancel hsum)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

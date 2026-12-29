module

public import RFT31EdgeTorus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.ClusterPt

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {x u : I → ℂ}

/-- Unit-norm vectors satisfying the torus equations. -/
abbrev spherical (A B : K → I → ℂ) (w : K → ℂ) : Set (I → ℂ) :=
  {z | ‖z‖ = 1 ∧ torus A B w z}

theorem spherical_closed (hd : dual A B) (hw : avoids (Fintype.card I) w) :
    IsClosed (spherical A B w) := by
  apply isClosed_iff_clusterPt.mpr
  intro u hu
  let l := 𝓝[spherical A B w] u
  let : l.NeBot := hu
  have ht : Tendsto id l (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ z in l, z ∈ spherical A B w := self_mem_nhdsWithin
  have hc : IsClosed {z : I → ℂ | ‖z‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  have hr : ‖u‖ = 1 := hc.mem_of_tendsto ht (he.mono fun _ h => h.1)
  have hn : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr
    exact zero_ne_one hr
  exact ⟨hr, limit_torus hd hw hn ht (he.mono fun _ h => h.2)⟩

theorem spherical_compact (hd : dual A B) (hw : avoids (Fintype.card I) w) :
    IsCompact (spherical A B w) := by
  let : ProperSpace (I → ℂ) := FiniteDimensional.proper ℂ (I → ℂ)
  apply (isCompact_sphere (0 : I → ℂ) 1).of_isClosed_subset (spherical_closed hd hw)
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right]
  exact hz.1

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

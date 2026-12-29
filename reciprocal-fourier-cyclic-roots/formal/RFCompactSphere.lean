module

public import RFEscapeReceiver
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.ClusterPt

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

/-- Unit sphere in the ambient normed space. -/
abbrev unitSet (E : Type*) [NormedAddCommGroup E] : Set E := {z | ‖z‖ = 1}

/-- An ordinary point with vanishing logarithmic form. -/
abbrev critical (w : I → ℂ) (z : E) : Prop :=
  Ordinary L z ∧ logForm L w z = 0

/-- Critical points of unit norm. -/
abbrev unitCritical (w : I → ℂ) : Set E :=
  {z | z ∈ unitSet E ∧ critical L w z}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem unit_ne {z : E} (h : z ∈ unitSet E) : z ≠ 0 := by
  change ‖z‖ = 1 at h
  intro hz
  rw [hz, norm_zero] at h
  exact zero_ne_one h

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem unit_closed : IsClosed (unitSet E) := isClosed_eq continuous_norm continuous_const

theorem unit_compact : IsCompact (unitSet E) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have he : unitSet E = Metric.sphere (0 : E) 1 := by
    apply Set.ext
    intro z
    simp only [unitSet, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
  rw [he]
  exact isCompact_sphere _ _

theorem unitCritical_closed (H : Hypotheses L w) : IsClosed (unitCritical L w) := by
  apply isClosed_iff_clusterPt.mpr
  intro u hu
  let l := 𝓝[unitCritical L w] u
  let : l.NeBot := hu
  have ht : Tendsto id l (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ z in l, z ∈ unitCritical L w := self_mem_nhdsWithin
  have hr : u ∈ unitSet E := unit_closed.mem_of_tendsto ht (he.mono fun _ h => h.1)
  exact ⟨hr, special_limit L H (unit_ne hr)
    (of_norm L tendsto_const_nhds ht (he.mono fun _ h => h.2))⟩

theorem unitCritical_compact (H : Hypotheses L w) : IsCompact (unitCritical L w) :=
  unit_compact.of_isClosed_subset (unitCritical_closed L H) fun _ h => h.1

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

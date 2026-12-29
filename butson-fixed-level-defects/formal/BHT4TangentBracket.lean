module

public import BHT4MatrixJet

public section

/- The matrix commutator is in the tangent image. Differentiate first
   in s for x(t)y(s)x(t)ᴴ and then in t for x(t)Yx(t)ᴴ. -/
namespace BHT4Block.Physical

open Filter
open scoped Topology

namespace Patch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Subgroup Full} (P : Patch (carrier H) V)

/-- Matrix curve obtained by parametrizing a straight line in tangent coordinates. -/
noncomputable def ray (v : V) (t : ℝ) : Space := Matrix.of (P.param (t • v))

private theorem line (v : V) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v

theorem ray_zero (v : V) : P.ray v 0 = 1 := by
  rw [ray, zero_smul, P.at_zero]; rfl

theorem ray_inside (v : V) : ∀ᶠ t in 𝓝 (0 : ℝ), P.ray v t ∈ carrier H := by
  have near := (line v).continuousAt
  change Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) at near
  rw [zero_smul] at near
  refine (near.eventually P.lands).mono ?_
  rintro t ⟨A,hA,e⟩
  have eq : A = P.ray v t := flat_injective e
  exact eq ▸ hA

theorem ray_jet (v : V) : Jet (P.ray v) (P.push v) := by
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) P.dparam (line v) (zero_smul ℝ v).symm

end Patch

end BHT4Block.Physical

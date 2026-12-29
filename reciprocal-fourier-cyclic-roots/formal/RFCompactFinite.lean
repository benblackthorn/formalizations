module

public import RFCompactPoints
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open MvPolynomial

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)

theorem polynomial_bound (hk : IsCompact (solutions F)) :
    BoundedReadings (CoordRing F) := by
  intro a
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relations F) a
  change cls F p = a at hp
  obtain ⟨M, hM⟩ := hk.bddAbove_image (continuous_eval p).norm.continuousOn
  refine ⟨M, ?_⟩
  intro φ
  rw [← hp, read_position]
  exact hM (Set.mem_image_of_mem _ (position_solution F φ))

/-- Compactness of the complex support controls the actual coordinate
algebra, not only its reduction. -/
theorem compact_affine [Finite ι] (hk : IsCompact (solutions F)) :
    Module.Finite ℂ (CoordRing F) ∧ (solutions F).Finite := by
  let : Module.Finite ℂ (CoordRing F) := finite_of_bounded (polynomial_bound F hk)
  exact ⟨inferInstance, support_finite F⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

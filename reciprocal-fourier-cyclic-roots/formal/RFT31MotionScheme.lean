module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import RFT31MotionRows
import RFT31CyclicMates
import RFT31EdgeRectangular
import RFT31EdgeRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

variable {x y z : Time → ℂ} {u : Timeˣ} {ω : ℂ}

theorem undoActual (hw : IsPrimitiveRoot ω 26) (r : Timeˣ) (s : Time) (e : Bool)
    (hx : x s ≠ 0) (hz : z ∈ actual ω (weights ω (sample r s e x))) :
    relabel r⁻¹ z ∈ actual ω (weights ω x) := by
  obtain ⟨h0,hn,hp⟩ := hz
  have hv := same_period (x := z) (y := sample r s e x) hw hp
  have he : period (relabel r⁻¹ z) = period x := by
    funext h
    rw [relabelLag, hv, sampleLag _ _ _ hx, r.mul_inv_cancel_left]
  refine ⟨by rw [relabel, mul_zero, h0],fun _ => hn _,?_⟩
  intro k
  unfold weights
  rw [profile_transform hw, profile_transform hw, he]

theorem supportAction (hw : IsPrimitiveRoot ω 26) (r : Timeˣ) (s : Time) (e : Bool)
    (hx : x s ≠ 0) (hf : (actual ω (weights ω x)).Finite) :
    (actual ω (weights ω (sample r s e x))).Finite := by
  apply (hf.image (relabel r)).subset
  intro z hz
  exact ⟨relabel r⁻¹ z,undoActual hw r s e hx hz,relabelCancel r z⟩

/-- Pass back to all original defining equations. This step uses
no claim that the fibre is reduced or that a point count is its length. -/
theorem fullOfSupport {w : Time → ℂ} (hf : (actual ω w).Finite) : full ω w := by
  let F := BoundaryFibre.equations (forward ω) (backward ω) w 0
  have hp : (BoundaryFibre.Rect.points F ℂ).Finite := by
    apply (hf.image BoundaryFibre.paired).subset
    intro p h
    exact ⟨_, BoundaryFibre.recover h⟩
  exact ⟨(BoundaryFibre.Rect.finite_of_compact F hp.isCompact).1, hf⟩

theorem fullAction (hw : IsPrimitiveRoot ω 26) (r : Timeˣ) (s : Time) (e : Bool)
    (hx : x s ≠ 0) (hf : full ω (weights ω x)) :
    full ω (weights ω (sample r s e x)) :=
  fullOfSupport (supportAction hw r s e hx hf.2)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

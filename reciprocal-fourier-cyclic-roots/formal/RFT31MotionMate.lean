module

import RFT31CyclicFourier
public import RFT31MotionRows

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
  renaming unit_ne → unitOrigin

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

variable {x y z : Time → ℂ} {u : Timeˣ} {ω : ℂ}

theorem undoMate (r : Timeˣ) (s : Time) (e : Bool) (hx : unitRow x)
    (hz : z ∈ torsionMates (sample r s e x)) :
    relabel r⁻¹ z ∈ torsionMates x := by
  obtain ⟨⟨h0,_,hu,hp⟩,ht⟩ := hz
  have he : relabel r⁻¹ z 0 = 1 := by rw [relabel, mul_zero, h0]
  refine ⟨⟨he,hx,fun _ => hu _,?_⟩, fun _ => ht _⟩
  intro h hh
  have hm := hp _ (noNonzeroLagLost r⁻¹ hh)
  rw [sampleLag _ _ _ (unitOrigin hx _), r.mul_inv_cancel_left] at hm
  rw [relabelLag]
  exact hm

theorem torsionAction (r : Timeˣ) (s : Time) (e : Bool) (hx : unitRow x)
    (hf : (torsionMates x).Finite) : (torsionMates (sample r s e x)).Finite := by
  apply (hf.image (relabel r)).subset
  intro z hz
  exact ⟨relabel r⁻¹ z,undoMate r s e hx hz,relabelCancel r z⟩

theorem oppositeSwap (d b : Bool) : toggle d (!b) = !(toggle d b) := by
  cases d <;> cases b <;> rfl

theorem movedTorsion {X : Point} (g : Frame) (h : torsionEnds X) :
    torsionEnds (view g X) := by
  intro b
  let a := toggle g.swap b
  have he : toggle g.swap (!b) = !a := oppositeSwap _ _
  have hc := h a
  have hm : X (!a) ∈ mates (X a) := hc.2.2.1.1
  have hx : unitRow (X a) := hm.2.1
  unfold view
  rw [he]
  exact ⟨sampleZero _ _ _ (unitOrigin hx _), sampleTorsion _ _ _ hc.2.1,
    ⟨pairedAction _ _ _ _ _ hm, sampleTorsion _ _ _ (h (!a)).2.1⟩,
    torsionAction _ _ _ hx hc.2.2.2⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

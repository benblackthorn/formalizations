module

public import RFT31MotionMate
public import RFT31MotionScheme
import RFT31CyclicMates

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
  renaming unit_ne → unitOrigin

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

variable {x y z : Time → ℂ} {u : Timeˣ} {ω : ℂ}

theorem movedFull {X : Point} (hw : IsPrimitiveRoot ω 26) (g : Frame)
    (h : fullEnds ω X) : fullEnds ω (view g X) := by
  intro b
  let a := toggle g.swap b
  have he : toggle g.swap (!b) = !a := oppositeSwap _ _
  have hc := h a
  have hm := hc.2.1
  have hx : unitRow (X a) := hm.2.1
  have hy : unitRow (X (!a)) := hm.2.2.1
  have hq := pairedAction g.time (g.shift b) (g.shift (!b)) (g.rev b) (g.rev (!b)) hm
  have hp := fullAction hw g.time (g.shift (!b)) (g.rev (!b)) (unitOrigin hy _) hc.2.2.1
  have hv := mate_iff (w := weights ω (sample g.time (g.shift (!b)) (g.rev (!b)) (X (!a))))
    hw hq (fun _ => rfl)
  unfold view
  rw [he]
  exact ⟨sampleZero _ _ _ (unitOrigin hx _), hq, hp, hv, finite_mates hp hv⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

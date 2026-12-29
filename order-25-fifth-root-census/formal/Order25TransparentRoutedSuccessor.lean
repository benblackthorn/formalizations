module

public import Order25SpectrumPacket
public import Order25GapPairGeneralPacket

/-! Define the successor map used to follow the ordered cycles and evaluate it at a label. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays)
open Spectral (Grid)

/-- Transparent computational successor on the very same ordered Grid. -/
@[expose] def routedSuccessor (P : Rays) (i : Grid) : Grid :=
  let c : Axis := ((P i.1.2).symm (P i.1.2 i.1.1 + i.2.2), i.1.2 + i.2.1)
  (c, General.endRay P i.1 c)

theorem routedSuccessor_read (P : Rays) (i : Grid) :
    routedSuccessor P i = along P i := by
  let c : Axis := ((P i.1.2).symm (P i.1.2 i.1.1 + i.2.2), i.1.2 + i.2.1)
  have hs : General.startRay P i.1 c = i.2 := by
    apply Prod.ext
    · change i.1.2 + i.2.1 - i.1.2 = i.2.1
      ring
    · change P i.1.2 ((P i.1.2).symm (P i.1.2 i.1.1 + i.2.2)) - P i.1.2 i.1.1 = i.2.2
      rw [Equiv.apply_symm_apply]
      ring
  have hc : General.advance P i.1 i.2 = c := by
    rw [← hs, General.next_start]
  change (c, General.endRay P i.1 c) =
    (General.advance P i.1 i.2, General.endRay P i.1 (General.advance P i.1 i.2))
  rw [hc]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

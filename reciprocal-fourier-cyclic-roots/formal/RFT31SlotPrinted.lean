module

public import RFT31SlotStatement
public import RFT31PacketPrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

open NinthRoster

variable {u t ξ ω : ℂ} {i : Fin 29} {b : Bool}

theorem joint (i : Fin 29) (b : Bool) (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) :
    CongruenceTorus.Indexed.mating (member i b u t) (member i (!b) u t) := by
  have hp := (actual_29 i u hu).1 t ht
  cases b with
  | false => exact hp
  | true =>
    intro k hk
    rw [add_comm]
    exact hp k hk

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

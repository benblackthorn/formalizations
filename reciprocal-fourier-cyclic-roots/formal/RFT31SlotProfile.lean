module

public import RFT31SlotStatement
public import RFT31CyclicFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

open NinthRoster

variable {u t ξ ω : ℂ} {i : Fin 29} {b : Bool}

/-- This identity uses the inverse, not conjugation of a non-unit entry. -/
theorem as_lags (hω : IsPrimitiveRoot ω 26) (i : Fin 29) (b : Bool) (u t : ℂ) :
    individual i b u ω t = CongruenceTorus.profile ω (member i b u t) := by
  funext k
  exact CyclicFibre.profile_transform hω _ k

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

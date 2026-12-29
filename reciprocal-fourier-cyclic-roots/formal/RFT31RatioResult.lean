module

public import RFT31RatioOrbit
public import RFT31RatioSource

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

/-- A is the individual profile, hence the mate profile at fixed B.
No all-torsion or root-of-unity restriction is placed on a test point. -/
theorem fullA (hω : IsPrimitiveRoot ω 26) (hu : u^3 = 1)
    (hc : classified false w) (ha : calibrated u ω w) : full ω w :=
  LaurentImages.fullOfSupport (finiteIfNoSplit hω hc (noSplit hω hu ha))

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

module

public import RFT31ParityBoundary
public import RFT31ParityChart
public import RFT31MotionScheme

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

/-- Anchor selected by the parity of the frequency. -/
abbrev focus (k : Time) := anchor (parity k)

theorem focused (hω : IsPrimitiveRoot ω 26) (hc : classified d w) :
    (tuple (forward ω) (backward ω) focus '' actual ω w).Finite := by
  apply finiteTuple (nonzero hc) focus
  intro k
  exact paritySurvives (forwardChart hω) (backwardChart hω) (cyclic_dual hω) hc
    (anchorParity (parity k)).symm

/-- B here is the individual profile, hence the mate profile at fixed A. -/
theorem fullB (hω : IsPrimitiveRoot ω 26) (hc : classified true w) : full ω w :=
  LaurentImages.fullOfSupport (noRadial (cyclic_dual hω) (nonzero hc) 0
    (bNonescape (forwardChart hω) (backwardChart hω) (cyclic_dual hω) hc))

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

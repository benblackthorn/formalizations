module

public import RFT31T39WordAnchors
public import RFT31T39WordCalibration
public import RFT31RatioResult
public import RFT31ChannelsResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

theorem fullAtThird (hω : IsPrimitiveRoot ω 26) (hu : IsPrimitiveRoot u 3) (d : Bool) :
    full ω (read (forward ω) (period (source d u))) := by
  have hc := signedMasks hω hu (authentic hω hu d) (measured hu d)
  cases d
  · exact T39Ratio.fullA hω hu.pow_eq_one hc (actualA hu ω)
  · exact T39Parity.fullB hω hc

theorem actualThirdProfile (hω : IsPrimitiveRoot ω 26) (hu : IsPrimitiveRoot u 3)
    (d : Bool) : full ω (profile (forward ω) (backward ω) (source d u)) := by
  have he : profile (forward ω) (backward ω) (source d u) =
      read (forward ω) (period (source d u)) := funext (profile_transform hω _)
  rw [he]
  exact fullAtThird hω hu d

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

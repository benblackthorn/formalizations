module

public import RFT31RigidStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- Both energy tests hold for each strand at all primitive roots. -/
@[expose] def orbitScreen (x : Pair) : Prop :=
  ∀ (b : Bool) (ξ ω : ℂ), IsPrimitiveRoot ξ 9 → IsPrimitiveRoot ω 26 →
    twoTests (energy (x b) ξ ω)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

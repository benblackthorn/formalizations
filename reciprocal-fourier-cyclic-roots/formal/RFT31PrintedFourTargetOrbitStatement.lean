module

public import RFT31FaceStatement
public import RFT31PrintedUnmarkedStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages

/-- Both representative parameters and actual torsion points on the four original orbits. -/
@[expose] def FourTargetOrbitClauses : Prop :=
    Unmarked ∧
      ∀ j : Target, (j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) →
        ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
          opposite ((originalDisplay ζ).circle j) ω

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

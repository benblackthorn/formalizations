module

public import Order25FifthProfileStatement
public import Order25GapPairLiteralStatement

/-! Count the gauge classes of the constant profile with Fourier characteristic polynomial. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

/-- Original constant-profile offset pages with the primary Fourier
characteristic polynomial. The page quotient is by the four strips only:
there is no further ordinary action or transpose in this carrier. -/
abbrev PrintedPlainSpectralPage :=
  {q : ProfileData.Phases ProfileData.plain //
    ∃ T : PhaseTable,
      q = ProfileData.page ProfileData.plain (fun s k => T (s,k)) ∧
      (angular (ProfileData.entry ProfileData.plain (fun s k => T (s,k))) 1).charpoly =
        fourier}

/-- Exactly 125 constant-profile phase classes have the Fourier characteristic polynomial. -/
@[expose]
def printedPlainSpectralPageClaim : Prop :=
  Nat.card PrintedPlainSpectralPage = 125

end LegendrePairs.Order25.FifthCensus.GapData
end

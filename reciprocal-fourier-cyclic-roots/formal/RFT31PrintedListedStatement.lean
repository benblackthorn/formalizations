module

public import RFT31LiteralAndOrbitStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages

/-- Representative torsion parameters of the four identified original circles.
All actual torsion points are covered separately by the stronger theorem. -/
@[expose] def PrintedFourParameterClauses : Prop :=
  ∀ j : Target, (j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) →
    ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
      ∀ t : ℂ, IsOfFinOrder t → schemes ω ((originalDisplay ζ).circle j t)

/-- Literal ternary inputs, the named ninth-root inputs, and the original circles. -/
@[expose] def PrintedListedClauses : Prop :=
  LiteralRosterFinite ∧ ninthClause ∧
    (∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → CircleCore ζ) ∧ PrintedFourParameterClauses

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

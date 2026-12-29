module

public import RFT31PrintedListedStatement
public import RFT31CompactLiteralData

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open RFT31.OriginalTernaryPremises (decoded)
open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)

/-- Finiteness for either shore of every explicitly listed original row. -/
@[expose] def CompactLiteralRosterFinite : Prop :=
  ∀ ξ : ℂ, ξ ^ 3 = 1 → ξ ≠ 1 →
    ∀ (i : Fin 155) (side : Bool),
      letI : NeZero (compactRoster i).n := ⟨(compactRoster i).nonzero⟩
      (candidates (RFT31.OriginalTernaryPremises.decoded (compactRoster i) ξ side)).Finite

/-- The literal-row, named ninth-root, unmarked-circle and marked-parameter assertions. -/
@[expose] def PrintedCompactClauses : Prop :=
  CompactLiteralRosterFinite ∧ ninthClause ∧
    (∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → CircleCore ζ) ∧ PrintedFourParameterClauses

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

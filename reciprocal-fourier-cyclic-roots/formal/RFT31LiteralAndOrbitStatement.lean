module

public import RFT31OriginalLiteralRosterData
public import RFT31PrintedFourTargetOrbitStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open RFT31.OriginalTernaryPremises (decoded)
open RFT31.OriginalTernaryPremises.LiteralRoster (roster)

/-- Finiteness for either physical shore of each original literal data row. -/
@[expose] def LiteralRosterFinite : Prop :=
  ∀ ξ : ℂ, ξ ^ 3 = 1 → ξ ≠ 1 →
    ∀ (i : Fin 155) (side : Bool),
      letI : NeZero (roster i).n := ⟨(roster i).nonzero⟩
      (candidates (RFT31.OriginalTernaryPremises.decoded (roster i) ξ side)).Finite

/-- The literal-row and existing actual-orbit conclusions, kept distinct. -/
@[expose] def LiteralAndOrbitClauses : Prop :=
  LiteralRosterFinite ∧ FourTargetOrbitClauses

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

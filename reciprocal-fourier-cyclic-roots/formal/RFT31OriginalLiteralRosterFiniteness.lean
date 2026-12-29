module

public import RFT31OriginalTernaryPremises
public import RFT31OriginalLiteralRoster
import RFT31PrintedFourTargetProof

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
  (candidates ternaryClause)
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
  (four_target_on_actual_orbits)

/-- Every original labelled ternary shore has finitely many dephased torsion mates,
with no conductor bound on the mates. -/
theorem original_roster_shores_finite (ξ : ℂ) (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1) :
    ∀ (i : Fin 155) (side : Bool),
      let : NeZero (roster i).n := ⟨(roster i).nonzero⟩
      (candidates (decoded (roster i) ξ side)).Finite := by
  have hT : ternaryClause := four_target_on_actual_orbits.1.1
  exact all_labelled_shores roster ξ hc hu roster_checks hT

end RFT31.OriginalTernaryPremises.LiteralRoster

module

public import RFT31CanonicalIntake
public import RFT31OriginalSixOldGap
import RFT31OriginalSixNeighbors
import RFT31OriginalSixBits
import RFT31SignedActionResult

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

theorem extras_in_order (a d : Fin 6) (ad : a < d) :
    ¬ Mod60.direct (SixInputs.X a) (SixInputs.X d) := by
  intro h
  by_cases ha : radial18 a
  · by_cases hd : radial18 d
    · exact (ne_of_lt ad) (radial_identity18 ha hd h)
    · exact no_cross18 ha hd h
  · by_cases hd : radial18 d
    · exact no_cross18 hd ha
        (Action.digitSymm (extra_narrow a) (extra_narrow d) h)
    · have k : a = 1 ∧ d = 2 := by
        unfold radial18 at ha hd
        omega
      obtain ⟨rfl,rfl⟩ := k
      exact not_31_32 h

/-- Both exclusion fields in the actual order used by ByLeaders. -/
theorem six_exclusions : Displayed.ByLeaders.exclusions SixInputs.X :=
  ⟨fun k j => old_not_extra (Action.leader k) j, extras_in_order⟩

end RFT31.OriginalSix.Pilot.FaceBridge

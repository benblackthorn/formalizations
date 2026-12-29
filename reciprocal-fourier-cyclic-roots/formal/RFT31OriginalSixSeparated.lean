module

public import RFT31OriginalSixApart
public import RFT31OriginalSixExclusions

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

/-- Separation for the candidate display, not an identification of a
historical inventory or a replacement for the signed action. -/
theorem candidate_separated {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60) :
    Action.Eighteen.apart (asList (Mod60.display ζ candidate18)) :=
  candidate_apart hζ six_exclusions

end RFT31.OriginalSix.Pilot.FaceBridge

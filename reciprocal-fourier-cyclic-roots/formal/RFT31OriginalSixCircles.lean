module

public import RFT31OriginalSixCandidate
import RFT31OriginalSixSupport
import RFT31FurtherSamples

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

/-- Integral tests on the candidate data, not a selection of historical rows. -/
theorem candidate_table : Displayed.table candidate18 := by
  refine ⟨?_, representative_fields⟩
  intro i
  rw [extra_exact]
  exact ⟨extra_narrow i, SixInputs.extra_samples i⟩

theorem candidate_support {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60) :
    Displayed.support ζ candidate18 :=
  support_extra hζ candidate18 extra_exact

end RFT31.OriginalSix.Pilot.FaceBridge

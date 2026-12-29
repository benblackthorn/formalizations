module

public import RFT31FurtherDigits
public import RFT31FaceTable
import RFT31P30Sample
import RFT31P31Sample
import RFT31P32Sample
import RFT31P33Sample
import RFT31P34Sample
import RFT31P35Sample

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs

/-- The six actual further inputs, each with its own paired proof.
Only the input index is split; each arm covers all samples and lags. -/
theorem extra_samples (i : Fin 6) : Displayed.samples (X i) := by
  fin_cases i
  · exact P30.completed
  · exact P31.completed
  · exact P32.completed
  · exact P33.completed
  · exact P34.completed
  · exact P35.completed

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs

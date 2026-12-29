module

public import RFT31NineReaderDefinitions
public import RFT31JointEncoder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

theorem bank36 : halfBank (key 36) := by
  intro j
  fin_cases j <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

module

public import RFT31NineReaderDefinitions
public import RFT31JointEncoder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

theorem bank43 : halfBank (key 43) := by
  intro j
  fin_cases j <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

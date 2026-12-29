module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA11 : phaseTest false 11 := by decide
theorem lagB11 : phaseTest true 11 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

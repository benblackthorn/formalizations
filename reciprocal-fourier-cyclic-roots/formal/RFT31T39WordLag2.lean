module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA2 : phaseTest false 2 := by decide
theorem lagB2 : phaseTest true 2 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

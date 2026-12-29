module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA4 : phaseTest false 4 := by decide
theorem lagB4 : phaseTest true 4 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

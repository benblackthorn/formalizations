module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA0 : phaseTest false 0 := by decide
theorem lagB0 : phaseTest true 0 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

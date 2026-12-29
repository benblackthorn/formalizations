module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA1 : phaseTest false 1 := by decide
theorem lagB1 : phaseTest true 1 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

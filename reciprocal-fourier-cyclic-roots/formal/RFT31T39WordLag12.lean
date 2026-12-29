module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA12 : phaseTest false 12 := by decide
theorem lagB12 : phaseTest true 12 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

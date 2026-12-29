module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA8 : phaseTest false 8 := by decide
theorem lagB8 : phaseTest true 8 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

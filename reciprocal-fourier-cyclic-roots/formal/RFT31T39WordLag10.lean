module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA10 : phaseTest false 10 := by decide
theorem lagB10 : phaseTest true 10 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

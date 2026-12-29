module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA6 : phaseTest false 6 := by decide
theorem lagB6 : phaseTest true 6 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

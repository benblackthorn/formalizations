module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA3 : phaseTest false 3 := by decide
theorem lagB3 : phaseTest true 3 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

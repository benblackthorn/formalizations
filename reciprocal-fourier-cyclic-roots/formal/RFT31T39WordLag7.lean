module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA7 : phaseTest false 7 := by decide
theorem lagB7 : phaseTest true 7 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

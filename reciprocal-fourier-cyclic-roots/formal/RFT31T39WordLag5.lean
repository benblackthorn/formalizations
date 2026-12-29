module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA5 : phaseTest false 5 := by decide
theorem lagB5 : phaseTest true 5 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

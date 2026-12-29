module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem lagA9 : phaseTest false 9 := by decide
theorem lagB9 : phaseTest true 9 := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

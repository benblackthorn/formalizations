module

public import RFT31NineReaderDefinitions
public import RFT31T39WordStatement
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

open NinthFibre

theorem keyADigits : ∀ j : Time,
    (key 9 false j - key 9 false 0).val = 3 * digit false j := by decide

theorem keyBDigits : ∀ j : Time,
    (key 9 true j - key 9 true 0).val = 3 * digit true j := by decide

theorem keySource (ξ : ℂ) (d : Bool) : row (key 9 d) ξ = source d (ξ^3) := by
  funext j
  cases d
  · rw [row,keyADigits,pow_mul,source]
  · rw [row,keyBDigits,pow_mul,source]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

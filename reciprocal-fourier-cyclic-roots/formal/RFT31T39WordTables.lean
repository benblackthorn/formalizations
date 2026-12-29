module

public import RFT31T39WordCases
public import RFT31T39WordQuotient
public import RFT31T39WordLag0
public import RFT31T39WordLag1
public import RFT31T39WordLag2
public import RFT31T39WordLag3
public import RFT31T39WordLag4
public import RFT31T39WordLag5
public import RFT31T39WordLag6
public import RFT31T39WordLag7
public import RFT31T39WordLag8
public import RFT31T39WordLag9
public import RFT31T39WordLag10
public import RFT31T39WordLag11
public import RFT31T39WordLag12

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

theorem allShifts (d : Bool) : ∀ i : R, phaseTest d i := by
  cases d
  · exact allR (q := phaseTest false)
      lagA0 lagA1 lagA2 lagA3 lagA4 lagA5 lagA6
      lagA7 lagA8 lagA9 lagA10 lagA11 lagA12
  · exact allR (q := phaseTest true)
      lagB0 lagB1 lagB2 lagB3 lagB4 lagB5 lagB6
      lagB7 lagB8 lagB9 lagB10 lagB11 lagB12

theorem measured (hu : IsPrimitiveRoot u 3) (d : Bool) :
    signedTable d u (period (source d u)) := by
  constructor
  · intro i
    rw [readParts hu,(allShifts d i).1]
    simp
  · intro i
    rw [readParts hu,(allShifts d i).2]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

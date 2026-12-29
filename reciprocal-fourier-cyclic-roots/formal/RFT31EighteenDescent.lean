module

public import RFT31EighteenStatement
public import RFT31EighteenMovement
import RFT31SignedActionArrows
import RFT31FifthSigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {f : Origin → Target}

theorem retract (k : Blocks) : block (pick k) = k := by
  cases k with
  | inl j => exact congrArg Sum.inl (activeLabel j)
  | inr j => rfl

theorem role : block (.inl 16) = .inl 0 ∧ pick (.inl 0) = .inl 0 := by decide

theorem admissible (hs : sampleGate D) (i : Origin) : clean (supplied D i) :=
  shortClean (shortSource hs i)

theorem pull (hs : sampleGate D) (i : Origin) :
    tracked (supplied D (pick (block i))) (supplied D i) := by
  cases i with
  | inl j => exact moving_of_fixed (fixedArrows hs.1 j)
  | inr k => exact same (admissible hs (.inr k))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

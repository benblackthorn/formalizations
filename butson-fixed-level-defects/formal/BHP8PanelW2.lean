module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardW2

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Exact matrix of the second-axis map in the second block with common denominator `24`. -/
@[expose] def sheet : Sheet where
  den := 24
  nz := by decide
  num := square
    (sixWay cr44 cr50 cr27 cr4 cr5 cr27)
    (sixWay cr0 cr8 cr27 cr48 cr49 cr27)
    (sixWay cr27 cr27 cr43 cr33 cr13 cr2)
    (sixWay cr17 cr29 cr31 cr27 cr27 cr32)
    (sixWay cr35 cr24 cr16 cr27 cr27 cr15)
    (sixWay cr27 cr27 cr1 cr14 cr34 cr42)

end BoardW2

end Butson.EightMoment.Exact.Packet

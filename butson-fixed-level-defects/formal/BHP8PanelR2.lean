module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardR2

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Exact matrix of the first-axis projection in the second block with common denominator `24`. -/
@[expose] def sheet : Sheet where
  den := 24
  nz := by decide
  num := square
    (sixWay cr50 cr44 cr27 cr5 cr4 cr27)
    (sixWay cr8 cr0 cr27 cr49 cr48 cr27)
    (sixWay cr27 cr27 cr2 cr13 cr33 cr43)
    (sixWay cr29 cr17 cr32 cr27 cr27 cr31)
    (sixWay cr24 cr35 cr15 cr27 cr27 cr16)
    (sixWay cr27 cr27 cr42 cr34 cr14 cr1)

end BoardR2

end Butson.EightMoment.Exact.Packet

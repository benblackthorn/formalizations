module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardR

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Exact matrix of the first-axis projection in the first block with common denominator `120`. -/
@[expose] def sheet : Sheet where
  den := 120
  nz := by decide
  num := square
    (sixWay cr45 cr10 cr9 cr47 cr46 cr9)
    (sixWay cr3 cr52 cr51 cr6 cr7 cr51)
    (sixWay cr28 cr28 cr53 cr38 cr18 cr11)
    (sixWay cr30 cr22 cr20 cr40 cr40 cr21)
    (sixWay cr25 cr41 cr37 cr23 cr23 cr36)
    (sixWay cr26 cr26 cr12 cr19 cr39 cr54)

end BoardR

end Butson.EightMoment.Exact.Packet

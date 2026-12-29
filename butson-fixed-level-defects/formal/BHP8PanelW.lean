module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardW

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Exact matrix of the second-axis map in the first block with common denominator `120`. -/
@[expose] def sheet : Sheet where
  den := 120
  nz := by decide
  num := square
    (sixWay cr10 cr45 cr9 cr46 cr47 cr9)
    (sixWay cr52 cr3 cr51 cr7 cr6 cr51)
    (sixWay cr28 cr28 cr11 cr18 cr38 cr53)
    (sixWay cr22 cr30 cr21 cr40 cr40 cr20)
    (sixWay cr41 cr25 cr36 cr23 cr23 cr37)
    (sixWay cr26 cr26 cr54 cr39 cr19 cr12)

end BoardW

end Butson.EightMoment.Exact.Packet

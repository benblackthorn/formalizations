module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardJ

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `60J` at seed cells `(0,0)`, `(1,0)`, `(3,1)`, `(4,1)`, with 20 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq13 cq28 cq19)
    (sixWay cq19 cq19 cq19 cq28 cq13 cq19)
    (sixWay cq18 cq18 cq21 cq21 cq21 cq21)
    (sixWay cq19 cq19 cq28 cq19 cq19 cq13)
    (sixWay cq19 cq19 cq13 cq19 cq19 cq28)
    (sixWay cq22 cq22 cq17 cq17 cq17 cq17)

/-- Row of `60J` at seed cells `(0,1)`, `(1,1)`, `(3,0)`, `(4,0)`, with 20 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq28 cq13 cq19)
    (sixWay cq19 cq19 cq19 cq13 cq28 cq19)
    (sixWay cq22 cq22 cq17 cq17 cq17 cq17)
    (sixWay cq19 cq19 cq13 cq19 cq19 cq28)
    (sixWay cq19 cq19 cq28 cq19 cq19 cq13)
    (sixWay cq18 cq18 cq21 cq21 cq21 cq21)

/-- Row of `60J` at seed cells `(0,3)`, `(1,3)`, `(2,4)`, `(5,4)`, with 20 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq13 cq28 cq19 cq19 cq19 cq19)
    (sixWay cq28 cq13 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq13 cq19 cq19 cq28)
    (sixWay cq21 cq21 cq21 cq18 cq18 cq21)
    (sixWay cq17 cq17 cq17 cq22 cq22 cq17)
    (sixWay cq19 cq19 cq28 cq19 cq19 cq13)

/-- Row of `60J` at seed cells `(0,4)`, `(1,4)`, `(2,3)`, `(5,3)`, with 20 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq28 cq13 cq19 cq19 cq19 cq19)
    (sixWay cq13 cq28 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq28 cq19 cq19 cq13)
    (sixWay cq17 cq17 cq17 cq22 cq22 cq17)
    (sixWay cq21 cq21 cq21 cq18 cq18 cq21)
    (sixWay cq19 cq19 cq13 cq19 cq19 cq28)

/-- Row of `60J` at seed cells `(2,2)`, `(3,5)`, `(4,5)`, `(5,2)`, with 20 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq21 cq21 cq18 cq21 cq21 cq18)
    (sixWay cq17 cq17 cq22 cq17 cq17 cq22)
    (sixWay cq19 cq19 cq19 cq28 cq13 cq19)
    (sixWay cq28 cq13 cq19 cq19 cq19 cq19)
    (sixWay cq13 cq28 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq13 cq28 cq19)

/-- Row of `60J` at seed cells `(2,5)`, `(3,2)`, `(4,2)`, `(5,5)`, with 20 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq17 cq17 cq22 cq17 cq17 cq22)
    (sixWay cq21 cq21 cq18 cq21 cq21 cq18)
    (sixWay cq19 cq19 cq19 cq13 cq28 cq19)
    (sixWay cq13 cq28 cq19 cq19 cq19 cq19)
    (sixWay cq28 cq13 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq28 cq13 cq19)

/-- Exact matrix of the first transverse map with common denominator `60`. -/
@[expose] def sheet : Sheet where
  den := 60
  nz := by decide
  num := square
    (sixWay row0 row1 cr27 row3 row4 cr27)
    (sixWay row0 row1 cr27 row3 row4 cr27)
    (sixWay cr27 cr27 row14 row4 row3 row17)
    (sixWay row1 row0 row17 cr27 cr27 row14)
    (sixWay row1 row0 row17 cr27 cr27 row14)
    (sixWay cr27 cr27 row14 row4 row3 row17)

end BoardJ

end Butson.EightMoment.Exact.Packet

module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardJ2

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `36J₂` at seed cells `(0,0)`, `(1,0)`, `(3,0)`, `(4,0)`, with 16 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq9 cq24 cq19)
    (sixWay cq19 cq19 cq19 cq24 cq9 cq19)
    (sixWay cq19 cq19 cq17 cq21 cq21 cq17)
    (sixWay cq19 cq19 cq9 cq19 cq19 cq24)
    (sixWay cq19 cq19 cq24 cq19 cq19 cq9)
    (sixWay cq19 cq19 cq21 cq17 cq17 cq21)

/-- Row of `36J₂` at seed cells `(0,1)`, `(1,1)`, `(3,1)`, `(4,1)`, with 16 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq24 cq9 cq19)
    (sixWay cq19 cq19 cq19 cq9 cq24 cq19)
    (sixWay cq19 cq19 cq21 cq17 cq17 cq21)
    (sixWay cq19 cq19 cq24 cq19 cq19 cq9)
    (sixWay cq19 cq19 cq9 cq19 cq19 cq24)
    (sixWay cq19 cq19 cq17 cq21 cq21 cq17)

/-- Row of `36J₂` at seed cells `(0,2)`, `(1,2)`, with 16 nonzero entries. -/
@[expose] def row2 : Site → Quad :=
  square
    (sixWay cq22 cq22 cq19 cq18 cq18 cq19)
    (sixWay cq18 cq18 cq19 cq22 cq22 cq19)
    (sixWay cq19 cq19 cq19 cq11 cq26 cq19)
    (sixWay cq26 cq11 cq19 cq19 cq19 cq19)
    (sixWay cq11 cq26 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq26 cq11 cq19)

/-- Row of `36J₂` at seed cells `(0,3)`, `(1,3)`, `(2,3)`, `(5,3)`, with 16 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq9 cq24 cq19 cq19 cq19 cq19)
    (sixWay cq24 cq9 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq24 cq19 cq19 cq9)
    (sixWay cq21 cq21 cq17 cq19 cq19 cq17)
    (sixWay cq17 cq17 cq21 cq19 cq19 cq21)
    (sixWay cq19 cq19 cq9 cq19 cq19 cq24)

/-- Row of `36J₂` at seed cells `(0,4)`, `(1,4)`, `(2,4)`, `(5,4)`, with 16 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq24 cq9 cq19 cq19 cq19 cq19)
    (sixWay cq9 cq24 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq9 cq19 cq19 cq24)
    (sixWay cq17 cq17 cq21 cq19 cq19 cq21)
    (sixWay cq21 cq21 cq17 cq19 cq19 cq17)
    (sixWay cq19 cq19 cq24 cq19 cq19 cq9)

/-- Row of `36J₂` at seed cells `(0,5)`, `(1,5)`, with 16 nonzero entries. -/
@[expose] def row5 : Site → Quad :=
  square
    (sixWay cq18 cq18 cq19 cq22 cq22 cq19)
    (sixWay cq22 cq22 cq19 cq18 cq18 cq19)
    (sixWay cq19 cq19 cq19 cq26 cq11 cq19)
    (sixWay cq11 cq26 cq19 cq19 cq19 cq19)
    (sixWay cq26 cq11 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq11 cq26 cq19)

/-- Row of `36J₂` at seed cells `(2,0)`, `(5,0)`, with 16 nonzero entries. -/
@[expose] def row12 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq26 cq11 cq19)
    (sixWay cq19 cq19 cq19 cq11 cq26 cq19)
    (sixWay cq19 cq19 cq22 cq18 cq18 cq22)
    (sixWay cq19 cq19 cq26 cq19 cq19 cq11)
    (sixWay cq19 cq19 cq11 cq19 cq19 cq26)
    (sixWay cq19 cq19 cq18 cq22 cq22 cq18)

/-- Row of `36J₂` at seed cells `(2,1)`, `(5,1)`, with 16 nonzero entries. -/
@[expose] def row13 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq11 cq26 cq19)
    (sixWay cq19 cq19 cq19 cq26 cq11 cq19)
    (sixWay cq19 cq19 cq18 cq22 cq22 cq18)
    (sixWay cq19 cq19 cq11 cq19 cq19 cq26)
    (sixWay cq19 cq19 cq26 cq19 cq19 cq11)
    (sixWay cq19 cq19 cq22 cq18 cq18 cq22)

/-- Row of `36J₂` at seed cells `(2,2)`, `(3,2)`, `(4,2)`, `(5,2)`, with 16 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq17 cq17 cq19 cq21 cq21 cq19)
    (sixWay cq21 cq21 cq19 cq17 cq17 cq19)
    (sixWay cq19 cq19 cq19 cq24 cq9 cq19)
    (sixWay cq9 cq24 cq19 cq19 cq19 cq19)
    (sixWay cq24 cq9 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq9 cq24 cq19)

/-- Row of `36J₂` at seed cells `(2,5)`, `(3,5)`, `(4,5)`, `(5,5)`, with 16 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq21 cq21 cq19 cq17 cq17 cq19)
    (sixWay cq17 cq17 cq19 cq21 cq21 cq19)
    (sixWay cq19 cq19 cq19 cq9 cq24 cq19)
    (sixWay cq24 cq9 cq19 cq19 cq19 cq19)
    (sixWay cq9 cq24 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq19 cq24 cq9 cq19)

/-- Row of `36J₂` at seed cells `(3,3)`, `(4,3)`, with 16 nonzero entries. -/
@[expose] def row21 : Site → Quad :=
  square
    (sixWay cq26 cq11 cq19 cq19 cq19 cq19)
    (sixWay cq11 cq26 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq11 cq19 cq19 cq26)
    (sixWay cq18 cq18 cq22 cq19 cq19 cq22)
    (sixWay cq22 cq22 cq18 cq19 cq19 cq18)
    (sixWay cq19 cq19 cq26 cq19 cq19 cq11)

/-- Row of `36J₂` at seed cells `(3,4)`, `(4,4)`, with 16 nonzero entries. -/
@[expose] def row22 : Site → Quad :=
  square
    (sixWay cq11 cq26 cq19 cq19 cq19 cq19)
    (sixWay cq26 cq11 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq19 cq26 cq19 cq19 cq11)
    (sixWay cq22 cq22 cq18 cq19 cq19 cq18)
    (sixWay cq18 cq18 cq22 cq19 cq19 cq22)
    (sixWay cq19 cq19 cq11 cq19 cq19 cq26)

/-- Exact matrix of the second transverse map with common denominator `36`. -/
@[expose] def sheet : Sheet where
  den := 36
  nz := by decide
  num := square
    (sixWay row0 row1 row2 row3 row4 row5)
    (sixWay row0 row1 row2 row3 row4 row5)
    (sixWay row12 row13 row14 row3 row4 row17)
    (sixWay row0 row1 row14 row21 row22 row17)
    (sixWay row0 row1 row14 row21 row22 row17)
    (sixWay row12 row13 row14 row3 row4 row17)

end BoardJ2

end Butson.EightMoment.Exact.Packet

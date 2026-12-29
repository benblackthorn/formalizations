module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardL

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `24L` at seed cell `(0,0)`, with 20 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq38 cq0 cq19 cq3 cq3 cq19)
    (sixWay cq5 cq0 cq19 cq35 cq35 cq19)
    (sixWay cq2 cq33 cq3 cq19 cq19 cq35)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq35 cq19 cq19 cq3)

/-- Row of `24L` at seed cell `(0,1)`, with 20 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq0 cq38 cq19 cq3 cq3 cq19)
    (sixWay cq0 cq5 cq19 cq35 cq35 cq19)
    (sixWay cq33 cq2 cq35 cq19 cq19 cq3)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq3 cq19 cq19 cq35)

/-- Row of `24L` at seed cells `(0,2)`, `(1,2)`, with 12 nonzero entries. -/
@[expose] def row2 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq36 cq19 cq19 cq4)
    (sixWay cq19 cq19 cq36 cq19 cq19 cq4)
    (sixWay cq19 cq19 cq2 cq19 cq19 cq33)
    (sixWay cq19 cq19 cq2 cq19 cq19 cq33)
    (sixWay cq19 cq19 cq2 cq19 cq19 cq33)
    (sixWay cq19 cq19 cq2 cq19 cq19 cq33)

/-- Row of `24L` at seed cell `(0,3)`, with 20 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq3 cq3 cq19 cq38 cq0 cq19)
    (sixWay cq35 cq35 cq19 cq5 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq35 cq2 cq33 cq3)
    (sixWay cq19 cq19 cq3 cq2 cq33 cq35)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `24L` at seed cell `(0,4)`, with 20 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq3 cq3 cq19 cq0 cq38 cq19)
    (sixWay cq35 cq35 cq19 cq0 cq5 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq3 cq33 cq2 cq35)
    (sixWay cq19 cq19 cq35 cq33 cq2 cq3)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `24L` at seed cells `(0,5)`, `(1,5)`, with 12 nonzero entries. -/
@[expose] def row5 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq4 cq19 cq19 cq36)
    (sixWay cq19 cq19 cq4 cq19 cq19 cq36)
    (sixWay cq19 cq19 cq33 cq19 cq19 cq2)
    (sixWay cq19 cq19 cq33 cq19 cq19 cq2)
    (sixWay cq19 cq19 cq33 cq19 cq19 cq2)
    (sixWay cq19 cq19 cq33 cq19 cq19 cq2)

/-- Row of `24L` at seed cell `(1,0)`, with 20 nonzero entries. -/
@[expose] def row6 : Site → Quad :=
  square
    (sixWay cq5 cq0 cq19 cq35 cq35 cq19)
    (sixWay cq38 cq0 cq19 cq3 cq3 cq19)
    (sixWay cq2 cq33 cq35 cq19 cq19 cq3)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq3 cq19 cq19 cq35)

/-- Row of `24L` at seed cell `(1,1)`, with 20 nonzero entries. -/
@[expose] def row7 : Site → Quad :=
  square
    (sixWay cq0 cq5 cq19 cq35 cq35 cq19)
    (sixWay cq0 cq38 cq19 cq3 cq3 cq19)
    (sixWay cq33 cq2 cq3 cq19 cq19 cq35)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq35 cq19 cq19 cq3)

/-- Row of `24L` at seed cell `(1,3)`, with 20 nonzero entries. -/
@[expose] def row9 : Site → Quad :=
  square
    (sixWay cq35 cq35 cq19 cq5 cq0 cq19)
    (sixWay cq3 cq3 cq19 cq38 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq3 cq2 cq33 cq35)
    (sixWay cq19 cq19 cq35 cq2 cq33 cq3)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `24L` at seed cell `(1,4)`, with 20 nonzero entries. -/
@[expose] def row10 : Site → Quad :=
  square
    (sixWay cq35 cq35 cq19 cq0 cq5 cq19)
    (sixWay cq3 cq3 cq19 cq0 cq38 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq35 cq33 cq2 cq3)
    (sixWay cq19 cq19 cq3 cq33 cq2 cq35)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `24L` at seed cells `(2,0)`, `(5,0)`, with 12 nonzero entries. -/
@[expose] def row12 : Site → Quad :=
  square
    (sixWay cq2 cq33 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq19 cq19 cq19 cq19)
    (sixWay cq36 cq4 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq19 cq19 cq19 cq19)
    (sixWay cq36 cq4 cq19 cq19 cq19 cq19)

/-- Row of `24L` at seed cells `(2,1)`, `(5,1)`, with 12 nonzero entries. -/
@[expose] def row13 : Site → Quad :=
  square
    (sixWay cq33 cq2 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq19 cq19 cq19 cq19)
    (sixWay cq4 cq36 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq19 cq19 cq19 cq19)
    (sixWay cq4 cq36 cq19 cq19 cq19 cq19)

/-- Row of `24L` at seed cell `(2,2)`, with 20 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq3 cq35 cq2 cq19 cq19 cq33)
    (sixWay cq35 cq3 cq2 cq19 cq19 cq33)
    (sixWay cq19 cq19 cq38 cq3 cq3 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq5 cq35 cq35 cq0)

/-- Row of `24L` at seed cell `(2,3)`, with 20 nonzero entries. -/
@[expose] def row15 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq3 cq38 cq0 cq3)
    (sixWay cq3 cq35 cq19 cq2 cq33 cq19)
    (sixWay cq35 cq3 cq19 cq2 cq33 cq19)
    (sixWay cq19 cq19 cq35 cq5 cq0 cq35)

/-- Row of `24L` at seed cell `(2,4)`, with 20 nonzero entries. -/
@[expose] def row16 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq3 cq0 cq38 cq3)
    (sixWay cq35 cq3 cq19 cq33 cq2 cq19)
    (sixWay cq3 cq35 cq19 cq33 cq2 cq19)
    (sixWay cq19 cq19 cq35 cq0 cq5 cq35)

/-- Row of `24L` at seed cell `(2,5)`, with 20 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq35 cq3 cq33 cq19 cq19 cq2)
    (sixWay cq3 cq35 cq33 cq19 cq19 cq2)
    (sixWay cq19 cq19 cq0 cq3 cq3 cq38)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq35 cq35 cq5)

/-- Row of `24L` at seed cell `(3,0)`, with 20 nonzero entries. -/
@[expose] def row18 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq19 cq3 cq35 cq19)
    (sixWay cq38 cq0 cq3 cq19 cq19 cq3)
    (sixWay cq5 cq0 cq35 cq19 cq19 cq35)
    (sixWay cq2 cq33 cq19 cq35 cq3 cq19)

/-- Row of `24L` at seed cell `(3,1)`, with 20 nonzero entries. -/
@[expose] def row19 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq19 cq35 cq3 cq19)
    (sixWay cq0 cq38 cq3 cq19 cq19 cq3)
    (sixWay cq0 cq5 cq35 cq19 cq19 cq35)
    (sixWay cq33 cq2 cq19 cq3 cq35 cq19)

/-- Row of `24L` at seed cell `(3,2)`, with 20 nonzero entries. -/
@[expose] def row20 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq2 cq35 cq3 cq33)
    (sixWay cq19 cq19 cq2 cq3 cq35 cq33)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq3 cq3 cq38 cq19 cq19 cq0)
    (sixWay cq35 cq35 cq5 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `24L` at seed cells `(3,3)`, `(4,3)`, with 12 nonzero entries. -/
@[expose] def row21 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq2 cq33 cq19)
    (sixWay cq19 cq19 cq19 cq2 cq33 cq19)
    (sixWay cq19 cq19 cq19 cq2 cq33 cq19)
    (sixWay cq19 cq19 cq19 cq36 cq4 cq19)
    (sixWay cq19 cq19 cq19 cq36 cq4 cq19)
    (sixWay cq19 cq19 cq19 cq2 cq33 cq19)

/-- Row of `24L` at seed cells `(3,4)`, `(4,4)`, with 12 nonzero entries. -/
@[expose] def row22 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq33 cq2 cq19)
    (sixWay cq19 cq19 cq19 cq33 cq2 cq19)
    (sixWay cq19 cq19 cq19 cq33 cq2 cq19)
    (sixWay cq19 cq19 cq19 cq4 cq36 cq19)
    (sixWay cq19 cq19 cq19 cq4 cq36 cq19)
    (sixWay cq19 cq19 cq19 cq33 cq2 cq19)

/-- Row of `24L` at seed cell `(3,5)`, with 20 nonzero entries. -/
@[expose] def row23 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq33 cq3 cq35 cq2)
    (sixWay cq19 cq19 cq33 cq35 cq3 cq2)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq3 cq3 cq0 cq19 cq19 cq38)
    (sixWay cq35 cq35 cq0 cq19 cq19 cq5)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `24L` at seed cell `(4,0)`, with 20 nonzero entries. -/
@[expose] def row24 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq2 cq33 cq19 cq35 cq3 cq19)
    (sixWay cq5 cq0 cq35 cq19 cq19 cq35)
    (sixWay cq38 cq0 cq3 cq19 cq19 cq3)
    (sixWay cq2 cq33 cq19 cq3 cq35 cq19)

/-- Row of `24L` at seed cell `(4,1)`, with 20 nonzero entries. -/
@[expose] def row25 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq33 cq2 cq19 cq3 cq35 cq19)
    (sixWay cq0 cq5 cq35 cq19 cq19 cq35)
    (sixWay cq0 cq38 cq3 cq19 cq19 cq3)
    (sixWay cq33 cq2 cq19 cq35 cq3 cq19)

/-- Row of `24L` at seed cell `(4,2)`, with 20 nonzero entries. -/
@[expose] def row26 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq2 cq3 cq35 cq33)
    (sixWay cq19 cq19 cq2 cq35 cq3 cq33)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq35 cq35 cq5 cq19 cq19 cq0)
    (sixWay cq3 cq3 cq38 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `24L` at seed cell `(4,5)`, with 20 nonzero entries. -/
@[expose] def row29 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq33 cq35 cq3 cq2)
    (sixWay cq19 cq19 cq33 cq3 cq35 cq2)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq35 cq35 cq0 cq19 cq19 cq5)
    (sixWay cq3 cq3 cq0 cq19 cq19 cq38)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `24L` at seed cell `(5,2)`, with 20 nonzero entries. -/
@[expose] def row32 : Site → Quad :=
  square
    (sixWay cq35 cq3 cq2 cq19 cq19 cq33)
    (sixWay cq3 cq35 cq2 cq19 cq19 cq33)
    (sixWay cq19 cq19 cq5 cq35 cq35 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq38 cq3 cq3 cq0)

/-- Row of `24L` at seed cell `(5,3)`, with 20 nonzero entries. -/
@[expose] def row33 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq35 cq5 cq0 cq35)
    (sixWay cq35 cq3 cq19 cq2 cq33 cq19)
    (sixWay cq3 cq35 cq19 cq2 cq33 cq19)
    (sixWay cq19 cq19 cq3 cq38 cq0 cq3)

/-- Row of `24L` at seed cell `(5,4)`, with 20 nonzero entries. -/
@[expose] def row34 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq35 cq0 cq5 cq35)
    (sixWay cq3 cq35 cq19 cq33 cq2 cq19)
    (sixWay cq35 cq3 cq19 cq33 cq2 cq19)
    (sixWay cq19 cq19 cq3 cq0 cq38 cq3)

/-- Row of `24L` at seed cell `(5,5)`, with 20 nonzero entries. -/
@[expose] def row35 : Site → Quad :=
  square
    (sixWay cq3 cq35 cq33 cq19 cq19 cq2)
    (sixWay cq35 cq3 cq33 cq19 cq19 cq2)
    (sixWay cq19 cq19 cq0 cq35 cq35 cq5)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq3 cq3 cq38)

/-- Exact matrix of the second rank-nine projection with common denominator `24`. -/
@[expose] def sheet : Sheet where
  den := 24
  nz := by decide
  num := square
    (sixWay row0 row1 row2 row3 row4 row5)
    (sixWay row6 row7 row2 row9 row10 row5)
    (sixWay row12 row13 row14 row15 row16 row17)
    (sixWay row18 row19 row20 row21 row22 row23)
    (sixWay row24 row25 row26 row21 row22 row29)
    (sixWay row12 row13 row32 row33 row34 row35)

end BoardL

end Butson.EightMoment.Exact.Packet

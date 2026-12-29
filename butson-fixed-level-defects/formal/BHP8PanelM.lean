module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardM

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `12M` at seed cell `(0,0)`, with 20 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq37 cq35 cq30 cq30 cq30 cq30)
    (sixWay cq35 cq30 cq0 cq0 cq0 cq0)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(0,1)`, with 20 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq35 cq37 cq30 cq30 cq30 cq30)
    (sixWay cq30 cq35 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(0,2)`, with 18 nonzero entries. -/
@[expose] def row2 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq39 cq30 cq30 cq19)
    (sixWay cq0 cq0 cq19 cq0 cq0 cq36)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12M` at seed cell `(0,3)`, with 20 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq30 cq37 cq35 cq30)
    (sixWay cq0 cq0 cq0 cq35 cq30 cq0)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12M` at seed cell `(0,4)`, with 20 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq30 cq35 cq37 cq30)
    (sixWay cq0 cq0 cq0 cq30 cq35 cq0)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12M` at seed cell `(0,5)`, with 18 nonzero entries. -/
@[expose] def row5 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq19 cq30 cq30 cq39)
    (sixWay cq0 cq0 cq36 cq0 cq0 cq19)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12M` at seed cell `(1,0)`, with 20 nonzero entries. -/
@[expose] def row6 : Site → Quad :=
  square
    (sixWay cq35 cq30 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq35 cq30 cq30 cq30 cq30)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(1,1)`, with 20 nonzero entries. -/
@[expose] def row7 : Site → Quad :=
  square
    (sixWay cq30 cq35 cq0 cq0 cq0 cq0)
    (sixWay cq35 cq37 cq30 cq30 cq30 cq30)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(1,2)`, with 18 nonzero entries. -/
@[expose] def row8 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq19 cq0 cq0 cq36)
    (sixWay cq30 cq30 cq39 cq30 cq30 cq19)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12M` at seed cell `(1,3)`, with 20 nonzero entries. -/
@[expose] def row9 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq0 cq35 cq30 cq0)
    (sixWay cq30 cq30 cq30 cq37 cq35 cq30)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12M` at seed cell `(1,4)`, with 20 nonzero entries. -/
@[expose] def row10 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq0 cq30 cq35 cq0)
    (sixWay cq30 cq30 cq30 cq35 cq37 cq30)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12M` at seed cell `(1,5)`, with 18 nonzero entries. -/
@[expose] def row11 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq36 cq0 cq0 cq19)
    (sixWay cq30 cq30 cq19 cq30 cq30 cq39)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12M` at seed cell `(2,0)`, with 18 nonzero entries. -/
@[expose] def row12 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq39 cq19 cq30 cq30 cq30 cq30)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq36 cq0 cq0 cq0 cq0)

/-- Row of `12M` at seed cell `(2,1)`, with 18 nonzero entries. -/
@[expose] def row13 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq39 cq30 cq30 cq30 cq30)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq36 cq19 cq0 cq0 cq0 cq0)

/-- Row of `12M` at seed cell `(2,2)`, with 20 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq30 cq30 cq37 cq30 cq30 cq35)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq0 cq0 cq35 cq0 cq0 cq30)

/-- Row of `12M` at seed cell `(2,3)`, with 20 nonzero entries. -/
@[expose] def row15 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq30 cq30 cq30 cq37 cq35 cq30)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq0 cq0 cq0 cq35 cq30 cq0)

/-- Row of `12M` at seed cell `(2,4)`, with 20 nonzero entries. -/
@[expose] def row16 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq30 cq30 cq30 cq35 cq37 cq30)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq0 cq0 cq0 cq30 cq35 cq0)

/-- Row of `12M` at seed cell `(2,5)`, with 20 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq30 cq30 cq35 cq30 cq30 cq37)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq0 cq0 cq30 cq0 cq0 cq35)

/-- Row of `12M` at seed cell `(3,0)`, with 20 nonzero entries. -/
@[expose] def row18 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq37 cq35 cq30 cq30 cq30 cq30)
    (sixWay cq35 cq30 cq0 cq0 cq0 cq0)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(3,1)`, with 20 nonzero entries. -/
@[expose] def row19 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq35 cq37 cq30 cq30 cq30 cq30)
    (sixWay cq30 cq35 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(3,2)`, with 20 nonzero entries. -/
@[expose] def row20 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq30 cq30 cq37 cq30 cq30 cq35)
    (sixWay cq0 cq0 cq35 cq0 cq0 cq30)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12M` at seed cell `(3,3)`, with 18 nonzero entries. -/
@[expose] def row21 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq30 cq30 cq30 cq39 cq19 cq30)
    (sixWay cq0 cq0 cq0 cq19 cq36 cq0)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12M` at seed cell `(3,4)`, with 18 nonzero entries. -/
@[expose] def row22 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq30 cq30 cq30 cq19 cq39 cq30)
    (sixWay cq0 cq0 cq0 cq36 cq19 cq0)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12M` at seed cell `(3,5)`, with 20 nonzero entries. -/
@[expose] def row23 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq30 cq30 cq35 cq30 cq30 cq37)
    (sixWay cq0 cq0 cq30 cq0 cq0 cq35)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12M` at seed cell `(4,0)`, with 20 nonzero entries. -/
@[expose] def row24 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq35 cq30 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq35 cq30 cq30 cq30 cq30)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(4,1)`, with 20 nonzero entries. -/
@[expose] def row25 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq35 cq0 cq0 cq0 cq0)
    (sixWay cq35 cq37 cq30 cq30 cq30 cq30)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)

/-- Row of `12M` at seed cell `(4,2)`, with 20 nonzero entries. -/
@[expose] def row26 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq0 cq0 cq35 cq0 cq0 cq30)
    (sixWay cq30 cq30 cq37 cq30 cq30 cq35)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12M` at seed cell `(4,3)`, with 18 nonzero entries. -/
@[expose] def row27 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq0 cq0 cq0 cq19 cq36 cq0)
    (sixWay cq30 cq30 cq30 cq39 cq19 cq30)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12M` at seed cell `(4,4)`, with 18 nonzero entries. -/
@[expose] def row28 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq0 cq0 cq0 cq36 cq19 cq0)
    (sixWay cq30 cq30 cq30 cq19 cq39 cq30)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12M` at seed cell `(4,5)`, with 20 nonzero entries. -/
@[expose] def row29 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq0 cq0 cq30 cq0 cq0 cq35)
    (sixWay cq30 cq30 cq35 cq30 cq30 cq37)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12M` at seed cell `(5,0)`, with 18 nonzero entries. -/
@[expose] def row30 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq36 cq0 cq0 cq0 cq0)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq39 cq19 cq30 cq30 cq30 cq30)

/-- Row of `12M` at seed cell `(5,1)`, with 18 nonzero entries. -/
@[expose] def row31 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq36 cq19 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq19 cq39 cq30 cq30 cq30 cq30)

/-- Row of `12M` at seed cell `(5,2)`, with 20 nonzero entries. -/
@[expose] def row32 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq0 cq0 cq35 cq0 cq0 cq30)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq30 cq30 cq37 cq30 cq30 cq35)

/-- Row of `12M` at seed cell `(5,3)`, with 20 nonzero entries. -/
@[expose] def row33 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq0 cq0 cq0 cq35 cq30 cq0)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq30 cq30 cq30 cq37 cq35 cq30)

/-- Row of `12M` at seed cell `(5,4)`, with 20 nonzero entries. -/
@[expose] def row34 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq0 cq0 cq0 cq30 cq35 cq0)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq30 cq30 cq30 cq35 cq37 cq30)

/-- Row of `12M` at seed cell `(5,5)`, with 20 nonzero entries. -/
@[expose] def row35 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq0 cq0 cq30 cq0 cq0 cq35)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq30 cq30 cq35 cq30 cq30 cq37)

/-- Exact matrix of the rank-eighteen complementary projection with common denominator `12`. -/
@[expose] def sheet : Sheet where
  den := 12
  nz := by decide
  num := square
    (sixWay row0 row1 row2 row3 row4 row5)
    (sixWay row6 row7 row8 row9 row10 row11)
    (sixWay row12 row13 row14 row15 row16 row17)
    (sixWay row18 row19 row20 row21 row22 row23)
    (sixWay row24 row25 row26 row27 row28 row29)
    (sixWay row30 row31 row32 row33 row34 row35)

end BoardM

end Butson.EightMoment.Exact.Packet

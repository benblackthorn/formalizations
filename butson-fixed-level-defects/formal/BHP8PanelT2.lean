module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardT2

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `36T₂` at seed cell `(0,0)`, with 36 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq31 cq37 cq37 cq37 cq37 cq37)
    (sixWay cq37 cq0 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)

/-- Row of `36T₂` at seed cell `(0,1)`, with 36 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq37 cq31 cq37 cq37 cq37 cq37)
    (sixWay cq0 cq37 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)

/-- Row of `36T₂` at seed cell `(0,2)`, with 36 nonzero entries. -/
@[expose] def row2 : Site → Quad :=
  square
    (sixWay cq37 cq37 cq39 cq37 cq37 cq39)
    (sixWay cq0 cq0 cq39 cq0 cq0 cq4)
    (sixWay cq4 cq39 cq37 cq4 cq4 cq0)
    (sixWay cq4 cq4 cq37 cq39 cq4 cq0)
    (sixWay cq4 cq4 cq37 cq4 cq39 cq0)
    (sixWay cq39 cq4 cq37 cq4 cq4 cq0)

/-- Row of `36T₂` at seed cell `(0,3)`, with 36 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq37 cq37 cq37 cq31 cq37 cq37)
    (sixWay cq0 cq0 cq0 cq37 cq0 cq0)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)

/-- Row of `36T₂` at seed cell `(0,4)`, with 36 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq37 cq37 cq37 cq37 cq31 cq37)
    (sixWay cq0 cq0 cq0 cq0 cq37 cq0)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)

/-- Row of `36T₂` at seed cell `(0,5)`, with 36 nonzero entries. -/
@[expose] def row5 : Site → Quad :=
  square
    (sixWay cq37 cq37 cq39 cq37 cq37 cq39)
    (sixWay cq0 cq0 cq4 cq0 cq0 cq39)
    (sixWay cq39 cq4 cq0 cq4 cq4 cq37)
    (sixWay cq4 cq4 cq0 cq4 cq39 cq37)
    (sixWay cq4 cq4 cq0 cq39 cq4 cq37)
    (sixWay cq4 cq39 cq0 cq4 cq4 cq37)

/-- Row of `36T₂` at seed cell `(1,0)`, with 36 nonzero entries. -/
@[expose] def row6 : Site → Quad :=
  square
    (sixWay cq37 cq0 cq0 cq0 cq0 cq0)
    (sixWay cq31 cq37 cq37 cq37 cq37 cq37)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)

/-- Row of `36T₂` at seed cell `(1,1)`, with 36 nonzero entries. -/
@[expose] def row7 : Site → Quad :=
  square
    (sixWay cq0 cq37 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq31 cq37 cq37 cq37 cq37)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)

/-- Row of `36T₂` at seed cell `(1,2)`, with 36 nonzero entries. -/
@[expose] def row8 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq39 cq0 cq0 cq4)
    (sixWay cq37 cq37 cq39 cq37 cq37 cq39)
    (sixWay cq39 cq4 cq37 cq4 cq4 cq0)
    (sixWay cq4 cq4 cq37 cq4 cq39 cq0)
    (sixWay cq4 cq4 cq37 cq39 cq4 cq0)
    (sixWay cq4 cq39 cq37 cq4 cq4 cq0)

/-- Row of `36T₂` at seed cell `(1,3)`, with 36 nonzero entries. -/
@[expose] def row9 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq0 cq37 cq0 cq0)
    (sixWay cq37 cq37 cq37 cq31 cq37 cq37)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)

/-- Row of `36T₂` at seed cell `(1,4)`, with 36 nonzero entries. -/
@[expose] def row10 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq0 cq0 cq37 cq0)
    (sixWay cq37 cq37 cq37 cq37 cq31 cq37)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)

/-- Row of `36T₂` at seed cell `(1,5)`, with 36 nonzero entries. -/
@[expose] def row11 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq4 cq0 cq0 cq39)
    (sixWay cq37 cq37 cq39 cq37 cq37 cq39)
    (sixWay cq4 cq39 cq0 cq4 cq4 cq37)
    (sixWay cq4 cq4 cq0 cq39 cq4 cq37)
    (sixWay cq4 cq4 cq0 cq4 cq39 cq37)
    (sixWay cq39 cq4 cq0 cq4 cq4 cq37)

/-- Row of `36T₂` at seed cell `(2,0)`, with 36 nonzero entries. -/
@[expose] def row12 : Site → Quad :=
  square
    (sixWay cq37 cq0 cq4 cq4 cq4 cq39)
    (sixWay cq37 cq0 cq39 cq4 cq4 cq4)
    (sixWay cq39 cq39 cq37 cq37 cq37 cq37)
    (sixWay cq37 cq0 cq4 cq4 cq39 cq4)
    (sixWay cq37 cq0 cq4 cq39 cq4 cq4)
    (sixWay cq39 cq4 cq0 cq0 cq0 cq0)

/-- Row of `36T₂` at seed cell `(2,1)`, with 36 nonzero entries. -/
@[expose] def row13 : Site → Quad :=
  square
    (sixWay cq0 cq37 cq39 cq4 cq4 cq4)
    (sixWay cq0 cq37 cq4 cq4 cq4 cq39)
    (sixWay cq39 cq39 cq37 cq37 cq37 cq37)
    (sixWay cq0 cq37 cq4 cq39 cq4 cq4)
    (sixWay cq0 cq37 cq4 cq4 cq39 cq4)
    (sixWay cq4 cq39 cq0 cq0 cq0 cq0)

/-- Row of `36T₂` at seed cell `(2,2)`, with 36 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq37 cq37 cq31 cq37 cq37 cq37)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq0 cq0 cq37 cq0 cq0 cq0)

/-- Row of `36T₂` at seed cell `(2,3)`, with 36 nonzero entries. -/
@[expose] def row15 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq37 cq37 cq37 cq31 cq37 cq37)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq0 cq0 cq0 cq37 cq0 cq0)

/-- Row of `36T₂` at seed cell `(2,4)`, with 36 nonzero entries. -/
@[expose] def row16 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq37 cq37 cq37 cq37 cq31 cq37)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq0 cq0 cq0 cq0 cq37 cq0)

/-- Row of `36T₂` at seed cell `(2,5)`, with 36 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq37 cq37 cq37 cq37 cq37 cq31)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq0 cq0 cq0 cq0 cq0 cq37)

/-- Row of `36T₂` at seed cell `(3,0)`, with 36 nonzero entries. -/
@[expose] def row18 : Site → Quad :=
  square
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq31 cq37 cq37 cq37 cq37 cq37)
    (sixWay cq37 cq0 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)

/-- Row of `36T₂` at seed cell `(3,1)`, with 36 nonzero entries. -/
@[expose] def row19 : Site → Quad :=
  square
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq31 cq37 cq37 cq37 cq37)
    (sixWay cq0 cq37 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)

/-- Row of `36T₂` at seed cell `(3,2)`, with 36 nonzero entries. -/
@[expose] def row20 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq37 cq37 cq31 cq37 cq37 cq37)
    (sixWay cq0 cq0 cq37 cq0 cq0 cq0)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)

/-- Row of `36T₂` at seed cell `(3,3)`, with 36 nonzero entries. -/
@[expose] def row21 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq39 cq37 cq0 cq4)
    (sixWay cq4 cq4 cq4 cq37 cq0 cq39)
    (sixWay cq4 cq39 cq4 cq37 cq0 cq4)
    (sixWay cq37 cq37 cq37 cq39 cq39 cq37)
    (sixWay cq0 cq0 cq0 cq39 cq4 cq0)
    (sixWay cq39 cq4 cq4 cq37 cq0 cq4)

/-- Row of `36T₂` at seed cell `(3,4)`, with 36 nonzero entries. -/
@[expose] def row22 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq4 cq0 cq37 cq39)
    (sixWay cq4 cq4 cq39 cq0 cq37 cq4)
    (sixWay cq39 cq4 cq4 cq0 cq37 cq4)
    (sixWay cq37 cq37 cq37 cq39 cq39 cq37)
    (sixWay cq0 cq0 cq0 cq4 cq39 cq0)
    (sixWay cq4 cq39 cq4 cq0 cq37 cq4)

/-- Row of `36T₂` at seed cell `(3,5)`, with 36 nonzero entries. -/
@[expose] def row23 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq37 cq37 cq37 cq37 cq37 cq31)
    (sixWay cq0 cq0 cq0 cq0 cq0 cq37)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)

/-- Row of `36T₂` at seed cell `(4,0)`, with 36 nonzero entries. -/
@[expose] def row24 : Site → Quad :=
  square
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq4 cq33 cq33 cq4)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)
    (sixWay cq37 cq0 cq0 cq0 cq0 cq0)
    (sixWay cq31 cq37 cq37 cq37 cq37 cq37)
    (sixWay cq37 cq0 cq33 cq4 cq4 cq33)

/-- Row of `36T₂` at seed cell `(4,1)`, with 36 nonzero entries. -/
@[expose] def row25 : Site → Quad :=
  square
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq4 cq33 cq33 cq4)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)
    (sixWay cq0 cq37 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq31 cq37 cq37 cq37 cq37)
    (sixWay cq0 cq37 cq33 cq4 cq4 cq33)

/-- Row of `36T₂` at seed cell `(4,2)`, with 36 nonzero entries. -/
@[expose] def row26 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq0 cq0 cq37 cq0 cq0 cq0)
    (sixWay cq37 cq37 cq31 cq37 cq37 cq37)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)

/-- Row of `36T₂` at seed cell `(4,3)`, with 36 nonzero entries. -/
@[expose] def row27 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq4 cq37 cq0 cq39)
    (sixWay cq4 cq4 cq39 cq37 cq0 cq4)
    (sixWay cq39 cq4 cq4 cq37 cq0 cq4)
    (sixWay cq0 cq0 cq0 cq39 cq4 cq0)
    (sixWay cq37 cq37 cq37 cq39 cq39 cq37)
    (sixWay cq4 cq39 cq4 cq37 cq0 cq4)

/-- Row of `36T₂` at seed cell `(4,4)`, with 36 nonzero entries. -/
@[expose] def row28 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq39 cq0 cq37 cq4)
    (sixWay cq4 cq4 cq4 cq0 cq37 cq39)
    (sixWay cq4 cq39 cq4 cq0 cq37 cq4)
    (sixWay cq0 cq0 cq0 cq4 cq39 cq0)
    (sixWay cq37 cq37 cq37 cq39 cq39 cq37)
    (sixWay cq39 cq4 cq4 cq0 cq37 cq4)

/-- Row of `36T₂` at seed cell `(4,5)`, with 36 nonzero entries. -/
@[expose] def row29 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq0 cq0 cq0 cq0 cq0 cq37)
    (sixWay cq37 cq37 cq37 cq37 cq37 cq31)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)

/-- Row of `36T₂` at seed cell `(5,0)`, with 36 nonzero entries. -/
@[expose] def row30 : Site → Quad :=
  square
    (sixWay cq37 cq0 cq39 cq4 cq4 cq4)
    (sixWay cq37 cq0 cq4 cq4 cq4 cq39)
    (sixWay cq39 cq4 cq0 cq0 cq0 cq0)
    (sixWay cq37 cq0 cq4 cq39 cq4 cq4)
    (sixWay cq37 cq0 cq4 cq4 cq39 cq4)
    (sixWay cq39 cq39 cq37 cq37 cq37 cq37)

/-- Row of `36T₂` at seed cell `(5,1)`, with 36 nonzero entries. -/
@[expose] def row31 : Site → Quad :=
  square
    (sixWay cq0 cq37 cq4 cq4 cq4 cq39)
    (sixWay cq0 cq37 cq39 cq4 cq4 cq4)
    (sixWay cq4 cq39 cq0 cq0 cq0 cq0)
    (sixWay cq0 cq37 cq4 cq4 cq39 cq4)
    (sixWay cq0 cq37 cq4 cq39 cq4 cq4)
    (sixWay cq39 cq39 cq37 cq37 cq37 cq37)

/-- Row of `36T₂` at seed cell `(5,2)`, with 36 nonzero entries. -/
@[expose] def row32 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq4 cq4 cq37 cq33 cq33 cq0)
    (sixWay cq0 cq0 cq37 cq0 cq0 cq0)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq33 cq33 cq37 cq4 cq4 cq0)
    (sixWay cq37 cq37 cq31 cq37 cq37 cq37)

/-- Row of `36T₂` at seed cell `(5,3)`, with 36 nonzero entries. -/
@[expose] def row33 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq33 cq33 cq4 cq37 cq0 cq4)
    (sixWay cq0 cq0 cq0 cq37 cq0 cq0)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq4 cq4 cq33 cq37 cq0 cq33)
    (sixWay cq37 cq37 cq37 cq31 cq37 cq37)

/-- Row of `36T₂` at seed cell `(5,4)`, with 36 nonzero entries. -/
@[expose] def row34 : Site → Quad :=
  square
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq33 cq33 cq4 cq0 cq37 cq4)
    (sixWay cq0 cq0 cq0 cq0 cq37 cq0)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq4 cq4 cq33 cq0 cq37 cq33)
    (sixWay cq37 cq37 cq37 cq37 cq31 cq37)

/-- Row of `36T₂` at seed cell `(5,5)`, with 36 nonzero entries. -/
@[expose] def row35 : Site → Quad :=
  square
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq4 cq4 cq0 cq33 cq33 cq37)
    (sixWay cq0 cq0 cq0 cq0 cq0 cq37)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq33 cq33 cq0 cq4 cq4 cq37)
    (sixWay cq37 cq37 cq37 cq37 cq37 cq31)

/-- Exact matrix of the second untwisted power on the complement with common denominator `36`. -/
@[expose] def sheet : Sheet where
  den := 36
  nz := by decide
  num := square
    (sixWay row0 row1 row2 row3 row4 row5)
    (sixWay row6 row7 row8 row9 row10 row11)
    (sixWay row12 row13 row14 row15 row16 row17)
    (sixWay row18 row19 row20 row21 row22 row23)
    (sixWay row24 row25 row26 row27 row28 row29)
    (sixWay row30 row31 row32 row33 row34 row35)

end BoardT2

end Butson.EightMoment.Exact.Packet

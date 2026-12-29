module

public import BHP8PanelCommonRows

public section

namespace Butson.EightMoment.Exact.Packet

namespace BoardT3

open Butson.EightMoment.Exact.Packet.SharedCoefficientsAndRows

/-- Row of `12T₃` at seed cell `(0,0)`, with 23 nonzero entries. -/
@[expose] def row0 : Site → Quad :=
  square
    (sixWay cq36 cq33 cq32 cq30 cq30 cq34)
    (sixWay cq33 cq19 cq20 cq0 cq0 cq16)
    (sixWay cq32 cq20 cq0 cq19 cq19 cq0)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq34 cq16 cq0 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(0,1)`, with 23 nonzero entries. -/
@[expose] def row1 : Site → Quad :=
  square
    (sixWay cq33 cq36 cq32 cq30 cq30 cq34)
    (sixWay cq19 cq33 cq20 cq0 cq0 cq16)
    (sixWay cq16 cq34 cq0 cq19 cq19 cq0)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq20 cq32 cq0 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(0,2)`, with 28 nonzero entries. -/
@[expose] def row2 : Site → Quad :=
  square
    (sixWay cq32 cq32 cq33 cq34 cq34 cq33)
    (sixWay cq16 cq16 cq33 cq20 cq20 cq2)
    (sixWay cq21 cq2 cq32 cq19 cq19 cq16)
    (sixWay cq19 cq19 cq34 cq2 cq17 cq20)
    (sixWay cq19 cq19 cq34 cq17 cq2 cq20)
    (sixWay cq2 cq21 cq32 cq19 cq19 cq16)

/-- Row of `12T₃` at seed cell `(0,3)`, with 23 nonzero entries. -/
@[expose] def row3 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq34 cq36 cq33 cq32)
    (sixWay cq0 cq0 cq16 cq33 cq19 cq20)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq0 cq32 cq20 cq0)
    (sixWay cq19 cq19 cq0 cq34 cq16 cq0)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12T₃` at seed cell `(0,4)`, with 23 nonzero entries. -/
@[expose] def row4 : Site → Quad :=
  square
    (sixWay cq30 cq30 cq34 cq33 cq36 cq32)
    (sixWay cq0 cq0 cq16 cq19 cq33 cq20)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq0 cq16 cq34 cq0)
    (sixWay cq19 cq19 cq0 cq20 cq32 cq0)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12T₃` at seed cell `(0,5)`, with 28 nonzero entries. -/
@[expose] def row5 : Site → Quad :=
  square
    (sixWay cq34 cq34 cq33 cq32 cq32 cq33)
    (sixWay cq20 cq20 cq2 cq16 cq16 cq33)
    (sixWay cq2 cq17 cq20 cq19 cq19 cq34)
    (sixWay cq19 cq19 cq16 cq21 cq2 cq32)
    (sixWay cq19 cq19 cq16 cq2 cq21 cq32)
    (sixWay cq17 cq2 cq20 cq19 cq19 cq34)

/-- Row of `12T₃` at seed cell `(1,0)`, with 23 nonzero entries. -/
@[expose] def row6 : Site → Quad :=
  square
    (sixWay cq33 cq19 cq16 cq0 cq0 cq20)
    (sixWay cq36 cq33 cq34 cq30 cq30 cq32)
    (sixWay cq32 cq20 cq0 cq19 cq19 cq0)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq34 cq16 cq0 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(1,1)`, with 23 nonzero entries. -/
@[expose] def row7 : Site → Quad :=
  square
    (sixWay cq19 cq33 cq16 cq0 cq0 cq20)
    (sixWay cq33 cq36 cq34 cq30 cq30 cq32)
    (sixWay cq16 cq34 cq0 cq19 cq19 cq0)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq20 cq32 cq0 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(1,2)`, with 28 nonzero entries. -/
@[expose] def row8 : Site → Quad :=
  square
    (sixWay cq20 cq20 cq33 cq16 cq16 cq2)
    (sixWay cq34 cq34 cq33 cq32 cq32 cq33)
    (sixWay cq2 cq17 cq34 cq19 cq19 cq20)
    (sixWay cq19 cq19 cq32 cq21 cq2 cq16)
    (sixWay cq19 cq19 cq32 cq2 cq21 cq16)
    (sixWay cq17 cq2 cq34 cq19 cq19 cq20)

/-- Row of `12T₃` at seed cell `(1,3)`, with 23 nonzero entries. -/
@[expose] def row9 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq20 cq33 cq19 cq16)
    (sixWay cq30 cq30 cq32 cq36 cq33 cq34)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq0 cq32 cq20 cq0)
    (sixWay cq19 cq19 cq0 cq34 cq16 cq0)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)

/-- Row of `12T₃` at seed cell `(1,4)`, with 23 nonzero entries. -/
@[expose] def row10 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq20 cq19 cq33 cq16)
    (sixWay cq30 cq30 cq32 cq33 cq36 cq34)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq0 cq16 cq34 cq0)
    (sixWay cq19 cq19 cq0 cq20 cq32 cq0)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)

/-- Row of `12T₃` at seed cell `(1,5)`, with 28 nonzero entries. -/
@[expose] def row11 : Site → Quad :=
  square
    (sixWay cq16 cq16 cq2 cq20 cq20 cq33)
    (sixWay cq32 cq32 cq33 cq34 cq34 cq33)
    (sixWay cq21 cq2 cq16 cq19 cq19 cq32)
    (sixWay cq19 cq19 cq20 cq2 cq17 cq34)
    (sixWay cq19 cq19 cq20 cq17 cq2 cq34)
    (sixWay cq2 cq21 cq16 cq19 cq19 cq32)

/-- Row of `12T₃` at seed cell `(2,0)`, with 28 nonzero entries. -/
@[expose] def row12 : Site → Quad :=
  square
    (sixWay cq32 cq16 cq21 cq19 cq19 cq2)
    (sixWay cq32 cq16 cq2 cq19 cq19 cq21)
    (sixWay cq33 cq33 cq32 cq34 cq34 cq32)
    (sixWay cq34 cq20 cq19 cq17 cq2 cq19)
    (sixWay cq34 cq20 cq19 cq2 cq17 cq19)
    (sixWay cq33 cq2 cq16 cq20 cq20 cq16)

/-- Row of `12T₃` at seed cell `(2,1)`, with 28 nonzero entries. -/
@[expose] def row13 : Site → Quad :=
  square
    (sixWay cq20 cq34 cq2 cq19 cq19 cq17)
    (sixWay cq20 cq34 cq17 cq19 cq19 cq2)
    (sixWay cq33 cq33 cq34 cq32 cq32 cq34)
    (sixWay cq16 cq32 cq19 cq2 cq21 cq19)
    (sixWay cq16 cq32 cq19 cq21 cq2 cq19)
    (sixWay cq2 cq33 cq20 cq16 cq16 cq20)

/-- Row of `12T₃` at seed cell `(2,2)`, with 23 nonzero entries. -/
@[expose] def row14 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq32 cq19 cq19 cq20)
    (sixWay cq0 cq0 cq34 cq19 cq19 cq16)
    (sixWay cq32 cq34 cq36 cq30 cq30 cq33)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq20 cq16 cq33 cq0 cq0 cq19)

/-- Row of `12T₃` at seed cell `(2,3)`, with 23 nonzero entries. -/
@[expose] def row15 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq34 cq32 cq30 cq36 cq33 cq30)
    (sixWay cq0 cq0 cq19 cq34 cq16 cq19)
    (sixWay cq0 cq0 cq19 cq32 cq20 cq19)
    (sixWay cq16 cq20 cq0 cq33 cq19 cq0)

/-- Row of `12T₃` at seed cell `(2,4)`, with 23 nonzero entries. -/
@[expose] def row16 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq34 cq32 cq30 cq33 cq36 cq30)
    (sixWay cq0 cq0 cq19 cq20 cq32 cq19)
    (sixWay cq0 cq0 cq19 cq16 cq34 cq19)
    (sixWay cq16 cq20 cq0 cq19 cq33 cq0)

/-- Row of `12T₃` at seed cell `(2,5)`, with 23 nonzero entries. -/
@[expose] def row17 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq16 cq19 cq19 cq34)
    (sixWay cq0 cq0 cq20 cq19 cq19 cq32)
    (sixWay cq32 cq34 cq33 cq30 cq30 cq36)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq20 cq16 cq19 cq0 cq0 cq33)

/-- Row of `12T₃` at seed cell `(3,0)`, with 23 nonzero entries. -/
@[expose] def row18 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq34 cq16 cq19 cq0 cq0 cq19)
    (sixWay cq36 cq33 cq30 cq34 cq32 cq30)
    (sixWay cq33 cq19 cq0 cq16 cq20 cq0)
    (sixWay cq32 cq20 cq19 cq0 cq0 cq19)

/-- Row of `12T₃` at seed cell `(3,1)`, with 23 nonzero entries. -/
@[expose] def row19 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq20 cq32 cq19 cq0 cq0 cq19)
    (sixWay cq33 cq36 cq30 cq34 cq32 cq30)
    (sixWay cq19 cq33 cq0 cq16 cq20 cq0)
    (sixWay cq16 cq34 cq19 cq0 cq0 cq19)

/-- Row of `12T₃` at seed cell `(3,2)`, with 23 nonzero entries. -/
@[expose] def row20 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq34 cq0 cq0 cq16)
    (sixWay cq19 cq19 cq32 cq0 cq0 cq20)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq30 cq30 cq36 cq32 cq34 cq33)
    (sixWay cq0 cq0 cq33 cq20 cq16 cq19)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(3,3)`, with 28 nonzero entries. -/
@[expose] def row21 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq2 cq32 cq16 cq21)
    (sixWay cq19 cq19 cq21 cq32 cq16 cq2)
    (sixWay cq17 cq2 cq19 cq34 cq20 cq19)
    (sixWay cq34 cq34 cq32 cq33 cq33 cq32)
    (sixWay cq20 cq20 cq16 cq33 cq2 cq16)
    (sixWay cq2 cq17 cq19 cq34 cq20 cq19)

/-- Row of `12T₃` at seed cell `(3,4)`, with 28 nonzero entries. -/
@[expose] def row22 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq17 cq20 cq34 cq2)
    (sixWay cq19 cq19 cq2 cq20 cq34 cq17)
    (sixWay cq2 cq21 cq19 cq16 cq32 cq19)
    (sixWay cq32 cq32 cq34 cq33 cq33 cq34)
    (sixWay cq16 cq16 cq20 cq2 cq33 cq20)
    (sixWay cq21 cq2 cq19 cq16 cq32 cq19)

/-- Row of `12T₃` at seed cell `(3,5)`, with 23 nonzero entries. -/
@[expose] def row23 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq20 cq0 cq0 cq32)
    (sixWay cq19 cq19 cq16 cq0 cq0 cq34)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq30 cq30 cq33 cq32 cq34 cq36)
    (sixWay cq0 cq0 cq19 cq20 cq16 cq33)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12T₃` at seed cell `(4,0)`, with 23 nonzero entries. -/
@[expose] def row24 : Site → Quad :=
  square
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq30 cq0 cq19 cq19 cq19 cq19)
    (sixWay cq34 cq16 cq19 cq0 cq0 cq19)
    (sixWay cq33 cq19 cq0 cq20 cq16 cq0)
    (sixWay cq36 cq33 cq30 cq32 cq34 cq30)
    (sixWay cq32 cq20 cq19 cq0 cq0 cq19)

/-- Row of `12T₃` at seed cell `(4,1)`, with 23 nonzero entries. -/
@[expose] def row25 : Site → Quad :=
  square
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq0 cq30 cq19 cq19 cq19 cq19)
    (sixWay cq20 cq32 cq19 cq0 cq0 cq19)
    (sixWay cq19 cq33 cq0 cq20 cq16 cq0)
    (sixWay cq33 cq36 cq30 cq32 cq34 cq30)
    (sixWay cq16 cq34 cq19 cq0 cq0 cq19)

/-- Row of `12T₃` at seed cell `(4,2)`, with 23 nonzero entries. -/
@[expose] def row26 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq34 cq0 cq0 cq16)
    (sixWay cq19 cq19 cq32 cq0 cq0 cq20)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq0 cq0 cq33 cq16 cq20 cq19)
    (sixWay cq30 cq30 cq36 cq34 cq32 cq33)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)

/-- Row of `12T₃` at seed cell `(4,3)`, with 28 nonzero entries. -/
@[expose] def row27 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq17 cq34 cq20 cq2)
    (sixWay cq19 cq19 cq2 cq34 cq20 cq17)
    (sixWay cq2 cq21 cq19 cq32 cq16 cq19)
    (sixWay cq16 cq16 cq20 cq33 cq2 cq20)
    (sixWay cq32 cq32 cq34 cq33 cq33 cq34)
    (sixWay cq21 cq2 cq19 cq32 cq16 cq19)

/-- Row of `12T₃` at seed cell `(4,4)`, with 28 nonzero entries. -/
@[expose] def row28 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq2 cq16 cq32 cq21)
    (sixWay cq19 cq19 cq21 cq16 cq32 cq2)
    (sixWay cq17 cq2 cq19 cq20 cq34 cq19)
    (sixWay cq20 cq20 cq16 cq2 cq33 cq16)
    (sixWay cq34 cq34 cq32 cq33 cq33 cq32)
    (sixWay cq2 cq17 cq19 cq20 cq34 cq19)

/-- Row of `12T₃` at seed cell `(4,5)`, with 23 nonzero entries. -/
@[expose] def row29 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq20 cq0 cq0 cq32)
    (sixWay cq19 cq19 cq16 cq0 cq0 cq34)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq0 cq0 cq19 cq16 cq20 cq33)
    (sixWay cq30 cq30 cq33 cq34 cq32 cq36)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)

/-- Row of `12T₃` at seed cell `(5,0)`, with 28 nonzero entries. -/
@[expose] def row30 : Site → Quad :=
  square
    (sixWay cq34 cq20 cq2 cq19 cq19 cq17)
    (sixWay cq34 cq20 cq17 cq19 cq19 cq2)
    (sixWay cq33 cq2 cq20 cq16 cq16 cq20)
    (sixWay cq32 cq16 cq19 cq2 cq21 cq19)
    (sixWay cq32 cq16 cq19 cq21 cq2 cq19)
    (sixWay cq33 cq33 cq34 cq32 cq32 cq34)

/-- Row of `12T₃` at seed cell `(5,1)`, with 28 nonzero entries. -/
@[expose] def row31 : Site → Quad :=
  square
    (sixWay cq16 cq32 cq21 cq19 cq19 cq2)
    (sixWay cq16 cq32 cq2 cq19 cq19 cq21)
    (sixWay cq2 cq33 cq16 cq20 cq20 cq16)
    (sixWay cq20 cq34 cq19 cq17 cq2 cq19)
    (sixWay cq20 cq34 cq19 cq2 cq17 cq19)
    (sixWay cq33 cq33 cq32 cq34 cq34 cq32)

/-- Row of `12T₃` at seed cell `(5,2)`, with 23 nonzero entries. -/
@[expose] def row32 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq32 cq19 cq19 cq20)
    (sixWay cq0 cq0 cq34 cq19 cq19 cq16)
    (sixWay cq16 cq20 cq33 cq0 cq0 cq19)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq19 cq19 cq30 cq19 cq19 cq0)
    (sixWay cq34 cq32 cq36 cq30 cq30 cq33)

/-- Row of `12T₃` at seed cell `(5,3)`, with 23 nonzero entries. -/
@[expose] def row33 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq19 cq19 cq19 cq30 cq0 cq19)
    (sixWay cq20 cq16 cq0 cq33 cq19 cq0)
    (sixWay cq0 cq0 cq19 cq34 cq16 cq19)
    (sixWay cq0 cq0 cq19 cq32 cq20 cq19)
    (sixWay cq32 cq34 cq30 cq36 cq33 cq30)

/-- Row of `12T₃` at seed cell `(5,4)`, with 23 nonzero entries. -/
@[expose] def row34 : Site → Quad :=
  square
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq19 cq19 cq19 cq0 cq30 cq19)
    (sixWay cq20 cq16 cq0 cq19 cq33 cq0)
    (sixWay cq0 cq0 cq19 cq20 cq32 cq19)
    (sixWay cq0 cq0 cq19 cq16 cq34 cq19)
    (sixWay cq32 cq34 cq30 cq33 cq36 cq30)

/-- Row of `12T₃` at seed cell `(5,5)`, with 23 nonzero entries. -/
@[expose] def row35 : Site → Quad :=
  square
    (sixWay cq0 cq0 cq16 cq19 cq19 cq34)
    (sixWay cq0 cq0 cq20 cq19 cq19 cq32)
    (sixWay cq16 cq20 cq19 cq0 cq0 cq33)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq19 cq19 cq0 cq19 cq19 cq30)
    (sixWay cq34 cq32 cq33 cq30 cq30 cq36)

/-- Exact matrix of the third untwisted power on the complement with common denominator `12`. -/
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

end BoardT3

end Butson.EightMoment.Exact.Packet

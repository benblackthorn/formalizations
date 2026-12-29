module

public import RFT31LastOrdinary
public import RFT31LastBatch03
public import RFT31LastBatch10
public import RFT31LastBatch11

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word16_00 : short D50 (word 15 false) 105 = true :=
  by decide +kernel

theorem word16_01 : short D51 (word 15 false) 66 = true :=
  by decide +kernel

theorem word16_02 : short D12 (word 15 false) 40 = true :=
  by decide +kernel

theorem word16_03 : short D13 (word 15 false) 1 = true :=
  by decide +kernel

theorem word16_04 : short D48 (word 15 false) 170 = true :=
  by decide +kernel

theorem word16_05 : short D49 (word 15 false) 131 = true :=
  by decide +kernel

theorem from16 (j : Fin 3) (z : Fin 5) :
    selected (word 15 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof50 (by decide) (by decide) word16_00
  · exact by_short (a := parameter 0 1) (c := 105) proof50 (by decide) (by decide) word16_00
  · exact by_short (a := parameter 0 2) (c := 105) proof50 (by decide) (by decide) word16_00
  · exact by_short (a := parameter 0 3) (c := 66) proof51 (by decide) (by decide) word16_01
  · exact by_short (a := parameter 0 4) (c := 66) proof51 (by decide) (by decide) word16_01
  · exact by_short (a := parameter 1 0) (c := 40) proof12 (by decide) (by decide) word16_02
  · exact by_short (a := parameter 1 1) (c := 40) proof12 (by decide) (by decide) word16_02
  · exact by_short (a := parameter 1 2) (c := 40) proof12 (by decide) (by decide) word16_02
  · exact by_short (a := parameter 1 3) (c := 1) proof13 (by decide) (by decide) word16_03
  · exact by_short (a := parameter 1 4) (c := 1) proof13 (by decide) (by decide) word16_03
  · exact by_short (a := parameter 2 0) (c := 170) proof48 (by decide) (by decide) word16_04
  · exact by_short (a := parameter 2 1) (c := 170) proof48 (by decide) (by decide) word16_04
  · exact by_short (a := parameter 2 2) (c := 170) proof48 (by decide) (by decide) word16_04
  · exact by_short (a := parameter 2 3) (c := 131) proof49 (by decide) (by decide) word16_05
  · exact by_short (a := parameter 2 4) (c := 131) proof49 (by decide) (by decide) word16_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

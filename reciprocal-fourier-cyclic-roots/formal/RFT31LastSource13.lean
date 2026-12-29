module

public import RFT31LastOrdinary
public import RFT31LastBatch03
public import RFT31LastBatch10
public import RFT31LastBatch11

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word13_00 : short D48 (word 12 false) 105 = true :=
  by decide +kernel

theorem word13_01 : short D49 (word 12 false) 66 = true :=
  by decide +kernel

theorem word13_02 : short D50 (word 12 false) 40 = true :=
  by decide +kernel

theorem word13_03 : short D51 (word 12 false) 1 = true :=
  by decide +kernel

theorem word13_04 : short D12 (word 12 false) 170 = true :=
  by decide +kernel

theorem word13_05 : short D13 (word 12 false) 131 = true :=
  by decide +kernel

theorem from13 (j : Fin 3) (z : Fin 5) :
    selected (word 12 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof48 (by decide) (by decide) word13_00
  · exact by_short (a := parameter 0 1) (c := 105) proof48 (by decide) (by decide) word13_00
  · exact by_short (a := parameter 0 2) (c := 105) proof48 (by decide) (by decide) word13_00
  · exact by_short (a := parameter 0 3) (c := 66) proof49 (by decide) (by decide) word13_01
  · exact by_short (a := parameter 0 4) (c := 66) proof49 (by decide) (by decide) word13_01
  · exact by_short (a := parameter 1 0) (c := 40) proof50 (by decide) (by decide) word13_02
  · exact by_short (a := parameter 1 1) (c := 40) proof50 (by decide) (by decide) word13_02
  · exact by_short (a := parameter 1 2) (c := 40) proof50 (by decide) (by decide) word13_02
  · exact by_short (a := parameter 1 3) (c := 1) proof51 (by decide) (by decide) word13_03
  · exact by_short (a := parameter 1 4) (c := 1) proof51 (by decide) (by decide) word13_03
  · exact by_short (a := parameter 2 0) (c := 170) proof12 (by decide) (by decide) word13_04
  · exact by_short (a := parameter 2 1) (c := 170) proof12 (by decide) (by decide) word13_04
  · exact by_short (a := parameter 2 2) (c := 170) proof12 (by decide) (by decide) word13_04
  · exact by_short (a := parameter 2 3) (c := 131) proof13 (by decide) (by decide) word13_05
  · exact by_short (a := parameter 2 4) (c := 131) proof13 (by decide) (by decide) word13_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

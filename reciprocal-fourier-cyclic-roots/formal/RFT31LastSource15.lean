module

public import RFT31LastOrdinary
public import RFT31LastBatch01
public import RFT31LastBatch02

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word15_00 : short D05 (word 14 false) 105 = true :=
  by decide +kernel

theorem word15_01 : short D06 (word 14 false) 66 = true :=
  by decide +kernel

theorem word15_02 : short D07 (word 14 false) 40 = true :=
  by decide +kernel

theorem word15_03 : short D08 (word 14 false) 1 = true :=
  by decide +kernel

theorem word15_04 : short D03 (word 14 false) 170 = true :=
  by decide +kernel

theorem word15_05 : short D04 (word 14 false) 131 = true :=
  by decide +kernel

theorem from15 (j : Fin 3) (z : Fin 5) :
    selected (word 14 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof05 (by decide) (by decide) word15_00
  · exact by_short (a := parameter 0 1) (c := 105) proof05 (by decide) (by decide) word15_00
  · exact by_short (a := parameter 0 2) (c := 105) proof05 (by decide) (by decide) word15_00
  · exact by_short (a := parameter 0 3) (c := 66) proof06 (by decide) (by decide) word15_01
  · exact by_short (a := parameter 0 4) (c := 66) proof06 (by decide) (by decide) word15_01
  · exact by_short (a := parameter 1 0) (c := 40) proof07 (by decide) (by decide) word15_02
  · exact by_short (a := parameter 1 1) (c := 40) proof07 (by decide) (by decide) word15_02
  · exact by_short (a := parameter 1 2) (c := 40) proof07 (by decide) (by decide) word15_02
  · exact by_short (a := parameter 1 3) (c := 1) proof08 (by decide) (by decide) word15_03
  · exact by_short (a := parameter 1 4) (c := 1) proof08 (by decide) (by decide) word15_03
  · exact by_short (a := parameter 2 0) (c := 170) proof03 (by decide) (by decide) word15_04
  · exact by_short (a := parameter 2 1) (c := 170) proof03 (by decide) (by decide) word15_04
  · exact by_short (a := parameter 2 2) (c := 170) proof03 (by decide) (by decide) word15_04
  · exact by_short (a := parameter 2 3) (c := 131) proof04 (by decide) (by decide) word15_05
  · exact by_short (a := parameter 2 4) (c := 131) proof04 (by decide) (by decide) word15_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

module

public import RFT31LastOrdinary
public import RFT31LastBatch01
public import RFT31LastBatch02

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word02_00 : short D03 (word 1 false) 105 = true :=
  by decide +kernel

theorem word02_01 : short D04 (word 1 false) 66 = true :=
  by decide +kernel

theorem word02_02 : short D05 (word 1 false) 40 = true :=
  by decide +kernel

theorem word02_03 : short D06 (word 1 false) 1 = true :=
  by decide +kernel

theorem word02_04 : short D07 (word 1 false) 170 = true :=
  by decide +kernel

theorem word02_05 : short D08 (word 1 false) 131 = true :=
  by decide +kernel

theorem from02 (j : Fin 3) (z : Fin 5) :
    selected (word 1 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof03 (by decide) (by decide) word02_00
  · exact by_short (a := parameter 0 1) (c := 105) proof03 (by decide) (by decide) word02_00
  · exact by_short (a := parameter 0 2) (c := 105) proof03 (by decide) (by decide) word02_00
  · exact by_short (a := parameter 0 3) (c := 66) proof04 (by decide) (by decide) word02_01
  · exact by_short (a := parameter 0 4) (c := 66) proof04 (by decide) (by decide) word02_01
  · exact by_short (a := parameter 1 0) (c := 40) proof05 (by decide) (by decide) word02_02
  · exact by_short (a := parameter 1 1) (c := 40) proof05 (by decide) (by decide) word02_02
  · exact by_short (a := parameter 1 2) (c := 40) proof05 (by decide) (by decide) word02_02
  · exact by_short (a := parameter 1 3) (c := 1) proof06 (by decide) (by decide) word02_03
  · exact by_short (a := parameter 1 4) (c := 1) proof06 (by decide) (by decide) word02_03
  · exact by_short (a := parameter 2 0) (c := 170) proof07 (by decide) (by decide) word02_04
  · exact by_short (a := parameter 2 1) (c := 170) proof07 (by decide) (by decide) word02_04
  · exact by_short (a := parameter 2 2) (c := 170) proof07 (by decide) (by decide) word02_04
  · exact by_short (a := parameter 2 3) (c := 131) proof08 (by decide) (by decide) word02_05
  · exact by_short (a := parameter 2 4) (c := 131) proof08 (by decide) (by decide) word02_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

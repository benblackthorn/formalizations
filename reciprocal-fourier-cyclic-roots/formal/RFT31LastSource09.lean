module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch08
public import RFT31LastBatch09

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word09_00 : short D41 (word 8 false) 105 = true :=
  by decide +kernel

theorem word09_01 : short D42 (word 8 false) 66 = true :=
  by decide +kernel

theorem word09_02 : entire D22 (word 8 false) (parameter 1 0) 0 0 = true :=
  by decide +kernel

theorem word09_03 : entire D22 (word 8 false) (parameter 1 1) 0 0 = true :=
  by decide +kernel

theorem word09_04 : entire D22 (word 8 false) (parameter 1 2) 0 0 = true :=
  by decide +kernel

theorem word09_05 : short D38 (word 8 false) 1 = true :=
  by decide +kernel

theorem word09_06 : short D39 (word 8 false) 170 = true :=
  by decide +kernel

theorem word09_07 : short D40 (word 8 false) 131 = true :=
  by decide +kernel

theorem from09 (j : Fin 3) (z : Fin 5) :
    selected (word 8 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof41 (by decide) (by decide) word09_00
  · exact by_short (a := parameter 0 1) (c := 105) proof41 (by decide) (by decide) word09_00
  · exact by_short (a := parameter 0 2) (c := 105) proof41 (by decide) (by decide) word09_00
  · exact by_short (a := parameter 0 3) (c := 66) proof42 (by decide) (by decide) word09_01
  · exact by_short (a := parameter 0 4) (c := 66) proof42 (by decide) (by decide) word09_01
  · exact by_full proof22 0 0 word09_02
  · exact by_full proof22 0 0 word09_03
  · exact by_full proof22 0 0 word09_04
  · exact by_short (a := parameter 1 3) (c := 1) proof38 (by decide) (by decide) word09_05
  · exact by_short (a := parameter 1 4) (c := 1) proof38 (by decide) (by decide) word09_05
  · exact by_short (a := parameter 2 0) (c := 170) proof39 (by decide) (by decide) word09_06
  · exact by_short (a := parameter 2 1) (c := 170) proof39 (by decide) (by decide) word09_06
  · exact by_short (a := parameter 2 2) (c := 170) proof39 (by decide) (by decide) word09_06
  · exact by_short (a := parameter 2 3) (c := 131) proof40 (by decide) (by decide) word09_07
  · exact by_short (a := parameter 2 4) (c := 131) proof40 (by decide) (by decide) word09_07

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

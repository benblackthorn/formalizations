module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch08
public import RFT31LastBatch09

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word07_00 : entire D22 (word 6 false) (parameter 0 0) 0 0 = true :=
  by decide +kernel

theorem word07_01 : entire D22 (word 6 false) (parameter 0 1) 0 0 = true :=
  by decide +kernel

theorem word07_02 : entire D22 (word 6 false) (parameter 0 2) 0 0 = true :=
  by decide +kernel

theorem word07_03 : short D38 (word 6 false) 66 = true :=
  by decide +kernel

theorem word07_04 : short D39 (word 6 false) 40 = true :=
  by decide +kernel

theorem word07_05 : short D40 (word 6 false) 1 = true :=
  by decide +kernel

theorem word07_06 : short D41 (word 6 false) 170 = true :=
  by decide +kernel

theorem word07_07 : short D42 (word 6 false) 131 = true :=
  by decide +kernel

theorem from07 (j : Fin 3) (z : Fin 5) :
    selected (word 6 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof22 0 0 word07_00
  · exact by_full proof22 0 0 word07_01
  · exact by_full proof22 0 0 word07_02
  · exact by_short (a := parameter 0 3) (c := 66) proof38 (by decide) (by decide) word07_03
  · exact by_short (a := parameter 0 4) (c := 66) proof38 (by decide) (by decide) word07_03
  · exact by_short (a := parameter 1 0) (c := 40) proof39 (by decide) (by decide) word07_04
  · exact by_short (a := parameter 1 1) (c := 40) proof39 (by decide) (by decide) word07_04
  · exact by_short (a := parameter 1 2) (c := 40) proof39 (by decide) (by decide) word07_04
  · exact by_short (a := parameter 1 3) (c := 1) proof40 (by decide) (by decide) word07_05
  · exact by_short (a := parameter 1 4) (c := 1) proof40 (by decide) (by decide) word07_05
  · exact by_short (a := parameter 2 0) (c := 170) proof41 (by decide) (by decide) word07_06
  · exact by_short (a := parameter 2 1) (c := 170) proof41 (by decide) (by decide) word07_06
  · exact by_short (a := parameter 2 2) (c := 170) proof41 (by decide) (by decide) word07_06
  · exact by_short (a := parameter 2 3) (c := 131) proof42 (by decide) (by decide) word07_07
  · exact by_short (a := parameter 2 4) (c := 131) proof42 (by decide) (by decide) word07_07

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

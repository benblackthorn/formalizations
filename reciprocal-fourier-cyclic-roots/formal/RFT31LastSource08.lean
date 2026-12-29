module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch06
public import RFT31LastBatch07
public import RFT31LastBatch08

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word08_00 : entire D34 (word 7 false) (parameter 0 0) 3 16 = true :=
  by decide +kernel

theorem word08_01 : entire D35 (word 7 false) (parameter 0 1) 12 25 = true :=
  by decide +kernel

theorem word08_02 : short D36 (word 7 false) 105 = true :=
  by decide +kernel

theorem word08_03 : short D37 (word 7 false) 66 = true :=
  by decide +kernel

theorem word08_04 : entire D22 (word 7 false) (parameter 1 0) 0 0 = true :=
  by decide +kernel

theorem word08_05 : entire D22 (word 7 false) (parameter 1 1) 0 0 = true :=
  by decide +kernel

theorem word08_06 : entire D22 (word 7 false) (parameter 1 2) 0 0 = true :=
  by decide +kernel

theorem word08_07 : short D29 (word 7 false) 1 = true :=
  by decide +kernel

theorem word08_08 : entire D30 (word 7 false) (parameter 2 0) 3 16 = true :=
  by decide +kernel

theorem word08_09 : entire D31 (word 7 false) (parameter 2 1) 12 25 = true :=
  by decide +kernel

theorem word08_10 : short D32 (word 7 false) 365 = true :=
  by decide +kernel

theorem word08_11 : short D33 (word 7 false) 131 = true :=
  by decide +kernel

theorem from08 (j : Fin 3) (z : Fin 5) :
    selected (word 7 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof34 3 16 word08_00
  · exact by_full proof35 12 25 word08_01
  · exact by_short (a := parameter 0 2) (c := 105) proof36 (by decide) (by decide) word08_02
  · exact by_short (a := parameter 0 3) (c := 66) proof37 (by decide) (by decide) word08_03
  · exact by_short (a := parameter 0 4) (c := 66) proof37 (by decide) (by decide) word08_03
  · exact by_full proof22 0 0 word08_04
  · exact by_full proof22 0 0 word08_05
  · exact by_full proof22 0 0 word08_06
  · exact by_short (a := parameter 1 3) (c := 1) proof29 (by decide) (by decide) word08_07
  · exact by_short (a := parameter 1 4) (c := 1) proof29 (by decide) (by decide) word08_07
  · exact by_full proof30 3 16 word08_08
  · exact by_full proof31 12 25 word08_09
  · exact by_short (a := parameter 2 2) (c := 365) proof32 (by decide) (by decide) word08_10
  · exact by_short (a := parameter 2 3) (c := 131) proof33 (by decide) (by decide) word08_11
  · exact by_short (a := parameter 2 4) (c := 131) proof33 (by decide) (by decide) word08_11

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch06
public import RFT31LastBatch07
public import RFT31LastBatch08

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word06_00 : entire D22 (word 5 false) (parameter 0 0) 0 0 = true :=
  by decide +kernel

theorem word06_01 : entire D22 (word 5 false) (parameter 0 1) 0 0 = true :=
  by decide +kernel

theorem word06_02 : entire D22 (word 5 false) (parameter 0 2) 0 0 = true :=
  by decide +kernel

theorem word06_03 : short D29 (word 5 false) 66 = true :=
  by decide +kernel

theorem word06_04 : entire D30 (word 5 false) (parameter 1 0) 3 16 = true :=
  by decide +kernel

theorem word06_05 : entire D31 (word 5 false) (parameter 1 1) 12 25 = true :=
  by decide +kernel

theorem word06_06 : short D32 (word 5 false) 235 = true :=
  by decide +kernel

theorem word06_07 : short D33 (word 5 false) 1 = true :=
  by decide +kernel

theorem word06_08 : entire D34 (word 5 false) (parameter 2 0) 3 16 = true :=
  by decide +kernel

theorem word06_09 : entire D35 (word 5 false) (parameter 2 1) 12 25 = true :=
  by decide +kernel

theorem word06_10 : short D36 (word 5 false) 365 = true :=
  by decide +kernel

theorem word06_11 : short D37 (word 5 false) 131 = true :=
  by decide +kernel

theorem from06 (j : Fin 3) (z : Fin 5) :
    selected (word 5 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof22 0 0 word06_00
  · exact by_full proof22 0 0 word06_01
  · exact by_full proof22 0 0 word06_02
  · exact by_short (a := parameter 0 3) (c := 66) proof29 (by decide) (by decide) word06_03
  · exact by_short (a := parameter 0 4) (c := 66) proof29 (by decide) (by decide) word06_03
  · exact by_full proof30 3 16 word06_04
  · exact by_full proof31 12 25 word06_05
  · exact by_short (a := parameter 1 2) (c := 235) proof32 (by decide) (by decide) word06_06
  · exact by_short (a := parameter 1 3) (c := 1) proof33 (by decide) (by decide) word06_07
  · exact by_short (a := parameter 1 4) (c := 1) proof33 (by decide) (by decide) word06_07
  · exact by_full proof34 3 16 word06_08
  · exact by_full proof35 12 25 word06_09
  · exact by_short (a := parameter 2 2) (c := 365) proof36 (by decide) (by decide) word06_10
  · exact by_short (a := parameter 2 3) (c := 131) proof37 (by decide) (by decide) word06_11
  · exact by_short (a := parameter 2 4) (c := 131) proof37 (by decide) (by decide) word06_11

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

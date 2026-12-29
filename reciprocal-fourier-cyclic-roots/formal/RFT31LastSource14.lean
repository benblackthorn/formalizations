module

public import RFT31LastOrdinary
public import RFT31LastBatch03
public import RFT31LastBatch04
public import RFT31LastBatch05

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word14_00 : entire D22 (word 13 false) (parameter 0 0) 0 0 = true :=
  by decide +kernel

theorem word14_01 : entire D22 (word 13 false) (parameter 0 1) 0 0 = true :=
  by decide +kernel

theorem word14_02 : entire D22 (word 13 false) (parameter 0 2) 0 0 = true :=
  by decide +kernel

theorem word14_03 : short D23 (word 13 false) 66 = true :=
  by decide +kernel

theorem word14_04 : entire D14 (word 13 false) (parameter 1 0) 3 16 = true :=
  by decide +kernel

theorem word14_05 : entire D15 (word 13 false) (parameter 1 1) 4 17 = true :=
  by decide +kernel

theorem word14_06 : short D16 (word 13 false) 235 = true :=
  by decide +kernel

theorem word14_07 : short D17 (word 13 false) 1 = true :=
  by decide +kernel

theorem word14_08 : entire D18 (word 13 false) (parameter 2 0) 3 16 = true :=
  by decide +kernel

theorem word14_09 : entire D19 (word 13 false) (parameter 2 1) 3 16 = true :=
  by decide +kernel

theorem word14_10 : short D20 (word 13 false) 365 = true :=
  by decide +kernel

theorem word14_11 : short D21 (word 13 false) 131 = true :=
  by decide +kernel

theorem from14 (j : Fin 3) (z : Fin 5) :
    selected (word 13 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof22 0 0 word14_00
  · exact by_full proof22 0 0 word14_01
  · exact by_full proof22 0 0 word14_02
  · exact by_short (a := parameter 0 3) (c := 66) proof23 (by decide) (by decide) word14_03
  · exact by_short (a := parameter 0 4) (c := 66) proof23 (by decide) (by decide) word14_03
  · exact by_full proof14 3 16 word14_04
  · exact by_full proof15 4 17 word14_05
  · exact by_short (a := parameter 1 2) (c := 235) proof16 (by decide) (by decide) word14_06
  · exact by_short (a := parameter 1 3) (c := 1) proof17 (by decide) (by decide) word14_07
  · exact by_short (a := parameter 1 4) (c := 1) proof17 (by decide) (by decide) word14_07
  · exact by_full proof18 3 16 word14_08
  · exact by_full proof19 3 16 word14_09
  · exact by_short (a := parameter 2 2) (c := 365) proof20 (by decide) (by decide) word14_10
  · exact by_short (a := parameter 2 3) (c := 131) proof21 (by decide) (by decide) word14_11
  · exact by_short (a := parameter 2 4) (c := 131) proof21 (by decide) (by decide) word14_11

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

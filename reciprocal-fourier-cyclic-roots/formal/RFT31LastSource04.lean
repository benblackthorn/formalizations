module

public import RFT31LastOrdinary
public import RFT31LastBatch03
public import RFT31LastBatch04
public import RFT31LastBatch05

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word04_00 : entire D14 (word 3 false) (parameter 0 0) 3 16 = true :=
  by decide +kernel

theorem word04_01 : entire D15 (word 3 false) (parameter 0 1) 4 17 = true :=
  by decide +kernel

theorem word04_02 : short D16 (word 3 false) 105 = true :=
  by decide +kernel

theorem word04_03 : short D17 (word 3 false) 66 = true :=
  by decide +kernel

theorem word04_04 : entire D18 (word 3 false) (parameter 1 0) 3 16 = true :=
  by decide +kernel

theorem word04_05 : entire D19 (word 3 false) (parameter 1 1) 3 16 = true :=
  by decide +kernel

theorem word04_06 : short D20 (word 3 false) 235 = true :=
  by decide +kernel

theorem word04_07 : short D21 (word 3 false) 1 = true :=
  by decide +kernel

theorem word04_08 : entire D22 (word 3 false) (parameter 2 0) 0 0 = true :=
  by decide +kernel

theorem word04_09 : entire D22 (word 3 false) (parameter 2 1) 0 0 = true :=
  by decide +kernel

theorem word04_10 : entire D22 (word 3 false) (parameter 2 2) 0 0 = true :=
  by decide +kernel

theorem word04_11 : short D23 (word 3 false) 131 = true :=
  by decide +kernel

theorem from04 (j : Fin 3) (z : Fin 5) :
    selected (word 3 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof14 3 16 word04_00
  · exact by_full proof15 4 17 word04_01
  · exact by_short (a := parameter 0 2) (c := 105) proof16 (by decide) (by decide) word04_02
  · exact by_short (a := parameter 0 3) (c := 66) proof17 (by decide) (by decide) word04_03
  · exact by_short (a := parameter 0 4) (c := 66) proof17 (by decide) (by decide) word04_03
  · exact by_full proof18 3 16 word04_04
  · exact by_full proof19 3 16 word04_05
  · exact by_short (a := parameter 1 2) (c := 235) proof20 (by decide) (by decide) word04_06
  · exact by_short (a := parameter 1 3) (c := 1) proof21 (by decide) (by decide) word04_07
  · exact by_short (a := parameter 1 4) (c := 1) proof21 (by decide) (by decide) word04_07
  · exact by_full proof22 0 0 word04_08
  · exact by_full proof22 0 0 word04_09
  · exact by_full proof22 0 0 word04_10
  · exact by_short (a := parameter 2 3) (c := 131) proof23 (by decide) (by decide) word04_11
  · exact by_short (a := parameter 2 4) (c := 131) proof23 (by decide) (by decide) word04_11

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

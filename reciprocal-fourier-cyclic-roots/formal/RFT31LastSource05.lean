module

public import RFT31LastOrdinary
public import RFT31LastBatch01
public import RFT31LastBatch05
public import RFT31LastBatch06

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word05_00 : short D24 (word 4 false) 105 = true :=
  by decide +kernel

theorem word05_01 : short D04 (word 4 false) 66 = true :=
  by decide +kernel

theorem word05_02 : short D25 (word 4 false) 40 = true :=
  by decide +kernel

theorem word05_03 : short D26 (word 4 false) 1 = true :=
  by decide +kernel

theorem word05_04 : short D27 (word 4 false) 170 = true :=
  by decide +kernel

theorem word05_05 : short D28 (word 4 false) 131 = true :=
  by decide +kernel

theorem from05 (j : Fin 3) (z : Fin 5) :
    selected (word 4 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof24 (by decide) (by decide) word05_00
  · exact by_short (a := parameter 0 1) (c := 105) proof24 (by decide) (by decide) word05_00
  · exact by_short (a := parameter 0 2) (c := 105) proof24 (by decide) (by decide) word05_00
  · exact by_short (a := parameter 0 3) (c := 66) proof04 (by decide) (by decide) word05_01
  · exact by_short (a := parameter 0 4) (c := 66) proof04 (by decide) (by decide) word05_01
  · exact by_short (a := parameter 1 0) (c := 40) proof25 (by decide) (by decide) word05_02
  · exact by_short (a := parameter 1 1) (c := 40) proof25 (by decide) (by decide) word05_02
  · exact by_short (a := parameter 1 2) (c := 40) proof25 (by decide) (by decide) word05_02
  · exact by_short (a := parameter 1 3) (c := 1) proof26 (by decide) (by decide) word05_03
  · exact by_short (a := parameter 1 4) (c := 1) proof26 (by decide) (by decide) word05_03
  · exact by_short (a := parameter 2 0) (c := 170) proof27 (by decide) (by decide) word05_04
  · exact by_short (a := parameter 2 1) (c := 170) proof27 (by decide) (by decide) word05_04
  · exact by_short (a := parameter 2 2) (c := 170) proof27 (by decide) (by decide) word05_04
  · exact by_short (a := parameter 2 3) (c := 131) proof28 (by decide) (by decide) word05_05
  · exact by_short (a := parameter 2 4) (c := 131) proof28 (by decide) (by decide) word05_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

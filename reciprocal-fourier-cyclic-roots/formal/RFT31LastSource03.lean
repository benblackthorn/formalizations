module

public import RFT31LastOrdinary
public import RFT31LastBatch02
public import RFT31LastBatch03

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word03_00 : short D09 (word 2 false) 105 = true :=
  by decide +kernel

theorem word03_01 : short D09 (word 2 false) 66 = true :=
  by decide +kernel

theorem word03_02 : short D10 (word 2 false) 40 = true :=
  by decide +kernel

theorem word03_03 : short D11 (word 2 false) 1 = true :=
  by decide +kernel

theorem word03_04 : short D12 (word 2 false) 170 = true :=
  by decide +kernel

theorem word03_05 : short D13 (word 2 false) 131 = true :=
  by decide +kernel

theorem from03 (j : Fin 3) (z : Fin 5) :
    selected (word 2 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof09 (by decide) (by decide) word03_00
  · exact by_short (a := parameter 0 1) (c := 105) proof09 (by decide) (by decide) word03_00
  · exact by_short (a := parameter 0 2) (c := 105) proof09 (by decide) (by decide) word03_00
  · exact by_short (a := parameter 0 3) (c := 66) proof09 (by decide) (by decide) word03_01
  · exact by_short (a := parameter 0 4) (c := 66) proof09 (by decide) (by decide) word03_01
  · exact by_short (a := parameter 1 0) (c := 40) proof10 (by decide) (by decide) word03_02
  · exact by_short (a := parameter 1 1) (c := 40) proof10 (by decide) (by decide) word03_02
  · exact by_short (a := parameter 1 2) (c := 40) proof10 (by decide) (by decide) word03_02
  · exact by_short (a := parameter 1 3) (c := 1) proof11 (by decide) (by decide) word03_03
  · exact by_short (a := parameter 1 4) (c := 1) proof11 (by decide) (by decide) word03_03
  · exact by_short (a := parameter 2 0) (c := 170) proof12 (by decide) (by decide) word03_04
  · exact by_short (a := parameter 2 1) (c := 170) proof12 (by decide) (by decide) word03_04
  · exact by_short (a := parameter 2 2) (c := 170) proof12 (by decide) (by decide) word03_04
  · exact by_short (a := parameter 2 3) (c := 131) proof13 (by decide) (by decide) word03_05
  · exact by_short (a := parameter 2 4) (c := 131) proof13 (by decide) (by decide) word03_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

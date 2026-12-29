module

public import RFT31LastOrdinary
public import RFT31LastBatch01
public import RFT31LastBatch11

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word24_00 : short D01 (word 23 false) 105 = true :=
  by decide +kernel

theorem word24_01 : short D01 (word 23 false) 66 = true :=
  by decide +kernel

theorem word24_02 : short D52 (word 23 false) 40 = true :=
  by decide +kernel

theorem word24_03 : short D50 (word 23 false) 1 = true :=
  by decide +kernel

theorem word24_04 : short D00 (word 23 false) 170 = true :=
  by decide +kernel

theorem word24_05 : short D00 (word 23 false) 131 = true :=
  by decide +kernel

theorem from24 (j : Fin 3) (z : Fin 5) :
    selected (word 23 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof01 (by decide) (by decide) word24_00
  · exact by_short (a := parameter 0 1) (c := 105) proof01 (by decide) (by decide) word24_00
  · exact by_short (a := parameter 0 2) (c := 105) proof01 (by decide) (by decide) word24_00
  · exact by_short (a := parameter 0 3) (c := 66) proof01 (by decide) (by decide) word24_01
  · exact by_short (a := parameter 0 4) (c := 66) proof01 (by decide) (by decide) word24_01
  · exact by_short (a := parameter 1 0) (c := 40) proof52 (by decide) (by decide) word24_02
  · exact by_short (a := parameter 1 1) (c := 40) proof52 (by decide) (by decide) word24_02
  · exact by_short (a := parameter 1 2) (c := 40) proof52 (by decide) (by decide) word24_02
  · exact by_short (a := parameter 1 3) (c := 1) proof50 (by decide) (by decide) word24_03
  · exact by_short (a := parameter 1 4) (c := 1) proof50 (by decide) (by decide) word24_03
  · exact by_short (a := parameter 2 0) (c := 170) proof00 (by decide) (by decide) word24_04
  · exact by_short (a := parameter 2 1) (c := 170) proof00 (by decide) (by decide) word24_04
  · exact by_short (a := parameter 2 2) (c := 170) proof00 (by decide) (by decide) word24_04
  · exact by_short (a := parameter 2 3) (c := 131) proof00 (by decide) (by decide) word24_05
  · exact by_short (a := parameter 2 4) (c := 131) proof00 (by decide) (by decide) word24_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

module

public import RFT31LastOrdinary
public import RFT31LastBatch01

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word26_00 : short D02 (word 25 false) 105 = true :=
  by decide +kernel

theorem word26_01 : short D02 (word 25 false) 66 = true :=
  by decide +kernel

theorem word26_02 : short D00 (word 25 false) 40 = true :=
  by decide +kernel

theorem word26_03 : short D01 (word 25 false) 1 = true :=
  by decide +kernel

theorem word26_04 : short D01 (word 25 false) 170 = true :=
  by decide +kernel

theorem word26_05 : short D00 (word 25 false) 131 = true :=
  by decide +kernel

theorem from26 (j : Fin 3) (z : Fin 5) :
    selected (word 25 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof02 (by decide) (by decide) word26_00
  · exact by_short (a := parameter 0 1) (c := 105) proof02 (by decide) (by decide) word26_00
  · exact by_short (a := parameter 0 2) (c := 105) proof02 (by decide) (by decide) word26_00
  · exact by_short (a := parameter 0 3) (c := 66) proof02 (by decide) (by decide) word26_01
  · exact by_short (a := parameter 0 4) (c := 66) proof02 (by decide) (by decide) word26_01
  · exact by_short (a := parameter 1 0) (c := 40) proof00 (by decide) (by decide) word26_02
  · exact by_short (a := parameter 1 1) (c := 40) proof00 (by decide) (by decide) word26_02
  · exact by_short (a := parameter 1 2) (c := 40) proof00 (by decide) (by decide) word26_02
  · exact by_short (a := parameter 1 3) (c := 1) proof01 (by decide) (by decide) word26_03
  · exact by_short (a := parameter 1 4) (c := 1) proof01 (by decide) (by decide) word26_03
  · exact by_short (a := parameter 2 0) (c := 170) proof01 (by decide) (by decide) word26_04
  · exact by_short (a := parameter 2 1) (c := 170) proof01 (by decide) (by decide) word26_04
  · exact by_short (a := parameter 2 2) (c := 170) proof01 (by decide) (by decide) word26_04
  · exact by_short (a := parameter 2 3) (c := 131) proof00 (by decide) (by decide) word26_05
  · exact by_short (a := parameter 2 4) (c := 131) proof00 (by decide) (by decide) word26_05

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

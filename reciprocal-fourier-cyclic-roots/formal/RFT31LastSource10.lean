module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch09
public import RFT31LastBatch10

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word10_00 : short D43 (word 9 false) 105 = true :=
  by decide +kernel

theorem word10_01 : short D44 (word 9 false) 66 = true :=
  by decide +kernel

theorem word10_02 : short D45 (word 9 false) 40 = true :=
  by decide +kernel

theorem word10_03 : short D46 (word 9 false) 1 = true :=
  by decide +kernel

theorem word10_04 : entire D22 (word 9 false) (parameter 2 0) 0 0 = true :=
  by decide +kernel

theorem word10_05 : entire D22 (word 9 false) (parameter 2 1) 0 0 = true :=
  by decide +kernel

theorem word10_06 : entire D22 (word 9 false) (parameter 2 2) 0 0 = true :=
  by decide +kernel

theorem word10_07 : short D47 (word 9 false) 131 = true :=
  by decide +kernel

theorem from10 (j : Fin 3) (z : Fin 5) :
    selected (word 9 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_short (a := parameter 0 0) (c := 105) proof43 (by decide) (by decide) word10_00
  · exact by_short (a := parameter 0 1) (c := 105) proof43 (by decide) (by decide) word10_00
  · exact by_short (a := parameter 0 2) (c := 105) proof43 (by decide) (by decide) word10_00
  · exact by_short (a := parameter 0 3) (c := 66) proof44 (by decide) (by decide) word10_01
  · exact by_short (a := parameter 0 4) (c := 66) proof44 (by decide) (by decide) word10_01
  · exact by_short (a := parameter 1 0) (c := 40) proof45 (by decide) (by decide) word10_02
  · exact by_short (a := parameter 1 1) (c := 40) proof45 (by decide) (by decide) word10_02
  · exact by_short (a := parameter 1 2) (c := 40) proof45 (by decide) (by decide) word10_02
  · exact by_short (a := parameter 1 3) (c := 1) proof46 (by decide) (by decide) word10_03
  · exact by_short (a := parameter 1 4) (c := 1) proof46 (by decide) (by decide) word10_03
  · exact by_full proof22 0 0 word10_04
  · exact by_full proof22 0 0 word10_05
  · exact by_full proof22 0 0 word10_06
  · exact by_short (a := parameter 2 3) (c := 131) proof47 (by decide) (by decide) word10_07
  · exact by_short (a := parameter 2 4) (c := 131) proof47 (by decide) (by decide) word10_07

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

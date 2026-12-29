module

public import RFT31LastOrdinary
public import RFT31LastBatch05
public import RFT31LastBatch09
public import RFT31LastBatch10

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

theorem word12_00 : entire D22 (word 11 false) (parameter 0 0) 0 0 = true :=
  by decide +kernel

theorem word12_01 : entire D22 (word 11 false) (parameter 0 1) 0 0 = true :=
  by decide +kernel

theorem word12_02 : entire D22 (word 11 false) (parameter 0 2) 0 0 = true :=
  by decide +kernel

theorem word12_03 : short D47 (word 11 false) 66 = true :=
  by decide +kernel

theorem word12_04 : short D43 (word 11 false) 40 = true :=
  by decide +kernel

theorem word12_05 : short D44 (word 11 false) 1 = true :=
  by decide +kernel

theorem word12_06 : short D45 (word 11 false) 170 = true :=
  by decide +kernel

theorem word12_07 : short D46 (word 11 false) 131 = true :=
  by decide +kernel

theorem from12 (j : Fin 3) (z : Fin 5) :
    selected (word 11 false) (parameter j z) := by
  fin_cases j <;> fin_cases z
  · exact by_full proof22 0 0 word12_00
  · exact by_full proof22 0 0 word12_01
  · exact by_full proof22 0 0 word12_02
  · exact by_short (a := parameter 0 3) (c := 66) proof47 (by decide) (by decide) word12_03
  · exact by_short (a := parameter 0 4) (c := 66) proof47 (by decide) (by decide) word12_03
  · exact by_short (a := parameter 1 0) (c := 40) proof43 (by decide) (by decide) word12_04
  · exact by_short (a := parameter 1 1) (c := 40) proof43 (by decide) (by decide) word12_04
  · exact by_short (a := parameter 1 2) (c := 40) proof43 (by decide) (by decide) word12_04
  · exact by_short (a := parameter 1 3) (c := 1) proof44 (by decide) (by decide) word12_05
  · exact by_short (a := parameter 1 4) (c := 1) proof44 (by decide) (by decide) word12_05
  · exact by_short (a := parameter 2 0) (c := 170) proof45 (by decide) (by decide) word12_06
  · exact by_short (a := parameter 2 1) (c := 170) proof45 (by decide) (by decide) word12_06
  · exact by_short (a := parameter 2 2) (c := 170) proof45 (by decide) (by decide) word12_06
  · exact by_short (a := parameter 2 3) (c := 131) proof46 (by decide) (by decide) word12_07
  · exact by_short (a := parameter 2 4) (c := 131) proof46 (by decide) (by decide) word12_07

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

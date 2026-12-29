module

public import RFT31NineMoveCheck
import RFT31NineCircleCases00
import RFT31NineCircleCases04
import RFT31NineCircleCases08
import RFT31NineCircleCases12
import RFT31NineCircleCases16
import RFT31NineCircleCases20
import RFT31NineCircleCases24
import RFT31NineCircleCases28

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

private theorem by_rows (P : Fin 29 → Prop)
    (h00 : P 0) (h01 : P 1) (h02 : P 2) (h03 : P 3)
    (h04 : P 4) (h05 : P 5) (h06 : P 6) (h07 : P 7)
    (h08 : P 8) (h09 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27)
    (h28 : P 28)
    (i : Fin 29) : P i := by
  fin_cases i
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact h08
  · exact h09
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28

theorem all_checks (i : Fin 29) (u : Fin 6) : check i u = true :=
  by_rows (fun j => check j u = true)
    (row00 u) (row01 u) (row02 u) (row03 u) (row04 u) (row05 u)
    (row06 u) (row07 u) (row08 u) (row09 u) (row10 u) (row11 u)
    (row12 u) (row13 u) (row14 u) (row15 u) (row16 u) (row17 u)
    (row18 u) (row19 u) (row20 u) (row21 u) (row22 u) (row23 u)
    (row24 u) (row25 u) (row26 u) (row27 u) (row28 u) i

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

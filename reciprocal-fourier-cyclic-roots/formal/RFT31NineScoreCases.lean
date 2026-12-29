module

public import RFT31NineClassifier
import RFT31NineScoreCases00
import RFT31NineScoreCases04
import RFT31NineScoreCases08
import RFT31NineScoreCases12
import RFT31NineScoreCases16
import RFT31NineScoreCases20
import RFT31NineScoreCases24
import RFT31NineScoreCases28
import RFT31NineScoreCases32
import RFT31NineScoreCases36
import RFT31NineScoreCases40
import RFT31NineScoreCases44
import RFT31NineScoreCases48

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

private theorem by_rows (P : Index → Prop)
    (h00 : P 0) (h01 : P 1) (h02 : P 2) (h03 : P 3)
    (h04 : P 4) (h05 : P 5) (h06 : P 6) (h07 : P 7)
    (h08 : P 8) (h09 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27)
    (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35)
    (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43)
    (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47)
    (h48 : P 48)
    (i : Index) : P i := by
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
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48

theorem all_readings (i : Index) (u : Fin 6) : reading i u = i.val :=
  by_rows (fun j => reading j u = j.val)
    (row00 u) (row01 u) (row02 u) (row03 u) (row04 u) (row05 u)
    (row06 u) (row07 u) (row08 u) (row09 u) (row10 u) (row11 u)
    (row12 u) (row13 u) (row14 u) (row15 u) (row16 u) (row17 u)
    (row18 u) (row19 u) (row20 u) (row21 u) (row22 u) (row23 u)
    (row24 u) (row25 u) (row26 u) (row27 u) (row28 u) (row29 u)
    (row30 u) (row31 u) (row32 u) (row33 u) (row34 u) (row35 u)
    (row36 u) (row37 u) (row38 u) (row39 u) (row40 u) (row41 u)
    (row42 u) (row43 u) (row44 u) (row45 u) (row46 u) (row47 u)
    (row48 u) i

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

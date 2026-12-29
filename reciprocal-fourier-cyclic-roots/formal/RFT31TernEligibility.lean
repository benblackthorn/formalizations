module

public import RFT31TernCounts
import RFT31TernKeys00
import RFT31TernKeys02
import RFT31TernKeys04
import RFT31TernKeys06
import RFT31TernKeys08
import RFT31TernKeys10
import RFT31TernKeys12
import RFT31TernKeys14
import RFT31TernKeys16
import RFT31TernKeys18
import RFT31TernKeys20
import RFT31TernKeys22
import RFT31TernKeys24
import RFT31TernKeys26
import RFT31TernKeys28
import RFT31TernKeys30

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

private theorem by_rows (P : Fin 32 → Prop)
    (h00 : P 0) (h01 : P 1) (h02 : P 2) (h03 : P 3)
    (h04 : P 4) (h05 : P 5) (h06 : P 6) (h07 : P 7)
    (h08 : P 8) (h10 : P 10) (h11 : P 11) (h12 : P 12)
    (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16)
    (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20)
    (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24)
    (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28)
    (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (i : Fin 32) : i.val ≠ 9 → P i := by
  fin_cases i
  · exact fun _ => h00
  · exact fun _ => h01
  · exact fun _ => h02
  · exact fun _ => h03
  · exact fun _ => h04
  · exact fun _ => h05
  · exact fun _ => h06
  · exact fun _ => h07
  · exact fun _ => h08
  · exact fun hn => (hn rfl).elim
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
  · exact fun _ => h31

theorem eligible (i : Fin 32) : i.val ≠ 9 → checkedKey i :=
  by_rows checkedKey
    checked00 checked01 checked02 checked03 checked04 checked05
    checked06 checked07 checked08 checked10 checked11 checked12
    checked13 checked14 checked15 checked16 checked17 checked18
    checked19 checked20 checked21 checked22 checked23 checked24
    checked25 checked26 checked27 checked28 checked29 checked30
    checked31 i

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

module

public import RFT31ThreeCountsTable
import RFT31ThreeCountsAt18A
import RFT31ThreeCountsAt18B
import RFT31ThreeCountsAt19A
import RFT31ThreeCountsAt19B
import RFT31ThreeCountsAt22A
import RFT31ThreeCountsAt22B
import RFT31ThreeCountsAt23A
import RFT31ThreeCountsAt23B

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem checks18 (d : Fin 12) : confirms 8 d :=
  twelve_cases (confirms 8)
    p18Lag00 p18Lag01 p18Lag02 p18Lag03 p18Lag04 p18Lag05
    p18Lag06 p18Lag07 p18Lag08 p18Lag09 p18Lag10 p18Lag11 d

theorem checks19 (d : Fin 12) : confirms 9 d :=
  twelve_cases (confirms 9)
    p19Lag00 p19Lag01 p19Lag02 p19Lag03 p19Lag04 p19Lag05
    p19Lag06 p19Lag07 p19Lag08 p19Lag09 p19Lag10 p19Lag11 d

theorem checks22 (d : Fin 12) : confirms 10 d :=
  twelve_cases (confirms 10)
    p22Lag00 p22Lag01 p22Lag02 p22Lag03 p22Lag04 p22Lag05
    p22Lag06 p22Lag07 p22Lag08 p22Lag09 p22Lag10 p22Lag11 d

theorem checks23 (d : Fin 12) : confirms 11 d :=
  twelve_cases (confirms 11)
    p23Lag00 p23Lag01 p23Lag02 p23Lag03 p23Lag04 p23Lag05
    p23Lag06 p23Lag07 p23Lag08 p23Lag09 p23Lag10 p23Lag11 d

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

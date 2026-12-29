module

public import RFT31ThreeCountsTable
import RFT31ThreeCountsAt01A
import RFT31ThreeCountsAt01B
import RFT31ThreeCountsAt02A
import RFT31ThreeCountsAt02B
import RFT31ThreeCountsAt03A
import RFT31ThreeCountsAt03B
import RFT31ThreeCountsAt04A
import RFT31ThreeCountsAt04B

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem checks01 (d : Fin 12) : confirms 0 d :=
  twelve_cases (confirms 0)
    p01Lag00 p01Lag01 p01Lag02 p01Lag03 p01Lag04 p01Lag05
    p01Lag06 p01Lag07 p01Lag08 p01Lag09 p01Lag10 p01Lag11 d

theorem checks02 (d : Fin 12) : confirms 1 d :=
  twelve_cases (confirms 1)
    p02Lag00 p02Lag01 p02Lag02 p02Lag03 p02Lag04 p02Lag05
    p02Lag06 p02Lag07 p02Lag08 p02Lag09 p02Lag10 p02Lag11 d

theorem checks03 (d : Fin 12) : confirms 2 d :=
  twelve_cases (confirms 2)
    p03Lag00 p03Lag01 p03Lag02 p03Lag03 p03Lag04 p03Lag05
    p03Lag06 p03Lag07 p03Lag08 p03Lag09 p03Lag10 p03Lag11 d

theorem checks04 (d : Fin 12) : confirms 3 d :=
  twelve_cases (confirms 3)
    p04Lag00 p04Lag01 p04Lag02 p04Lag03 p04Lag04 p04Lag05
    p04Lag06 p04Lag07 p04Lag08 p04Lag09 p04Lag10 p04Lag11 d

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

module

public import RFT31ThreeCountsTable
import RFT31ThreeCountsAt06A
import RFT31ThreeCountsAt06B
import RFT31ThreeCountsAt07A
import RFT31ThreeCountsAt07B
import RFT31ThreeCountsAt10A
import RFT31ThreeCountsAt10B
import RFT31ThreeCountsAt11A
import RFT31ThreeCountsAt11B

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem checks06 (d : Fin 12) : confirms 4 d :=
  twelve_cases (confirms 4)
    p06Lag00 p06Lag01 p06Lag02 p06Lag03 p06Lag04 p06Lag05
    p06Lag06 p06Lag07 p06Lag08 p06Lag09 p06Lag10 p06Lag11 d

theorem checks07 (d : Fin 12) : confirms 5 d :=
  twelve_cases (confirms 5)
    p07Lag00 p07Lag01 p07Lag02 p07Lag03 p07Lag04 p07Lag05
    p07Lag06 p07Lag07 p07Lag08 p07Lag09 p07Lag10 p07Lag11 d

theorem checks10 (d : Fin 12) : confirms 6 d :=
  twelve_cases (confirms 6)
    p10Lag00 p10Lag01 p10Lag02 p10Lag03 p10Lag04 p10Lag05
    p10Lag06 p10Lag07 p10Lag08 p10Lag09 p10Lag10 p10Lag11 d

theorem checks11 (d : Fin 12) : confirms 7 d :=
  twelve_cases (confirms 7)
    p11Lag00 p11Lag01 p11Lag02 p11Lag03 p11Lag04 p11Lag05
    p11Lag06 p11Lag07 p11Lag08 p11Lag09 p11Lag10 p11Lag11 d

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

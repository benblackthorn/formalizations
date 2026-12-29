module

public import RFT31SignedActionCell
import RFT31Mod60Control
import RFT31SignedActionAt17
import RFT31SignedActionAt05
import RFT31SignedActionAt15
import RFT31SignedActionAt13
import RFT31SignedActionAt16
import RFT31SignedActionAt14
import RFT31SignedActionAt08
import RFT31SignedActionAt09
import RFT31SignedActionAt12
import RFT31SignedActionAt26
import RFT31SignedActionAt21
import RFT31SignedActionAt20
import RFT31SignedActionAt28
import RFT31SignedActionAt24
import RFT31SignedActionAt27
import RFT31SignedActionAt25
import RFT31SignedActionAt29

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

/-- Twelve identity arrows and 17 explicit nonidentity comparisons. -/
theorem allArrows (i : Fin 29) : accepted i := by
  fin_cases i
  · exact same (indexedStart 0)
  · exact same (indexedStart 1)
  · exact same (indexedStart 2)
  · exact same (indexedStart 3)
  · exact at05
  · exact same (indexedStart 5)
  · exact same (indexedStart 6)
  · exact at08
  · exact at09
  · exact same (indexedStart 9)
  · exact same (indexedStart 10)
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact same (indexedStart 17)
  · exact same (indexedStart 18)
  · exact at20
  · exact at21
  · exact same (indexedStart 21)
  · exact same (indexedStart 22)
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29

theorem fromLeader (i : Fin 29) :
    direct (indexedStart (leader (part i))) (indexedStart i) :=
  ⟨nominated i,allArrows i⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

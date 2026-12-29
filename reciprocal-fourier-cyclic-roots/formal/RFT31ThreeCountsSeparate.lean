module

import RFT31OriginalSixCandidate
public import RFT31ThreeCountsLedger
public import RFT31SignedActionArrows
import RFT31ThreeCountsInvariant

public section

open RFT31.OriginalSix.Pilot.FaceBridge renaming indexed_narrow → shortIndex

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

theorem separate (i j : Fin 12) : joinedAt (leader i) (leader j) ↔ i = j := by
  constructor
  · intro h
    have hs := invariant (shortIndex (leader i)) (shortIndex (leader j)) h
    rw [evaluated,evaluated] at hs
    exact separateScores i j hs
  · rintro rfl
    exact joinedSelf _

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

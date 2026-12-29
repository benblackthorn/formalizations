module

public import RFT31LiteralLabels
public import RFT31ThreeCountsTable
import RFT31ThreeCountsPart0
import RFT31ThreeCountsPart1
import RFT31ThreeCountsPart2

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

theorem confirmsAll (k d : Fin 12) : confirms k d :=
  twelve_cases (fun a => confirms a d)
    (checks01 d) (checks02 d) (checks03 d) (checks04 d)
    (checks06 d) (checks07 d) (checks10 d) (checks11 d)
    (checks18 d) (checks19 d) (checks22 d) (checks23 d) k

theorem evaluated (k : Fin 12) : score (indexedStart (leader k)) = expected k := by
  rw [readAll, ← addSlots]
  exact Finset.sum_congr rfl (fun d _ => confirmsAll k d)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

module

public import Cyc22HistoricalWeight
import Cyc22SquareTenComplete
import Cyc22SquareTideQuartetTotal

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace HistoricalWeight

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- The inclusive count already contains both orders of every mask.
A rank-eight minor pays just its second unit here. -/
theorem tenth (q : C22ProjectiveRoot) : bandTotal 10 = 29040000 := by
  rw [at_width q (s := 10),
    Cyc22.Rect.Grading.Regular.Singleton.Decade.width_ten q.property,
    Cyc22.Rect.Grading.Regular.Tide.Coast.raw_ten q.property]
  norm_num

end HistoricalWeight

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

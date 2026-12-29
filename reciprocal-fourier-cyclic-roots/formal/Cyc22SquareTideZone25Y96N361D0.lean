module

public import Cyc22SquareTideZone25Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh25

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

/-- Exhaust the candidate pairs for the two fixed masks 96 and 361. -/
theorem verify96n361 : covers 2 5 (decode 96) (decode 361) slate := by
  apply Cover.from_lists mem_low2y96 mem_high25n361
  decide +kernel

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

module

public import Cyc22SquareTideZone24Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh24

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone24

/-- Exhaust the candidate pairs for the two fixed masks 96 and 240. -/
theorem verify96n240 : covers 2 4 (decode 96) (decode 240) slate := by
  apply Cover.from_lists mem_low2y96 mem_high24n240
  decide +kernel

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone24

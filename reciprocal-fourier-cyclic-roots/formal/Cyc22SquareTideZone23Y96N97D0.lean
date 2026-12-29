module

public import Cyc22SquareTideZone23Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh23

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone23

/-- Exhaust the candidate pairs for the two fixed masks 96 and 97. -/
theorem verify96n97 : covers 2 3 (decode 96) (decode 97) slate := by
  apply Cover.from_lists mem_low2y96 mem_high23n97
  decide +kernel

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone23

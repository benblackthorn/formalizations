module

public import Cyc22SquareTideZone25Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh25

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

private theorem verify96n47part0 :
    ([317,366,543,559,591,655,783,1086,1197,1323] : List ℕ).all
      (Cover.row slate 96 47 low2y96) = true := by
  decide +kernel

private theorem verify96n47part1 :
    ([1551] : List ℕ).all (Cover.row slate 96 47 low2y96) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 96 and 47. -/
theorem verify96n47 : covers 2 5 (decode 96) (decode 47) slate := by
  apply Cover.from_lists mem_low2y96 mem_high25n47
  change (
      [317,366,543,559,591,655,783,1086,1197,1323] ++
      [1551]).all (Cover.row slate 96 47 low2y96) = true
  simp only [List.all_append, Bool.and_true,
    verify96n47part0,
    verify96n47part1]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

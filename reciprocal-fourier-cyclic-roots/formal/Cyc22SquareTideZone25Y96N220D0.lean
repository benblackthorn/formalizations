module

public import Cyc22SquareTideZone25Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh25

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

private theorem verify96n220part0 :
    ([207,504,605,606,636,732,860,1181,1242,1260] : List ℕ).all
      (Cover.row slate 96 220 low2y96) = true := by
  decide +kernel

private theorem verify96n220part1 :
    ([1628] : List ℕ).all (Cover.row slate 96 220 low2y96) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 96 and 220. -/
theorem verify96n220 : covers 2 5 (decode 96) (decode 220) slate := by
  apply Cover.from_lists mem_low2y96 mem_high25n220
  change (
      [207,504,605,606,636,732,860,1181,1242,1260] ++
      [1628]).all (Cover.row slate 96 220 low2y96) = true
  simp only [List.all_append, Bool.and_true,
    verify96n220part0,
    verify96n220part1]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

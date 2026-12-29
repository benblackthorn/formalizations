module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCover
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private theorem verify52n46part0 :
    ([110,115] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part1 :
    ([205,248] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part2 :
    ([285,302] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part3 :
    ([334,358] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part4 :
    ([362,364] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part5 :
    ([406,419] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part6 :
    ([628,647] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part7 :
    ([666,738] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part8 :
    ([779,805] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part9 :
    ([818,936] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part10 :
    ([1051,1180] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part11 :
    ([1202,1222] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part12 :
    ([1287,1336] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part13 :
    ([1418,1444] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part14 :
    ([1577,1610] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

private theorem verify52n46part15 :
    ([1804] : List ℕ).all (Cover.row slate 52 46 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 46. -/
theorem verify52n46 : covers 3 4 (decode 52) (decode 46) slate := by
  apply Cover.from_lists mem_low3y52 mem_high34n46
  change (
      [110,115] ++
      [205,248] ++
      [285,302] ++
      [334,358] ++
      [362,364] ++
      [406,419] ++
      [628,647] ++
      [666,738] ++
      [779,805] ++
      [818,936] ++
      [1051,1180] ++
      [1202,1222] ++
      [1287,1336] ++
      [1418,1444] ++
      [1577,1610] ++
      [1804]).all (Cover.row slate 52 46 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n46part0,
    verify52n46part1,
    verify52n46part2,
    verify52n46part3,
    verify52n46part4,
    verify52n46part5,
    verify52n46part6,
    verify52n46part7,
    verify52n46part8,
    verify52n46part9,
    verify52n46part10,
    verify52n46part11,
    verify52n46part12,
    verify52n46part13,
    verify52n46part14,
    verify52n46part15]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

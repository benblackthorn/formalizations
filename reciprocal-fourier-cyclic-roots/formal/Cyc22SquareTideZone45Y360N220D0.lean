module

public import Cyc22SquareTideZone45Y53N234D0
public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private theorem listed360n220 : ∀ q ∈ list53n234, (360, q.1, 220, q.2) ∈ slate := by
  intro q mem
  simp [list53n234] at mem

private theorem verify360n220part0 :
    ([190,221] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part1 :
    ([235,317] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part2 :
    ([347,359] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part3 :
    ([407,504] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part4 :
    ([571,599] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part5 :
    ([655,756] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part6 :
    ([876,882] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part7 :
    ([924,938] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part8 :
    ([945,966] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part9 :
    ([969,1079] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part10 :
    ([1103,1260] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part11 :
    ([1266,1372] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part12 :
    ([1386,1393] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part13 :
    ([1434,1446] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part14 :
    ([1449,1477] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part15 :
    ([1596,1626] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part16 :
    ([1638,1641] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part17 :
    ([1686,1689] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part18 :
    ([1701,1731] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part19 :
    ([1806,1813] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

private theorem verify360n220part20 :
    ([2000] : List ℕ).all (Tally.row list53n234 360 220 low4y360) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 360 and 220. -/
theorem verify360n220 : covers 4 5 (decode 360) (decode 220) slate := by
  apply Tally.checked list53n234 permitted listed360n220
    mem_low4y360 mem_high45n220
  change (
      [190,221] ++
      [235,317] ++
      [347,359] ++
      [407,504] ++
      [571,599] ++
      [655,756] ++
      [876,882] ++
      [924,938] ++
      [945,966] ++
      [969,1079] ++
      [1103,1260] ++
      [1266,1372] ++
      [1386,1393] ++
      [1434,1446] ++
      [1449,1477] ++
      [1596,1626] ++
      [1638,1641] ++
      [1686,1689] ++
      [1701,1731] ++
      [1806,1813] ++
      [2000]).all (Tally.row list53n234 360 220 low4y360) = true
  simp only [List.all_append, Bool.and_true,
    verify360n220part0,
    verify360n220part1,
    verify360n220part2,
    verify360n220part3,
    verify360n220part4,
    verify360n220part5,
    verify360n220part6,
    verify360n220part7,
    verify360n220part8,
    verify360n220part9,
    verify360n220part10,
    verify360n220part11,
    verify360n220part12,
    verify360n220part13,
    verify360n220part14,
    verify360n220part15,
    verify360n220part16,
    verify360n220part17,
    verify360n220part18,
    verify360n220part19,
    verify360n220part20]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

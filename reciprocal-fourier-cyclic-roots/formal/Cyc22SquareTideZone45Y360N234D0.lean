module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list360n234 : List (ℕ × ℕ) :=
  [(1543,1260)]

private theorem listed360n234 : ∀ q ∈ list360n234, (360, q.1, 234, q.2) ∈ slate := by
  intro q mem
  simp only [list360n234, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))

private theorem verify360n234part0 :
    ([190,221] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part1 :
    ([235,317] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part2 :
    ([347,359] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part3 :
    ([407,504] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part4 :
    ([571,599] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part5 :
    ([655,756] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part6 :
    ([876,882] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part7 :
    ([924,938] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part8 :
    ([945,966] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part9 :
    ([969,1079] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part10 :
    ([1103,1260] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part11 :
    ([1266,1372] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part12 :
    ([1386,1393] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part13 :
    ([1434,1446] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part14 :
    ([1449,1477] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part15 :
    ([1596,1626] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part16 :
    ([1638,1641] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part17 :
    ([1686,1689] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part18 :
    ([1701,1731] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part19 :
    ([1806,1827] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

private theorem verify360n234part20 :
    ([2000] : List ℕ).all (Tally.row list360n234 360 234 low4y360) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 360 and 234. -/
theorem verify360n234 : covers 4 5 (decode 360) (decode 234) slate := by
  apply Tally.checked list360n234 permitted listed360n234
    mem_low4y360 mem_high45n234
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
      [1806,1827] ++
      [2000]).all (Tally.row list360n234 360 234 low4y360) = true
  simp only [List.all_append, Bool.and_true,
    verify360n234part0,
    verify360n234part1,
    verify360n234part2,
    verify360n234part3,
    verify360n234part4,
    verify360n234part5,
    verify360n234part6,
    verify360n234part7,
    verify360n234part8,
    verify360n234part9,
    verify360n234part10,
    verify360n234part11,
    verify360n234part12,
    verify360n234part13,
    verify360n234part14,
    verify360n234part15,
    verify360n234part16,
    verify360n234part17,
    verify360n234part18,
    verify360n234part19,
    verify360n234part20]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

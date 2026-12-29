module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list360n47 : List (ℕ × ℕ) :=
  [(597,190), (1543,359)]

private theorem listed360n47 : ∀ q ∈ list360n47, (360, q.1, 47, q.2) ∈ slate := by
  intro q mem
  simp only [list360n47, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))

private theorem verify360n47part0 :
    ([190,221] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part1 :
    ([235,317] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part2 :
    ([347,359] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part3 :
    ([407,504] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part4 :
    ([571,599] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part5 :
    ([655,756] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part6 :
    ([876,882] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part7 :
    ([924,938] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part8 :
    ([945,966] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part9 :
    ([969,1079] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part10 :
    ([1103,1260] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part11 :
    ([1266,1372] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part12 :
    ([1386,1393] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part13 :
    ([1434,1446] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part14 :
    ([1449,1477] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part15 :
    ([1596,1626] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part16 :
    ([1638,1641] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part17 :
    ([1686,1689] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part18 :
    ([1701,1731] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part19 :
    ([1806,1813] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

private theorem verify360n47part20 :
    ([1827] : List ℕ).all (Tally.row list360n47 360 47 low4y360) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 360 and 47. -/
theorem verify360n47 : covers 4 5 (decode 360) (decode 47) slate := by
  apply Tally.checked list360n47 permitted listed360n47
    mem_low4y360 mem_high45n47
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
      [1827]).all (Tally.row list360n47 360 47 low4y360) = true
  simp only [List.all_append, Bool.and_true,
    verify360n47part0,
    verify360n47part1,
    verify360n47part2,
    verify360n47part3,
    verify360n47part4,
    verify360n47part5,
    verify360n47part6,
    verify360n47part7,
    verify360n47part8,
    verify360n47part9,
    verify360n47part10,
    verify360n47part11,
    verify360n47part12,
    verify360n47part13,
    verify360n47part14,
    verify360n47part15,
    verify360n47part16,
    verify360n47part17,
    verify360n47part18,
    verify360n47part19,
    verify360n47part20]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

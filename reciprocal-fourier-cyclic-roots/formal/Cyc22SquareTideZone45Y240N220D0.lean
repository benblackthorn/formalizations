module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list240n220 : List (ℕ × ℕ) :=
  [(1543,190), (1543,221), (1543,235), (1543,317), (1543,347), (1543,359), (1543,407),
   (1543,504), (1543,571), (1543,599), (1543,655), (1543,756), (1543,876), (1543,882),
   (1543,924), (1543,938), (1543,945), (1543,966), (1543,969), (1543,1079), (899,1103),
   (1543,1103), (1550,1103), (1558,1103), (1574,1103), (1543,1260), (1543,1266),
   (1543,1372), (1543,1386), (1543,1393), (1543,1434), (1543,1446), (1543,1449),
   (1543,1477), (1543,1596), (781,1626), (1543,1626), (1543,1638), (1543,1641),
   (1543,1686), (1543,1689), (1543,1701), (1543,1731), (1543,1806), (1543,1813),
   (1543,2000)]

private theorem listed240n220 : ∀ q ∈ list240n220, (240, q.1, 220, q.2) ∈ slate := by
  intro q mem
  simp only [list240n220, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))

private theorem verify240n220part0 :
    ([190,221] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part1 :
    ([235,317] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part2 :
    ([347,359] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part3 :
    ([407,504] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part4 :
    ([571,599] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part5 :
    ([655,756] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part6 :
    ([876,882] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part7 :
    ([924,938] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part8 :
    ([945,966] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part9 :
    ([969,1079] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part10 :
    ([1103,1260] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part11 :
    ([1266,1372] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part12 :
    ([1386,1393] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part13 :
    ([1434,1446] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part14 :
    ([1449,1477] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part15 :
    ([1596,1626] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part16 :
    ([1638,1641] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part17 :
    ([1686,1689] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part18 :
    ([1701,1731] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part19 :
    ([1806,1813] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

private theorem verify240n220part20 :
    ([2000] : List ℕ).all (Tally.row list240n220 240 220 low4y240) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 240 and 220. -/
theorem verify240n220 : covers 4 5 (decode 240) (decode 220) slate := by
  apply Tally.checked list240n220 permitted listed240n220
    mem_low4y240 mem_high45n220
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
      [2000]).all (Tally.row list240n220 240 220 low4y240) = true
  simp only [List.all_append, Bool.and_true,
    verify240n220part0,
    verify240n220part1,
    verify240n220part2,
    verify240n220part3,
    verify240n220part4,
    verify240n220part5,
    verify240n220part6,
    verify240n220part7,
    verify240n220part8,
    verify240n220part9,
    verify240n220part10,
    verify240n220part11,
    verify240n220part12,
    verify240n220part13,
    verify240n220part14,
    verify240n220part15,
    verify240n220part16,
    verify240n220part17,
    verify240n220part18,
    verify240n220part19,
    verify240n220part20]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

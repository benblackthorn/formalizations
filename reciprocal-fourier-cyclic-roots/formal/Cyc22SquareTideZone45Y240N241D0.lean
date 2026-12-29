module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list240n241 : List (ℕ × ℕ) :=
  [(1543,190), (1543,221), (1543,235), (1543,317), (1543,347), (1543,359), (1543,407),
   (241,504), (361,504), (409,504), (613,504), (661,504), (781,504), (1123,504),
   (1171,504), (1291,504), (1543,504), (1543,571), (1543,599), (1543,655), (241,756),
   (361,756), (409,756), (613,756), (661,756), (781,756), (1123,756), (1171,756),
   (1291,756), (1543,756), (241,876), (361,876), (409,876), (613,876), (661,876),
   (781,876), (1123,876), (1171,876), (1291,876), (1543,876), (1543,882), (241,924),
   (361,924), (409,924), (613,924), (661,924), (781,924), (1123,924), (1171,924),
   (1291,924), (1543,924), (1543,938), (1543,966), (1543,1079), (1543,1103), (241,1266),
   (361,1266), (409,1266), (613,1266), (661,1266), (781,1266), (1123,1266), (1171,1266),
   (1291,1266), (1543,1266), (241,1386), (361,1386), (409,1386), (613,1386), (661,1386),
   (781,1386), (1123,1386), (1171,1386), (1291,1386), (1543,1386), (241,1434),
   (361,1434), (409,1434), (613,1434), (661,1434), (781,1434), (1123,1434), (1171,1434),
   (1291,1434), (1543,1434), (1543,1446), (241,1638), (361,1638), (409,1638), (613,1638),
   (661,1638), (781,1638), (1123,1638), (1171,1638), (1291,1638), (1543,1638),
   (241,1686), (361,1686), (409,1686), (570,1686), (613,1686), (661,1686), (781,1686),
   (1123,1686), (1171,1686), (1291,1686), (1543,1686)]

private theorem listed240n241 : ∀ q ∈ list240n241, (240, q.1, 241, q.2) ∈ slate := by
  intro q mem
  simp only [list240n241, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))

private theorem verify240n241part0 :
    ([190,221] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part1 :
    ([235,317] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part2 :
    ([347,359] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part3 :
    ([407,504] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part4 :
    ([571,599] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part5 :
    ([655,756] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part6 :
    ([876,882] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part7 :
    ([924,938] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part8 :
    ([966,1079] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part9 :
    ([1103,1266] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part10 :
    ([1386,1434] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part11 :
    ([1446,1638] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

private theorem verify240n241part12 :
    ([1686] : List ℕ).all (Tally.row list240n241 240 241 low4y240) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 240 and 241. -/
theorem verify240n241 : covers 4 5 (decode 240) (decode 241) slate := by
  apply Tally.checked list240n241 permitted listed240n241
    mem_low4y240 mem_high45n241
  change (
      [190,221] ++
      [235,317] ++
      [347,359] ++
      [407,504] ++
      [571,599] ++
      [655,756] ++
      [876,882] ++
      [924,938] ++
      [966,1079] ++
      [1103,1266] ++
      [1386,1434] ++
      [1446,1638] ++
      [1686]).all (Tally.row list240n241 240 241 low4y240) = true
  simp only [List.all_append, Bool.and_true,
    verify240n241part0,
    verify240n241part1,
    verify240n241part2,
    verify240n241part3,
    verify240n241part4,
    verify240n241part5,
    verify240n241part6,
    verify240n241part7,
    verify240n241part8,
    verify240n241part9,
    verify240n241part10,
    verify240n241part11,
    verify240n241part12]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

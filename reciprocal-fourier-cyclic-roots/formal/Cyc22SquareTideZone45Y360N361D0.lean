module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list360n361 : List (ℕ × ℕ) :=
  [(241,504), (361,504), (409,504), (613,504), (661,504), (781,504), (1123,504),
   (1171,504), (1291,504), (1543,504), (661,571), (1171,571), (241,756), (361,756),
   (409,756), (613,756), (661,756), (781,756), (1123,756), (1171,756), (1291,756),
   (1543,756), (241,876), (361,876), (409,876), (613,876), (661,876), (781,876),
   (1123,876), (1171,876), (1291,876), (1543,876), (241,924), (361,924), (409,924),
   (613,924), (661,924), (781,924), (1123,924), (1171,924), (1291,924), (1543,924),
   (241,1266), (361,1266), (409,1266), (613,1266), (661,1266), (781,1266), (1123,1266),
   (1171,1266), (1291,1266), (1543,1266), (241,1386), (361,1386), (409,1386), (613,1386),
   (661,1386), (781,1386), (1123,1386), (1171,1386), (1291,1386), (1543,1386),
   (241,1434), (361,1434), (409,1434), (613,1434), (661,1434), (781,1434), (1123,1434),
   (1171,1434), (1291,1434), (1543,1434), (241,1638), (361,1638), (409,1638), (613,1638),
   (661,1638), (781,1638), (1123,1638), (1171,1638), (1291,1638), (1543,1638),
   (234,1806), (241,1806), (361,1806), (409,1806), (421,1806), (570,1806), (613,1806),
   (661,1806), (781,1806), (1123,1806), (1171,1806), (1291,1806), (1543,1806)]

private theorem listed360n361 : ∀ q ∈ list360n361, (360, q.1, 361, q.2) ∈ slate := by
  intro q mem
  simp only [list360n361, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))

private theorem verify360n361part0 :
    ([190,221] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part1 :
    ([235,317] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part2 :
    ([347,359] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part3 :
    ([407,504] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part4 :
    ([571,599] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part5 :
    ([655,756] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part6 :
    ([876,882] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part7 :
    ([924,938] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part8 :
    ([966,1079] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part9 :
    ([1103,1266] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part10 :
    ([1386,1434] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part11 :
    ([1446,1638] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

private theorem verify360n361part12 :
    ([1806] : List ℕ).all (Tally.row list360n361 360 361 low4y360) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 360 and 361. -/
theorem verify360n361 : covers 4 5 (decode 360) (decode 361) slate := by
  apply Tally.checked list360n361 permitted listed360n361
    mem_low4y360 mem_high45n361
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
      [1806]).all (Tally.row list360n361 360 361 low4y360) = true
  simp only [List.all_append, Bool.and_true,
    verify360n361part0,
    verify360n361part1,
    verify360n361part2,
    verify360n361part3,
    verify360n361part4,
    verify360n361part5,
    verify360n361part6,
    verify360n361part7,
    verify360n361part8,
    verify360n361part9,
    verify360n361part10,
    verify360n361part11,
    verify360n361part12]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list97n240 : List (ℕ × ℕ) :=
  [(1170,55), (1170,122), (240,241), (360,241), (408,241), (612,241), (660,241),
   (780,241), (1122,241), (1170,241), (1290,241), (1542,241), (780,348), (240,361),
   (360,361), (408,361), (612,361), (660,361), (780,361), (786,361), (1122,361),
   (1170,361), (1290,361), (1542,361), (240,409), (360,409), (408,409), (612,409),
   (660,409), (780,409), (1122,409), (1170,409), (1290,409), (1542,409), (780,419),
   (1542,570), (780,602), (240,613), (360,613), (408,613), (612,613), (660,613),
   (780,613), (1122,613), (1170,613), (1290,613), (1542,613), (240,661), (360,661),
   (408,661), (612,661), (660,661), (780,661), (786,661), (1122,661), (1170,661),
   (1290,661), (1542,661), (408,678), (780,962), (240,1123), (360,1123), (408,1123),
   (612,1123), (660,1123), (780,1123), (1122,1123), (1170,1123), (1290,1123),
   (1542,1123), (240,1171), (360,1171), (408,1171), (612,1171), (660,1171), (780,1171),
   (1122,1171), (1170,1171), (1290,1171), (1542,1171), (1290,1194)]

private theorem listed97n240 : ∀ q ∈ list97n240, (97, q.1, 240, q.2) ∈ slate := by
  intro q mem
  simp only [list97n240, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))

private theorem verify97n240part0 :
    ([55,122,203,241] : List ℕ).all (Tally.row list97n240 97 240 low3y97) = true := by
  decide +kernel

private theorem verify97n240part1 :
    ([348,361,409,419] : List ℕ).all (Tally.row list97n240 97 240 low3y97) = true := by
  decide +kernel

private theorem verify97n240part2 :
    ([484,570,602,613] : List ℕ).all (Tally.row list97n240 97 240 low3y97) = true := by
  decide +kernel

private theorem verify97n240part3 :
    ([618,626,661,678] : List ℕ).all (Tally.row list97n240 97 240 low3y97) = true := by
  decide +kernel

private theorem verify97n240part4 :
    ([962,1123,1171,1194] : List ℕ).all (Tally.row list97n240 97 240 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 240. -/
theorem verify97n240 : covers 3 4 (decode 97) (decode 240) slate := by
  apply Tally.checked list97n240 permitted listed97n240
    mem_low3y97 mem_high34n240
  change (
      [55,122,203,241] ++
      [348,361,409,419] ++
      [484,570,602,613] ++
      [618,626,661,678] ++
      [962,1123,1171,1194]).all (Tally.row list97n240 97 240 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n240part0,
    verify97n240part1,
    verify97n240part2,
    verify97n240part3,
    verify97n240part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

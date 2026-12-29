module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list97n360 : List (ℕ × ℕ) :=
  [(652,302), (1542,302), (786,307), (240,361), (360,361), (408,361), (612,361),
   (660,361), (780,361), (1122,361), (1170,361), (1290,361), (1542,361), (240,409),
   (360,409), (408,409), (612,409), (660,409), (780,409), (786,409), (1122,409),
   (1170,409), (1290,409), (1542,409), (1170,458), (1542,570), (660,590), (240,613),
   (360,613), (408,613), (612,613), (660,613), (780,613), (1122,613), (1170,613),
   (1290,613), (1542,613), (240,781), (360,781), (408,781), (612,781), (660,781),
   (780,781), (1122,781), (1170,781), (1290,781), (1542,781), (780,1114), (240,1123),
   (360,1123), (408,1123), (612,1123), (660,1123), (780,1123), (1122,1123), (1170,1123),
   (1290,1123), (1542,1123), (240,1291), (360,1291), (408,1291), (612,1291), (660,1291),
   (780,1291), (1122,1291), (1170,1291), (1290,1291), (1542,1291), (780,61), (240,241),
   (360,241), (408,241), (612,241), (660,241), (780,241), (1122,241), (1170,241),
   (1290,241), (1542,241)]

private theorem listed97n360 : ∀ q ∈ list97n360, (97, q.1, 360, q.2) ∈ slate := by
  intro q mem
  simp only [list97n360, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))

private theorem verify97n360part0 :
    ([61,230,241,302] : List ℕ).all (Tally.row list97n360 97 360 low3y97) = true := by
  decide +kernel

private theorem verify97n360part1 :
    ([307,342,361,409] : List ℕ).all (Tally.row list97n360 97 360 low3y97) = true := by
  decide +kernel

private theorem verify97n360part2 :
    ([458,570,590,613] : List ℕ).all (Tally.row list97n360 97 360 low3y97) = true := by
  decide +kernel

private theorem verify97n360part3 :
    ([781,866,1114,1123] : List ℕ).all (Tally.row list97n360 97 360 low3y97) = true := by
  decide +kernel

private theorem verify97n360part4 :
    ([1291] : List ℕ).all (Tally.row list97n360 97 360 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 360. -/
theorem verify97n360 : covers 3 4 (decode 97) (decode 360) slate := by
  apply Tally.checked list97n360 permitted listed97n360
    mem_low3y97 mem_high34n360
  change (
      [61,230,241,302] ++
      [307,342,361,409] ++
      [458,570,590,613] ++
      [781,866,1114,1123] ++
      [1291]).all (Tally.row list97n360 97 360 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n360part0,
    verify97n360part1,
    verify97n360part2,
    verify97n360part3,
    verify97n360part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

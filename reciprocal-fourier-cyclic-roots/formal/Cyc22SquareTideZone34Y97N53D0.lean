module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list97n53 : List (ℕ × ℕ) :=
  [(780,94), (652,151), (1542,151), (780,299), (408,339), (780,684), (780,775),
   (660,793), (780,1051), (660,1380), (780,1425), (780,1617), (780,1712), (408,1825)]

private theorem listed97n53 : ∀ q ∈ list97n53, (97, q.1, 53, q.2) ∈ slate := by
  intro q mem
  simp only [list97n53, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))

private theorem verify97n53part0 :
    ([61,94,151,205] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part1 :
    ([242,299,339,376] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part2 :
    ([412,422,481,563] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part3 :
    ([597,684,775,793] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part4 :
    ([1051,1109,1187,1380] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part5 :
    ([1425,1557,1574,1605] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

private theorem verify97n53part6 :
    ([1617,1620,1712,1825] : List ℕ).all (Tally.row list97n53 97 53 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 53. -/
theorem verify97n53 : covers 3 4 (decode 97) (decode 53) slate := by
  apply Tally.checked list97n53 permitted listed97n53
    mem_low3y97 mem_high34n53
  change (
      [61,94,151,205] ++
      [242,299,339,376] ++
      [412,422,481,563] ++
      [597,684,775,793] ++
      [1051,1109,1187,1380] ++
      [1425,1557,1574,1605] ++
      [1617,1620,1712,1825]).all (Tally.row list97n53 97 53 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n53part0,
    verify97n53part1,
    verify97n53part2,
    verify97n53part3,
    verify97n53part4,
    verify97n53part5,
    verify97n53part6]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

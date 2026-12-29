module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list97n46 : List (ℕ × ℕ) :=
  [(780,115), (780,248), (780,285), (652,302), (1542,302), (780,628), (780,647),
   (780,818), (780,1051), (780,1202), (1170,1222), (780,1418), (780,1610), (408,1804)]

private theorem listed97n46 : ∀ q ∈ list97n46, (97, q.1, 46, q.2) ∈ slate := by
  intro q mem
  simp only [list97n46, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))

private theorem verify97n46part0 :
    ([110,115,205,248] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part1 :
    ([285,302,334,358] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part2 :
    ([362,364,406,419] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part3 :
    ([628,647,666,738] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part4 :
    ([779,805,818,936] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part5 :
    ([1051,1180,1202,1222] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part6 :
    ([1287,1336,1418,1444] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

private theorem verify97n46part7 :
    ([1577,1610,1804] : List ℕ).all (Tally.row list97n46 97 46 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 46. -/
theorem verify97n46 : covers 3 4 (decode 97) (decode 46) slate := by
  apply Tally.checked list97n46 permitted listed97n46
    mem_low3y97 mem_high34n46
  change (
      [110,115,205,248] ++
      [285,302,334,358] ++
      [362,364,406,419] ++
      [628,647,666,738] ++
      [779,805,818,936] ++
      [1051,1180,1202,1222] ++
      [1287,1336,1418,1444] ++
      [1577,1610,1804]).all (Tally.row list97n46 97 46 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n46part0,
    verify97n46part1,
    verify97n46part2,
    verify97n46part3,
    verify97n46part4,
    verify97n46part5,
    verify97n46part6,
    verify97n46part7]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

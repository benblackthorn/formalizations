module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n241 : List (ℕ × ℕ) :=
  [(1170,573), (1170,599)]

private theorem listed97n241 : ∀ q ∈ list97n241, (97, q.1, 241, q.2) ∈ slate := by
  intro q mem
  simp only [list97n241, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))

private theorem verify97n241part0 :
    ([237,411,413,441] : List ℕ).all (Tally.row list97n241 97 241 low3y97) = true := by
  decide +kernel

private theorem verify97n241part1 :
    ([573,599,634,739] : List ℕ).all (Tally.row list97n241 97 241 low3y97) = true := by
  decide +kernel

private theorem verify97n241part2 :
    ([1223] : List ℕ).all (Tally.row list97n241 97 241 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 241. -/
theorem verify97n241 : covers 3 5 (decode 97) (decode 241) slate := by
  apply Tally.checked list97n241 permitted listed97n241
    mem_low3y97 mem_high35n241
  change (
      [237,411,413,441] ++
      [573,599,634,739] ++
      [1223]).all (Tally.row list97n241 97 241 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n241part0,
    verify97n241part1,
    verify97n241part2]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n234 : List (ℕ × ℕ) :=
  [(1170,504), (652,655), (1170,1083), (1170,1223), (1170,1626)]

private theorem listed97n234 : ∀ q ∈ list97n234, (97, q.1, 234, q.2) ∈ slate := by
  intro q mem
  simp only [list97n234, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))

private theorem verify97n234part0 :
    ([95,237,462,483] : List ℕ).all (Tally.row list97n234 97 234 low3y97) = true := by
  decide +kernel

private theorem verify97n234part1 :
    ([504,655,940,1071] : List ℕ).all (Tally.row list97n234 97 234 low3y97) = true := by
  decide +kernel

private theorem verify97n234part2 :
    ([1083,1131,1195,1223] : List ℕ).all (Tally.row list97n234 97 234 low3y97) = true := by
  decide +kernel

private theorem verify97n234part3 :
    ([1323,1394,1446,1579] : List ℕ).all (Tally.row list97n234 97 234 low3y97) = true := by
  decide +kernel

private theorem verify97n234part4 :
    ([1626,1644,1762,1930] : List ℕ).all (Tally.row list97n234 97 234 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 234. -/
theorem verify97n234 : covers 3 5 (decode 97) (decode 234) slate := by
  apply Tally.checked list97n234 permitted listed97n234
    mem_low3y97 mem_high35n234
  change (
      [95,237,462,483] ++
      [504,655,940,1071] ++
      [1083,1131,1195,1223] ++
      [1323,1394,1446,1579] ++
      [1626,1644,1762,1930]).all (Tally.row list97n234 97 234 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n234part0,
    verify97n234part1,
    verify97n234part2,
    verify97n234part3,
    verify97n234part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

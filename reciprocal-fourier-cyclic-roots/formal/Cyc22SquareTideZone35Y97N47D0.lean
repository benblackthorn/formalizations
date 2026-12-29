module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n47 : List (ℕ × ℕ) :=
  [(147,190), (652,190), (1043,190), (1170,190), (1170,347), (408,606), (1170,1117),
   (660,1141), (660,1799)]

private theorem listed97n47 : ∀ q ∈ list97n47, (97, q.1, 47, q.2) ∈ slate := by
  intro q mem
  simp only [list97n47, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))

private theorem verify97n47part0 :
    ([125,190,347,366] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

private theorem verify97n47part1 :
    ([567,606,873,1085] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

private theorem verify97n47part2 :
    ([1117,1133,1141,1145] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

private theorem verify97n47part3 :
    ([1148,1258,1295,1303] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

private theorem verify97n47part4 :
    ([1319,1351,1415,1449] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

private theorem verify97n47part5 :
    ([1638,1699,1799] : List ℕ).all (Tally.row list97n47 97 47 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 47. -/
theorem verify97n47 : covers 3 5 (decode 97) (decode 47) slate := by
  apply Tally.checked list97n47 permitted listed97n47
    mem_low3y97 mem_high35n47
  change (
      [125,190,347,366] ++
      [567,606,873,1085] ++
      [1117,1133,1141,1145] ++
      [1148,1258,1295,1303] ++
      [1319,1351,1415,1449] ++
      [1638,1699,1799]).all (Tally.row list97n47 97 47 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n47part0,
    verify97n47part1,
    verify97n47part2,
    verify97n47part3,
    verify97n47part4,
    verify97n47part5]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

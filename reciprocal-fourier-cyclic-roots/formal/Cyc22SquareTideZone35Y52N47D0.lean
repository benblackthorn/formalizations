module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n47 : List (ℕ × ℕ) :=
  [(588,190), (1409,190), (329,347), (840,366), (1545,1799)]

private theorem listed52n47 : ∀ q ∈ list52n47, (52, q.1, 47, q.2) ∈ slate := by
  intro q mem
  simp only [list52n47, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))

private theorem verify52n47part0 :
    ([125,190] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part1 :
    ([347,366] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part2 :
    ([567,606] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part3 :
    ([873,1085] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part4 :
    ([1117,1133] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part5 :
    ([1141,1145] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part6 :
    ([1148,1258] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part7 :
    ([1295,1303] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part8 :
    ([1319,1351] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part9 :
    ([1415,1449] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part10 :
    ([1638,1699] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

private theorem verify52n47part11 :
    ([1799] : List ℕ).all (Tally.row list52n47 52 47 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 47. -/
theorem verify52n47 : covers 3 5 (decode 52) (decode 47) slate := by
  apply Tally.checked list52n47 permitted listed52n47
    mem_low3y52 mem_high35n47
  change (
      [125,190] ++
      [347,366] ++
      [567,606] ++
      [873,1085] ++
      [1117,1133] ++
      [1141,1145] ++
      [1148,1258] ++
      [1295,1303] ++
      [1319,1351] ++
      [1415,1449] ++
      [1638,1699] ++
      [1799]).all (Tally.row list52n47 52 47 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n47part0,
    verify52n47part1,
    verify52n47part2,
    verify52n47part3,
    verify52n47part4,
    verify52n47part5,
    verify52n47part6,
    verify52n47part7,
    verify52n47part8,
    verify52n47part9,
    verify52n47part10,
    verify52n47part11]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

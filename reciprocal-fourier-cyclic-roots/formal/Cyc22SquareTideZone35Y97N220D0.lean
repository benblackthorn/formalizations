module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n220 : List (ℕ × ℕ) :=
  [(660,343), (652,605), (1542,605), (652,606), (1542,606), (652,636), (1542,636),
   (652,732), (1542,732), (652,860), (1542,860), (142,1103), (526,1103), (646,1103),
   (650,1103), (652,1103), (1170,1266), (660,1433), (408,1481), (652,1628), (1542,1628)]

private theorem listed97n220 : ∀ q ∈ list97n220, (97, q.1, 220, q.2) ∈ slate := by
  intro q mem
  simp only [list97n220, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))

private theorem verify97n220part0 :
    ([123,189,343,438] : List ℕ).all (Tally.row list97n220 97 220 low3y97) = true := by
  decide +kernel

private theorem verify97n220part1 :
    ([473,605,606,636] : List ℕ).all (Tally.row list97n220 97 220 low3y97) = true := by
  decide +kernel

private theorem verify97n220part2 :
    ([732,860,1086,1103] : List ℕ).all (Tally.row list97n220 97 220 low3y97) = true := by
  decide +kernel

private theorem verify97n220part3 :
    ([1241,1266,1369,1433] : List ℕ).all (Tally.row list97n220 97 220 low3y97) = true := by
  decide +kernel

private theorem verify97n220part4 :
    ([1481,1489,1496,1628] : List ℕ).all (Tally.row list97n220 97 220 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 220. -/
theorem verify97n220 : covers 3 5 (decode 97) (decode 220) slate := by
  apply Tally.checked list97n220 permitted listed97n220
    mem_low3y97 mem_high35n220
  change (
      [123,189,343,438] ++
      [473,605,606,636] ++
      [732,860,1086,1103] ++
      [1241,1266,1369,1433] ++
      [1481,1489,1496,1628]).all (Tally.row list97n220 97 220 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n220part0,
    verify97n220part1,
    verify97n220part2,
    verify97n220part3,
    verify97n220part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

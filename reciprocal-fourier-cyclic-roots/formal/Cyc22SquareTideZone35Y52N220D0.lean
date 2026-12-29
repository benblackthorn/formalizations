module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n220 : List (ℕ × ℕ) :=
  [(90,605), (771,605), (1186,605), (90,606), (771,606), (1186,606), (90,636), (771,636),
   (1186,636), (90,732), (771,732), (840,732), (1186,732), (90,860), (771,860),
   (1186,860), (643,1103), (778,1103), (1409,1103), (90,1628), (771,1628), (1186,1628)]

private theorem listed52n220 : ∀ q ∈ list52n220, (52, q.1, 220, q.2) ∈ slate := by
  intro q mem
  simp only [list52n220, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))

private theorem verify52n220part0 :
    ([123,189] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part1 :
    ([343,438] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part2 :
    ([473,605] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part3 :
    ([606,636] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part4 :
    ([732,860] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part5 :
    ([1086,1103] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part6 :
    ([1241,1266] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part7 :
    ([1369,1433] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part8 :
    ([1481,1489] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

private theorem verify52n220part9 :
    ([1496,1628] : List ℕ).all (Tally.row list52n220 52 220 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 220. -/
theorem verify52n220 : covers 3 5 (decode 52) (decode 220) slate := by
  apply Tally.checked list52n220 permitted listed52n220
    mem_low3y52 mem_high35n220
  change (
      [123,189] ++
      [343,438] ++
      [473,605] ++
      [606,636] ++
      [732,860] ++
      [1086,1103] ++
      [1241,1266] ++
      [1369,1433] ++
      [1481,1489] ++
      [1496,1628]).all (Tally.row list52n220 52 220 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n220part0,
    verify52n220part1,
    verify52n220part2,
    verify52n220part3,
    verify52n220part4,
    verify52n220part5,
    verify52n220part6,
    verify52n220part7,
    verify52n220part8,
    verify52n220part9]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

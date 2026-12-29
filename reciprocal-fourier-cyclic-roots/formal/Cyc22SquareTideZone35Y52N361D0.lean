module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n361 : List (ℕ × ℕ) :=
  [(840,237), (1545,858)]

private theorem listed52n361 : ∀ q ∈ list52n361, (52, q.1, 361, q.2) ∈ slate := by
  intro q mem
  simp only [list52n361, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))

private theorem verify52n361part0 :
    ([123,237] : List ℕ).all (Tally.row list52n361 52 361 low3y52) = true := by
  decide +kernel

private theorem verify52n361part1 :
    ([359,559] : List ℕ).all (Tally.row list52n361 52 361 low3y52) = true := by
  decide +kernel

private theorem verify52n361part2 :
    ([605,858] : List ℕ).all (Tally.row list52n361 52 361 low3y52) = true := by
  decide +kernel

private theorem verify52n361part3 :
    ([938,1295] : List ℕ).all (Tally.row list52n361 52 361 low3y52) = true := by
  decide +kernel

private theorem verify52n361part4 :
    ([1307,1323] : List ℕ).all (Tally.row list52n361 52 361 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 361. -/
theorem verify52n361 : covers 3 5 (decode 52) (decode 361) slate := by
  apply Tally.checked list52n361 permitted listed52n361
    mem_low3y52 mem_high35n361
  change (
      [123,237] ++
      [359,559] ++
      [605,858] ++
      [938,1295] ++
      [1307,1323]).all (Tally.row list52n361 52 361 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n361part0,
    verify52n361part1,
    verify52n361part2,
    verify52n361part3,
    verify52n361part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

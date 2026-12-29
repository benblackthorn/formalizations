module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n361 : List (ℕ × ℕ) :=
  [(1170,359), (660,605), (660,858)]

private theorem listed97n361 : ∀ q ∈ list97n361, (97, q.1, 361, q.2) ∈ slate := by
  intro q mem
  simp only [list97n361, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))

private theorem verify97n361part0 :
    ([123,237,359,559] : List ℕ).all (Tally.row list97n361 97 361 low3y97) = true := by
  decide +kernel

private theorem verify97n361part1 :
    ([605,858,938,1295] : List ℕ).all (Tally.row list97n361 97 361 low3y97) = true := by
  decide +kernel

private theorem verify97n361part2 :
    ([1307,1323] : List ℕ).all (Tally.row list97n361 97 361 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 361. -/
theorem verify97n361 : covers 3 5 (decode 97) (decode 361) slate := by
  apply Tally.checked list97n361 permitted listed97n361
    mem_low3y97 mem_high35n361
  change (
      [123,237,359,559] ++
      [605,858,938,1295] ++
      [1307,1323]).all (Tally.row list97n361 97 361 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n361part0,
    verify97n361part1,
    verify97n361part2]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

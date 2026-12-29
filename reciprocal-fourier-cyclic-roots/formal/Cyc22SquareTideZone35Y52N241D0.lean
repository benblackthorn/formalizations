module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n241 : List (ℕ × ℕ) :=
  [(840,237), (1192,237)]

private theorem listed52n241 : ∀ q ∈ list52n241, (52, q.1, 241, q.2) ∈ slate := by
  intro q mem
  simp only [list52n241, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))

private theorem verify52n241part0 :
    ([237,411] : List ℕ).all (Tally.row list52n241 52 241 low3y52) = true := by
  decide +kernel

private theorem verify52n241part1 :
    ([413,441] : List ℕ).all (Tally.row list52n241 52 241 low3y52) = true := by
  decide +kernel

private theorem verify52n241part2 :
    ([573,599] : List ℕ).all (Tally.row list52n241 52 241 low3y52) = true := by
  decide +kernel

private theorem verify52n241part3 :
    ([634,739] : List ℕ).all (Tally.row list52n241 52 241 low3y52) = true := by
  decide +kernel

private theorem verify52n241part4 :
    ([1223] : List ℕ).all (Tally.row list52n241 52 241 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 241. -/
theorem verify52n241 : covers 3 5 (decode 52) (decode 241) slate := by
  apply Tally.checked list52n241 permitted listed52n241
    mem_low3y52 mem_high35n241
  change (
      [237,411] ++
      [413,441] ++
      [573,599] ++
      [634,739] ++
      [1223]).all (Tally.row list52n241 52 241 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n241part0,
    verify52n241part1,
    verify52n241part2,
    verify52n241part3,
    verify52n241part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

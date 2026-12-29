module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n234 : List (ℕ × ℕ) :=
  [(840,237), (329,655), (1409,655), (329,1626), (840,1762)]

private theorem listed52n234 : ∀ q ∈ list52n234, (52, q.1, 234, q.2) ∈ slate := by
  intro q mem
  simp only [list52n234, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))

private theorem verify52n234part0 :
    ([95,237] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part1 :
    ([462,483] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part2 :
    ([504,655] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part3 :
    ([940,1071] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part4 :
    ([1083,1131] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part5 :
    ([1195,1223] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part6 :
    ([1323,1394] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part7 :
    ([1446,1579] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part8 :
    ([1626,1644] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

private theorem verify52n234part9 :
    ([1762,1930] : List ℕ).all (Tally.row list52n234 52 234 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 234. -/
theorem verify52n234 : covers 3 5 (decode 52) (decode 234) slate := by
  apply Tally.checked list52n234 permitted listed52n234
    mem_low3y52 mem_high35n234
  change (
      [95,237] ++
      [462,483] ++
      [504,655] ++
      [940,1071] ++
      [1083,1131] ++
      [1195,1223] ++
      [1323,1394] ++
      [1446,1579] ++
      [1626,1644] ++
      [1762,1930]).all (Tally.row list52n234 52 234 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n234part0,
    verify52n234part1,
    verify52n234part2,
    verify52n234part3,
    verify52n234part4,
    verify52n234part5,
    verify52n234part6,
    verify52n234part7,
    verify52n234part8,
    verify52n234part9]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

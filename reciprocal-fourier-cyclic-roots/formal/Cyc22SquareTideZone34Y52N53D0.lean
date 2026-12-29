module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list52n53 : List (ℕ × ℕ) :=
  [(90,151), (771,151), (1186,151)]

private theorem listed52n53 : ∀ q ∈ list52n53, (52, q.1, 53, q.2) ∈ slate := by
  intro q mem
  simp only [list52n53, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))

private theorem verify52n53part0 :
    ([61,94] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part1 :
    ([151,205] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part2 :
    ([242,299] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part3 :
    ([339,376] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part4 :
    ([412,422] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part5 :
    ([481,563] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part6 :
    ([597,684] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part7 :
    ([775,793] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part8 :
    ([1051,1109] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part9 :
    ([1187,1380] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part10 :
    ([1425,1557] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part11 :
    ([1574,1605] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part12 :
    ([1617,1620] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

private theorem verify52n53part13 :
    ([1712,1825] : List ℕ).all (Tally.row list52n53 52 53 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 53. -/
theorem verify52n53 : covers 3 4 (decode 52) (decode 53) slate := by
  apply Tally.checked list52n53 permitted listed52n53
    mem_low3y52 mem_high34n53
  change (
      [61,94] ++
      [151,205] ++
      [242,299] ++
      [339,376] ++
      [412,422] ++
      [481,563] ++
      [597,684] ++
      [775,793] ++
      [1051,1109] ++
      [1187,1380] ++
      [1425,1557] ++
      [1574,1605] ++
      [1617,1620] ++
      [1712,1825]).all (Tally.row list52n53 52 53 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n53part0,
    verify52n53part1,
    verify52n53part2,
    verify52n53part3,
    verify52n53part4,
    verify52n53part5,
    verify52n53part6,
    verify52n53part7,
    verify52n53part8,
    verify52n53part9,
    verify52n53part10,
    verify52n53part11,
    verify52n53part12,
    verify52n53part13]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

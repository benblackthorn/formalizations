module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list52n240 : List (ℕ × ℕ) :=
  [(1290,409), (139,661), (450,661), (705,661), (1290,661), (1545,661), (1856,661),
   (1856,1123), (1290,1171)]

private theorem listed52n240 : ∀ q ∈ list52n240, (52, q.1, 240, q.2) ∈ slate := by
  intro q mem
  simp only [list52n240, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))

private theorem verify52n240part0 :
    ([55,122] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part1 :
    ([203,241] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part2 :
    ([348,361] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part3 :
    ([409,419] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part4 :
    ([484,570] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part5 :
    ([602,613] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part6 :
    ([618,626] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part7 :
    ([661,678] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part8 :
    ([962,1123] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

private theorem verify52n240part9 :
    ([1171,1194] : List ℕ).all (Tally.row list52n240 52 240 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 240. -/
theorem verify52n240 : covers 3 4 (decode 52) (decode 240) slate := by
  apply Tally.checked list52n240 permitted listed52n240
    mem_low3y52 mem_high34n240
  change (
      [55,122] ++
      [203,241] ++
      [348,361] ++
      [409,419] ++
      [484,570] ++
      [602,613] ++
      [618,626] ++
      [661,678] ++
      [962,1123] ++
      [1171,1194]).all (Tally.row list52n240 52 240 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n240part0,
    verify52n240part1,
    verify52n240part2,
    verify52n240part3,
    verify52n240part4,
    verify52n240part5,
    verify52n240part6,
    verify52n240part7,
    verify52n240part8,
    verify52n240part9]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

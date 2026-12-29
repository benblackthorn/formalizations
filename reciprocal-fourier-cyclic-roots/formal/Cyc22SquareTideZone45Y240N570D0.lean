module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list240n570 : List (ℕ × ℕ) :=
  [(1543,190), (1543,221), (1543,235), (1543,347), (1543,407), (1543,504), (79,571),
   (91,571), (107,571), (151,571), (203,571), (302,571), (331,571), (409,571), (410,571),
   (412,571), (440,571), (587,571), (604,571), (653,571), (818,571), (962,571),
   (1099,571), (1543,571), (1550,571), (1558,571), (1574,571), (1543,756), (1543,966)]

private theorem listed240n570 : ∀ q ∈ list240n570, (240, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list240n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))

private theorem verify240n570part0 :
    ([190,221] : List ℕ).all (Tally.row list240n570 240 570 low4y240) = true := by
  decide +kernel

private theorem verify240n570part1 :
    ([235,347] : List ℕ).all (Tally.row list240n570 240 570 low4y240) = true := by
  decide +kernel

private theorem verify240n570part2 :
    ([407,504] : List ℕ).all (Tally.row list240n570 240 570 low4y240) = true := by
  decide +kernel

private theorem verify240n570part3 :
    ([571,756] : List ℕ).all (Tally.row list240n570 240 570 low4y240) = true := by
  decide +kernel

private theorem verify240n570part4 :
    ([966] : List ℕ).all (Tally.row list240n570 240 570 low4y240) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 240 and 570. -/
theorem verify240n570 : covers 4 5 (decode 240) (decode 570) slate := by
  apply Tally.checked list240n570 permitted listed240n570
    mem_low4y240 mem_high45n570
  change (
      [190,221] ++
      [235,347] ++
      [407,504] ++
      [571,756] ++
      [966]).all (Tally.row list240n570 240 570 low4y240) = true
  simp only [List.all_append, Bool.and_true,
    verify240n570part0,
    verify240n570part1,
    verify240n570part2,
    verify240n570part3,
    verify240n570part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

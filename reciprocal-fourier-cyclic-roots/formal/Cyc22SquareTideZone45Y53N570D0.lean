module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list53n570 : List (ℕ × ℕ) :=
  [(110,571), (151,571), (233,571), (341,571), (398,571), (451,571), (541,571),
   (570,571), (651,571), (722,571), (841,571), (842,571), (844,571), (856,571),
   (872,571), (932,571), (968,571), (1099,571), (1221,571), (1222,571), (1228,571),
   (1236,571), (1252,571), (1293,571), (1299,571), (1302,571), (1306,571), (1330,571),
   (1362,571), (1426,571), (1476,571), (1571,571), (1617,571), (1704,571), (1732,571),
   (1810,571), (1864,571), (1921,571)]

private theorem listed53n570 : ∀ q ∈ list53n570, (53, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list53n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))))

private theorem verify53n570part0 :
    ([190] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part1 :
    ([221] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part2 :
    ([235] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part3 :
    ([347] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part4 :
    ([407] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part5 :
    ([504] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part6 :
    ([571] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part7 :
    ([756] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

private theorem verify53n570part8 :
    ([966] : List ℕ).all (Tally.row list53n570 53 570 low4y53) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 53 and 570. -/
theorem verify53n570 : covers 4 5 (decode 53) (decode 570) slate := by
  apply Tally.checked list53n570 permitted listed53n570
    mem_low4y53 mem_high45n570
  change (
      [190] ++
      [221] ++
      [235] ++
      [347] ++
      [407] ++
      [504] ++
      [571] ++
      [756] ++
      [966]).all (Tally.row list53n570 53 570 low4y53) = true
  simp only [List.all_append, Bool.and_true,
    verify53n570part0,
    verify53n570part1,
    verify53n570part2,
    verify53n570part3,
    verify53n570part4,
    verify53n570part5,
    verify53n570part6,
    verify53n570part7,
    verify53n570part8]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

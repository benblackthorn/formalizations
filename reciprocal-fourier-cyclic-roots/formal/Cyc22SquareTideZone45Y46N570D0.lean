module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list46n570 : List (ℕ × ℕ) :=
  [(117,571), (118,571), (124,571), (151,571), (233,571), (244,571), (301,571),
   (307,571), (345,571), (372,571), (466,571), (628,571), (684,571), (728,571),
   (796,571), (838,571), (899,571), (901,571), (905,571), (913,571), (929,571),
   (961,571), (1101,571), (1140,571), (1177,571), (1301,571), (1336,571), (1377,571),
   (1418,571), (1444,571), (1555,571), (1558,571), (1562,571), (1573,571), (1586,571),
   (1618,571), (1682,571), (1810,571), (1864,571), (1921,571)]

private theorem listed46n570 : ∀ q ∈ list46n570, (46, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list46n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))

private theorem verify46n570part0 :
    ([190] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part1 :
    ([221] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part2 :
    ([235] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part3 :
    ([347] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part4 :
    ([407] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part5 :
    ([504] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part6 :
    ([571] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part7 :
    ([756] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

private theorem verify46n570part8 :
    ([966] : List ℕ).all (Tally.row list46n570 46 570 low4y46) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 46 and 570. -/
theorem verify46n570 : covers 4 5 (decode 46) (decode 570) slate := by
  apply Tally.checked list46n570 permitted listed46n570
    mem_low4y46 mem_high45n570
  change (
      [190] ++
      [221] ++
      [235] ++
      [347] ++
      [407] ++
      [504] ++
      [571] ++
      [756] ++
      [966]).all (Tally.row list46n570 46 570 low4y46) = true
  simp only [List.all_append, Bool.and_true,
    verify46n570part0,
    verify46n570part1,
    verify46n570part2,
    verify46n570part3,
    verify46n570part4,
    verify46n570part5,
    verify46n570part6,
    verify46n570part7,
    verify46n570part8]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

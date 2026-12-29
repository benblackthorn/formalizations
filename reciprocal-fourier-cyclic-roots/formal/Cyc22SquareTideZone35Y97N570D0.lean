module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list97n570 : List (ℕ × ℕ) :=
  [(23,571), (43,571), (46,571), (58,571), (106,571), (135,571), (147,571), (149,571),
   (150,571), (153,571), (170,571), (177,571), (270,571), (281,571), (294,571),
   (298,571), (300,571), (338,571), (408,571), (452,571), (538,571), (554,571),
   (562,571), (652,571), (1066,571), (1106,571), (1162,571), (1542,571), (652,574),
   (1542,574)]

private theorem listed97n570 : ∀ q ∈ list97n570, (97, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list97n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))

private theorem verify97n570part0 :
    ([63,123,187,315] : List ℕ).all (Tally.row list97n570 97 570 low3y97) = true := by
  decide +kernel

private theorem verify97n570part1 :
    ([559,571,574] : List ℕ).all (Tally.row list97n570 97 570 low3y97) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 97 and 570. -/
theorem verify97n570 : covers 3 5 (decode 97) (decode 570) slate := by
  apply Tally.checked list97n570 permitted listed97n570
    mem_low3y97 mem_high35n570
  change (
      [63,123,187,315] ++
      [559,571,574]).all (Tally.row list97n570 97 570 low3y97) = true
  simp only [List.all_append, Bool.and_true,
    verify97n570part0,
    verify97n570part1]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

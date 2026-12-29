module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list360n570 : List (ℕ × ℕ) :=
  [(661,504), (1171,504), (109,571), (151,571), (155,571), (157,571), (158,571),
   (179,571), (181,571), (182,571), (185,571), (186,571), (188,571), (211,571),
   (213,571), (214,571), (217,571), (218,571), (220,571), (241,571), (242,571),
   (244,571), (248,571), (302,571), (331,571), (403,571), (405,571), (406,571),
   (409,571), (410,571), (412,571), (434,571), (436,571), (440,571), (466,571),
   (468,571), (583,571), (618,571), (659,571), (661,571), (662,571), (666,571),
   (668,571), (690,571), (692,571), (722,571), (914,571), (1039,571), (1171,571),
   (1174,571), (1178,571), (1202,571), (661,756), (1171,756)]

private theorem listed360n570 : ∀ q ∈ list360n570, (360, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list360n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))

private theorem verify360n570part0 :
    ([190,221] : List ℕ).all (Tally.row list360n570 360 570 low4y360) = true := by
  decide +kernel

private theorem verify360n570part1 :
    ([235,347] : List ℕ).all (Tally.row list360n570 360 570 low4y360) = true := by
  decide +kernel

private theorem verify360n570part2 :
    ([407,504] : List ℕ).all (Tally.row list360n570 360 570 low4y360) = true := by
  decide +kernel

private theorem verify360n570part3 :
    ([571,756] : List ℕ).all (Tally.row list360n570 360 570 low4y360) = true := by
  decide +kernel

private theorem verify360n570part4 :
    ([966] : List ℕ).all (Tally.row list360n570 360 570 low4y360) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 360 and 570. -/
theorem verify360n570 : covers 4 5 (decode 360) (decode 570) slate := by
  apply Tally.checked list360n570 permitted listed360n570
    mem_low4y360 mem_high45n570
  change (
      [190,221] ++
      [235,347] ++
      [407,504] ++
      [571,756] ++
      [966]).all (Tally.row list360n570 360 570 low4y360) = true
  simp only [List.all_append, Bool.and_true,
    verify360n570part0,
    verify360n570part1,
    verify360n570part2,
    verify360n570part3,
    verify360n570part4]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

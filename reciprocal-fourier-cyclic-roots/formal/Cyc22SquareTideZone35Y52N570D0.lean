module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh35

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private def list52n570 : List (ℕ × ℕ) :=
  [(904,571), (912,571), (928,571), (960,571), (1035,571), (1091,571), (1097,571),
   (1098,571), (1100,571), (1112,571), (1128,571), (1164,571), (1186,571), (1220,571),
   (1224,571), (1298,571), (1352,571), (1409,571), (1554,571), (1608,571), (1665,571),
   (1793,571), (1794,571), (1796,571), (1800,571), (1808,571), (1824,571), (1856,571),
   (1920,571), (90,574), (771,574), (840,574), (1186,574), (840,63), (840,123),
   (840,187), (840,315), (840,559), (1192,559), (23,571), (46,571), (75,571), (77,571),
   (78,571), (89,571), (90,571), (92,571), (102,571), (105,571), (106,571), (108,571),
   (120,571), (135,571), (147,571), (149,571), (150,571), (169,571), (201,571),
   (202,571), (204,571), (216,571), (225,571), (232,571), (329,571), (330,571),
   (332,571), (344,571), (360,571), (420,571), (456,571), (585,571), (586,571),
   (588,571), (600,571), (616,571), (676,571), (712,571), (771,571), (773,571),
   (774,571), (777,571), (778,571), (780,571), (785,571), (786,571), (788,571),
   (792,571), (801,571), (802,571), (804,571), (808,571), (816,571), (833,571),
   (834,571), (836,571), (840,571), (848,571), (864,571), (897,571), (898,571),
   (900,571)]

private theorem listed52n570 : ∀ q ∈ list52n570, (52, q.1, 570, q.2) ∈ slate := by
  intro q mem
  simp only [list52n570, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))

private theorem verify52n570part0 :
    ([63,123] : List ℕ).all (Tally.row list52n570 52 570 low3y52) = true := by
  decide +kernel

private theorem verify52n570part1 :
    ([187,315] : List ℕ).all (Tally.row list52n570 52 570 low3y52) = true := by
  decide +kernel

private theorem verify52n570part2 :
    ([559,571] : List ℕ).all (Tally.row list52n570 52 570 low3y52) = true := by
  decide +kernel

private theorem verify52n570part3 :
    ([574] : List ℕ).all (Tally.row list52n570 52 570 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 570. -/
theorem verify52n570 : covers 3 5 (decode 52) (decode 570) slate := by
  apply Tally.checked list52n570 permitted listed52n570
    mem_low3y52 mem_high35n570
  change (
      [63,123] ++
      [187,315] ++
      [559,571] ++
      [574]).all (Tally.row list52n570 52 570 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n570part0,
    verify52n570part1,
    verify52n570part2,
    verify52n570part3]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

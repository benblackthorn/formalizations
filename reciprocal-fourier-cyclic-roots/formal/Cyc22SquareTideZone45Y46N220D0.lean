module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list46n220 : List (ℕ × ℕ) :=
  [(707,1103), (709,1103), (713,1103), (721,1103), (737,1103), (880,1103), (961,1103),
   (1349,1103), (1729,1103)]

private theorem listed46n220 : ∀ q ∈ list46n220, (46, q.1, 220, q.2) ∈ slate := by
  intro q mem
  simp only [list46n220, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))

private theorem verify46n220part0 :
    ([190] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part1 :
    ([221] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part2 :
    ([235] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part3 :
    ([317] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part4 :
    ([347] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part5 :
    ([359] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part6 :
    ([407] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part7 :
    ([504] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part8 :
    ([571] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part9 :
    ([599] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part10 :
    ([655] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part11 :
    ([756] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part12 :
    ([876] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part13 :
    ([882] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part14 :
    ([924] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part15 :
    ([938] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part16 :
    ([945] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part17 :
    ([966] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part18 :
    ([969] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part19 :
    ([1079] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part20 :
    ([1103] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part21 :
    ([1260] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part22 :
    ([1266] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part23 :
    ([1372] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part24 :
    ([1386] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part25 :
    ([1393] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part26 :
    ([1434] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part27 :
    ([1446] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part28 :
    ([1449] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part29 :
    ([1477] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part30 :
    ([1596] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part31 :
    ([1626] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part32 :
    ([1638] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part33 :
    ([1641] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part34 :
    ([1686] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part35 :
    ([1689] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part36 :
    ([1701] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part37 :
    ([1731] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part38 :
    ([1806] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part39 :
    ([1813] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

private theorem verify46n220part40 :
    ([2000] : List ℕ).all (Tally.row list46n220 46 220 low4y46) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 46 and 220. -/
theorem verify46n220 : covers 4 5 (decode 46) (decode 220) slate := by
  apply Tally.checked list46n220 permitted listed46n220
    mem_low4y46 mem_high45n220
  change (
      [190] ++
      [221] ++
      [235] ++
      [317] ++
      [347] ++
      [359] ++
      [407] ++
      [504] ++
      [571] ++
      [599] ++
      [655] ++
      [756] ++
      [876] ++
      [882] ++
      [924] ++
      [938] ++
      [945] ++
      [966] ++
      [969] ++
      [1079] ++
      [1103] ++
      [1260] ++
      [1266] ++
      [1372] ++
      [1386] ++
      [1393] ++
      [1434] ++
      [1446] ++
      [1449] ++
      [1477] ++
      [1596] ++
      [1626] ++
      [1638] ++
      [1641] ++
      [1686] ++
      [1689] ++
      [1701] ++
      [1731] ++
      [1806] ++
      [1813] ++
      [2000]).all (Tally.row list46n220 46 220 low4y46) = true
  simp only [List.all_append, Bool.and_true,
    verify46n220part0,
    verify46n220part1,
    verify46n220part2,
    verify46n220part3,
    verify46n220part4,
    verify46n220part5,
    verify46n220part6,
    verify46n220part7,
    verify46n220part8,
    verify46n220part9,
    verify46n220part10,
    verify46n220part11,
    verify46n220part12,
    verify46n220part13,
    verify46n220part14,
    verify46n220part15,
    verify46n220part16,
    verify46n220part17,
    verify46n220part18,
    verify46n220part19,
    verify46n220part20,
    verify46n220part21,
    verify46n220part22,
    verify46n220part23,
    verify46n220part24,
    verify46n220part25,
    verify46n220part26,
    verify46n220part27,
    verify46n220part28,
    verify46n220part29,
    verify46n220part30,
    verify46n220part31,
    verify46n220part32,
    verify46n220part33,
    verify46n220part34,
    verify46n220part35,
    verify46n220part36,
    verify46n220part37,
    verify46n220part38,
    verify46n220part39,
    verify46n220part40]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

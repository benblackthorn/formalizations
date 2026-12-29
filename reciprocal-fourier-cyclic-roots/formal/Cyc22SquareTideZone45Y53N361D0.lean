module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list53n361 : List (ℕ × ℕ) :=
  [(1640,504), (1812,756), (1826,876), (316,1266), (1078,1266), (1640,1386)]

private theorem listed53n361 : ∀ q ∈ list53n361, (53, q.1, 361, q.2) ∈ slate := by
  intro q mem
  simp only [list53n361, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))))

private theorem verify53n361part0 :
    ([190] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part1 :
    ([221] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part2 :
    ([235] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part3 :
    ([317] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part4 :
    ([347] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part5 :
    ([359] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part6 :
    ([407] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part7 :
    ([504] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part8 :
    ([571] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part9 :
    ([599] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part10 :
    ([655] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part11 :
    ([756] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part12 :
    ([876] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part13 :
    ([882] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part14 :
    ([924] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part15 :
    ([938] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part16 :
    ([966] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part17 :
    ([1079] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part18 :
    ([1103] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part19 :
    ([1266] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part20 :
    ([1386] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part21 :
    ([1434] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part22 :
    ([1446] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part23 :
    ([1638] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

private theorem verify53n361part24 :
    ([1806] : List ℕ).all (Tally.row list53n361 53 361 low4y53) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 53 and 361. -/
theorem verify53n361 : covers 4 5 (decode 53) (decode 361) slate := by
  apply Tally.checked list53n361 permitted listed53n361
    mem_low4y53 mem_high45n361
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
      [966] ++
      [1079] ++
      [1103] ++
      [1266] ++
      [1386] ++
      [1434] ++
      [1446] ++
      [1638] ++
      [1806]).all (Tally.row list53n361 53 361 low4y53) = true
  simp only [List.all_append, Bool.and_true,
    verify53n361part0,
    verify53n361part1,
    verify53n361part2,
    verify53n361part3,
    verify53n361part4,
    verify53n361part5,
    verify53n361part6,
    verify53n361part7,
    verify53n361part8,
    verify53n361part9,
    verify53n361part10,
    verify53n361part11,
    verify53n361part12,
    verify53n361part13,
    verify53n361part14,
    verify53n361part15,
    verify53n361part16,
    verify53n361part17,
    verify53n361part18,
    verify53n361part19,
    verify53n361part20,
    verify53n361part21,
    verify53n361part22,
    verify53n361part23,
    verify53n361part24]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

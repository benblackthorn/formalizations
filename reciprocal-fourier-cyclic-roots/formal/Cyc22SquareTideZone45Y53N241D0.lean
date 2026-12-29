module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private def list53n241 : List (ℕ × ℕ) :=
  [(1826,504), (316,924), (1078,924), (1812,1638)]

private theorem listed53n241 : ∀ q ∈ list53n241, (53, q.1, 241, q.2) ∈ slate := by
  intro q mem
  simp only [list53n241, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide)))))))

private theorem verify53n241part0 :
    ([190] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part1 :
    ([221] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part2 :
    ([235] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part3 :
    ([317] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part4 :
    ([347] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part5 :
    ([359] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part6 :
    ([407] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part7 :
    ([504] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part8 :
    ([571] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part9 :
    ([599] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part10 :
    ([655] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part11 :
    ([756] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part12 :
    ([876] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part13 :
    ([882] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part14 :
    ([924] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part15 :
    ([938] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part16 :
    ([966] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part17 :
    ([1079] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part18 :
    ([1103] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part19 :
    ([1266] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part20 :
    ([1386] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part21 :
    ([1434] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part22 :
    ([1446] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part23 :
    ([1638] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

private theorem verify53n241part24 :
    ([1686] : List ℕ).all (Tally.row list53n241 53 241 low4y53) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 53 and 241. -/
theorem verify53n241 : covers 4 5 (decode 53) (decode 241) slate := by
  apply Tally.checked list53n241 permitted listed53n241
    mem_low4y53 mem_high45n241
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
      [1686]).all (Tally.row list53n241 53 241 low4y53) = true
  simp only [List.all_append, Bool.and_true,
    verify53n241part0,
    verify53n241part1,
    verify53n241part2,
    verify53n241part3,
    verify53n241part4,
    verify53n241part5,
    verify53n241part6,
    verify53n241part7,
    verify53n241part8,
    verify53n241part9,
    verify53n241part10,
    verify53n241part11,
    verify53n241part12,
    verify53n241part13,
    verify53n241part14,
    verify53n241part15,
    verify53n241part16,
    verify53n241part17,
    verify53n241part18,
    verify53n241part19,
    verify53n241part20,
    verify53n241part21,
    verify53n241part22,
    verify53n241part23,
    verify53n241part24]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

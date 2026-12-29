module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh45

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

/-- The empty list of remaining mask pairs for leading masks 53 and 234. -/
@[expose] def list53n234 : List (ℕ × ℕ) :=
  []

private theorem listed53n234 : ∀ q ∈ list53n234, (53, q.1, 234, q.2) ∈ slate := by
  intro q mem
  simp [list53n234] at mem

private theorem verify53n234part0 :
    ([190] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part1 :
    ([221] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part2 :
    ([235] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part3 :
    ([317] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part4 :
    ([347] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part5 :
    ([359] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part6 :
    ([407] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part7 :
    ([504] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part8 :
    ([571] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part9 :
    ([599] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part10 :
    ([655] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part11 :
    ([756] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part12 :
    ([876] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part13 :
    ([882] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part14 :
    ([924] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part15 :
    ([938] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part16 :
    ([945] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part17 :
    ([966] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part18 :
    ([969] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part19 :
    ([1079] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part20 :
    ([1103] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part21 :
    ([1260] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part22 :
    ([1266] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part23 :
    ([1372] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part24 :
    ([1386] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part25 :
    ([1393] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part26 :
    ([1434] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part27 :
    ([1446] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part28 :
    ([1449] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part29 :
    ([1477] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part30 :
    ([1596] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part31 :
    ([1626] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part32 :
    ([1638] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part33 :
    ([1641] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part34 :
    ([1686] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part35 :
    ([1689] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part36 :
    ([1701] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part37 :
    ([1731] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part38 :
    ([1806] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part39 :
    ([1827] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

private theorem verify53n234part40 :
    ([2000] : List ℕ).all (Tally.row list53n234 53 234 low4y53) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 53 and 234. -/
theorem verify53n234 : covers 4 5 (decode 53) (decode 234) slate := by
  apply Tally.checked list53n234 permitted listed53n234
    mem_low4y53 mem_high45n234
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
      [1827] ++
      [2000]).all (Tally.row list53n234 53 234 low4y53) = true
  simp only [List.all_append, Bool.and_true,
    verify53n234part0,
    verify53n234part1,
    verify53n234part2,
    verify53n234part3,
    verify53n234part4,
    verify53n234part5,
    verify53n234part6,
    verify53n234part7,
    verify53n234part8,
    verify53n234part9,
    verify53n234part10,
    verify53n234part11,
    verify53n234part12,
    verify53n234part13,
    verify53n234part14,
    verify53n234part15,
    verify53n234part16,
    verify53n234part17,
    verify53n234part18,
    verify53n234part19,
    verify53n234part20,
    verify53n234part21,
    verify53n234part22,
    verify53n234part23,
    verify53n234part24,
    verify53n234part25,
    verify53n234part26,
    verify53n234part27,
    verify53n234part28,
    verify53n234part29,
    verify53n234part30,
    verify53n234part31,
    verify53n234part32,
    verify53n234part33,
    verify53n234part34,
    verify53n234part35,
    verify53n234part36,
    verify53n234part37,
    verify53n234part38,
    verify53n234part39,
    verify53n234part40]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideCheckList
public import Cyc22TideLow
public import Cyc22TideHigh34

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private def list52n360 : List (ℕ × ℕ) :=
  [(1186,302), (139,361), (450,1291), (46,241), (90,302), (771,302)]

private theorem listed52n360 : ∀ q ∈ list52n360, (52, q.1, 360, q.2) ∈ slate := by
  intro q mem
  simp only [list52n360, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [slate, Finset.mem_union]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide)))))

private theorem verify52n360part0 :
    ([61,230] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part1 :
    ([241,302] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part2 :
    ([307,342] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part3 :
    ([361,409] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part4 :
    ([458,570] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part5 :
    ([590,613] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part6 :
    ([781,866] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part7 :
    ([1114,1123] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

private theorem verify52n360part8 :
    ([1291] : List ℕ).all (Tally.row list52n360 52 360 low3y52) = true := by
  decide +kernel

/-- Exhaust the candidate pairs for the two fixed masks 52 and 360. -/
theorem verify52n360 : covers 3 4 (decode 52) (decode 360) slate := by
  apply Tally.checked list52n360 permitted listed52n360
    mem_low3y52 mem_high34n360
  change (
      [61,230] ++
      [241,302] ++
      [307,342] ++
      [361,409] ++
      [458,570] ++
      [590,613] ++
      [781,866] ++
      [1114,1123] ++
      [1291]).all (Tally.row list52n360 52 360 low3y52) = true
  simp only [List.all_append, Bool.and_true,
    verify52n360part0,
    verify52n360part1,
    verify52n360part2,
    verify52n360part3,
    verify52n360part4,
    verify52n360part5,
    verify52n360part6,
    verify52n360part7,
    verify52n360part8]

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

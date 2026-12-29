module

public import Cyc22SevenExact
import Cyc22SquareLossBudget
import Cyc22SquareSortedRank
import Cyc22PaleyEightNoSparePhysical
import Cyc22PaleyEightNoSpareSixSplit

/-!
# Remaining majority profiles outside the eight-by-ten deletion family
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- If row residues overlap, the remaining numerical restrictions force either
a balanced 4+4 row split or a 6+2 split, with different column majorities. -/
theorem overlap_cases (hc : (U,V) ∈ positiveSites q 8 9)
    (hn : (U,V) ∉ EightField.deleted) (ho : doubles U ≠ 0) :
    (majority U = 4 ∧ majority V = 6 ∧ doubles U = 1 ∧ doubles V ≤ 3) ∨
    (majority U = 6 ∧ majority V = 5 ∧
      ((doubles U = 1 ∧ doubles V = 0) ∨
       (doubles U = 2 ∧ (doubles V = 0 ∨ doubles V = 1)))) := by
  by_cases h6 : majority U = 6
  · exact .inr ⟨h6, EightField.NoSpare.six_split hc h6⟩
  left
  have h7 : majority U ≠ 7 := fun h => hn (seven_one_deleted hc h)
  have hr := EightField.nine_rank hc
  rw [positiveSites, Finset.mem_filter] at hc
  have hU : U.card = 8 := (mem_shape.mp hc.1).1
  have hV : V.card = 9 := (mem_shape.mp hc.1).2
  obtain ⟨h₁,h₂,h₃⟩ := positive_bounds (show U.card ≤ V.card by omega) hc.2.1 hc.2.2
  rw [hr] at h₁ h₂ h₃
  obtain ⟨hs, hu, _⟩ := split_numbers U
  obtain ⟨ht, hv, _⟩ := split_numbers V
  have cross : majority U > majority V ∨ bandMinority U > bandMinority V := by
    by_cases hb : majority V < majority U
    · exact .inl hb
    right
    by_contra hl
    rw [min_eq_left (le_of_not_gt hb), min_eq_left (le_of_not_gt hl)] at h₁
    omega
  clear h₁
  omega

/-- The exact narrowed domain needed for the cardinal split. These conditions are
necessary; there is no assertion that a profile count follows from them. -/
theorem remaining_profiles (h : (U,V) ∈ positiveSites q 8 9 \ EightField.deleted) :
    (majority U = 5 ∧ majority V = 7 ∧ doubles U = 0 ∧ doubles V = 2) ∨
    (majority U = 4 ∧ majority V = 6 ∧ doubles U = 1 ∧ doubles V ≤ 3) ∨
    (majority U = 4 ∧ doubles U = 0 ∧
      ((majority V = 7 ∧ doubles V = 2) ∨
       (majority V = 6 ∧ (doubles V = 2 ∨ doubles V = 3)))) ∨
    (majority U = 6 ∧ majority V = 5 ∧
      ((doubles U = 1 ∧ doubles V = 0) ∨
       (doubles U = 2 ∧ (doubles V = 0 ∨ doubles V = 1)))) := by
  obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp h
  by_cases ho : doubles U = 0
  · rcases EightField.NoSpare.disjoint_row_profiles hc ho with
      ⟨hu | hu, hv, hd⟩ | ⟨hu, hv, hd⟩
    · exact .inr (.inr (.inl ⟨hu, ho, .inl ⟨hv, hd⟩⟩))
    · exact .inl ⟨hu, hv, ho, hd⟩
    · exact .inr (.inr (.inl ⟨hu, ho, .inr ⟨hv, hd⟩⟩))
  rcases overlap_cases hc hn ho with hb | h6
  · exact .inr (.inl hb)
  · exact .inr (.inr (.inr h6))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end

module

public import Cyc22SevenSlices
import Cyc22PaleyEightNoSpareNoFive

/-!
# Three and only three remaining filters after the five-majority exclusion
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

/-- No deletion premise is needed to discard the five-majority slice. -/
theorem five_empty : fiveAll q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ h
  rw [fiveAll, Finset.mem_filter] at h
  exact EightField.NoSpare.no_five h.1 h.2

/-- The first summand includes every positive balanced pair with one repeated
row residue. The other two keep their own deletion tests. -/
theorem three_way :
    positiveSites q 8 9 \ EightField.deleted =
      balancedOne q ∪ balancedZero q ∪ sixLeft q := by
  rw [four_way, five_empty, Finset.empty_union]

/-- The disjointness is on the original ordered masks. -/
theorem three_disjoint :
    Disjoint (balancedOne q) (balancedZero q) ∧
    Disjoint (balancedOne q ∪ balancedZero q) (sixLeft q) := by
  have h := (four_disjoint q).2
  rw [five_empty, Finset.empty_union] at h
  exact h

/-- Counting identity with no input cardinality. -/
theorem three_card :
    (positiveSites q 8 9 \ EightField.deleted).card =
      (balancedOne q).card + (balancedZero q).card + (sixLeft q).card := by
  obtain ⟨ha, hb⟩ := three_disjoint q
  rw [three_way, Finset.card_union_of_disjoint hb, Finset.card_union_of_disjoint ha]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end

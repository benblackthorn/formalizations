module

public import Cyc22SevenRemainder
import Cyc22PaleyEightNoSpareCuts

/-!
# A disjoint reduction of the original eight-by-nine residual
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

/-- All positive five-majority masks: no deletion check in this slice. -/
@[expose] noncomputable def fiveAll : Finset Masks :=
  (positiveSites q 8 9).filter (fun p => majority p.1 = 5)

/-- All positive balanced masks with one repeated residue on the row side. -/
@[expose] noncomputable def balancedOne : Finset Masks :=
  (positiveSites q 8 9).filter (fun p => majority p.1 = 4 ∧ doubles p.1 = 1)

/-- The balanced disjoint rows still carry the nondeletion condition. -/
@[expose] noncomputable def balancedZero : Finset Masks :=
  (positiveSites q 8 9 \ EightField.deleted).filter
    (fun p => majority p.1 = 4 ∧ doubles p.1 = 0)

/-- The six-majority slice still carries the nondeletion condition. -/
@[expose] noncomputable def sixLeft : Finset Masks :=
  (positiveSites q 8 9 \ EightField.deleted).filter (fun p => majority p.1 = 6)

/-- Keep both incidences on the original pair, never a representative of its orbit.
The first two reverse inclusions are the only ones using the no-spare theorem. -/
theorem four_way :
    positiveSites q 8 9 \ EightField.deleted =
      fiveAll q ∪ balancedOne q ∪ balancedZero q ∪ sixLeft q := by
  apply Finset.ext
  rintro ⟨U,V⟩
  simp only [Finset.mem_union, fiveAll, balancedOne, balancedZero, sixLeft, Finset.mem_filter]
  constructor
  · intro h
    have hc := (Finset.mem_sdiff.mp h).1
    rcases remaining_profiles h with
      ⟨hu, _⟩ | ⟨hu, _, hd, _⟩ | ⟨hu, hd, _⟩ | ⟨hu, _⟩
    · exact .inl (.inl (.inl ⟨hc, hu⟩))
    · exact .inl (.inl (.inr ⟨hc, hu, hd⟩))
    · exact .inl (.inr ⟨h, hu, hd⟩)
    · exact .inr ⟨h, hu⟩
  rintro (((⟨hc, h⟩ | ⟨hc, h⟩) | ⟨hc, _⟩) | ⟨hc, _⟩)
  · exact (EightField.NoSpare.direct_profiles hc (.inl h)).1
  · exact (EightField.NoSpare.direct_profiles hc (.inr h)).1
  · exact hc
  · exact hc

/-- The stronger cumulative disjointness used for all three additions. -/
theorem four_disjoint :
    Disjoint (fiveAll q) (balancedOne q) ∧
    Disjoint (fiveAll q ∪ balancedOne q) (balancedZero q) ∧
    Disjoint (fiveAll q ∪ balancedOne q ∪ balancedZero q) (sixLeft q) := by
  simp only [Finset.disjoint_left, Finset.mem_union, fiveAll, balancedOne, balancedZero,
    sixLeft, Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · intro p h k
    exact (show (5 : ℕ) ≠ 4 by decide) (h.2.symm.trans k.2.1)
  · intro p h k
    rcases h with h | h
    · exact (show (5 : ℕ) ≠ 4 by decide) (h.2.symm.trans k.2.1)
    · exact (show (1 : ℕ) ≠ 0 by decide) (h.2.2.symm.trans k.2.2)
  · intro p h k
    rcases h with (h | h) | h
    · exact (show (5 : ℕ) ≠ 6 by decide) (h.2.symm.trans k.2)
    · exact (show (4 : ℕ) ≠ 6 by decide) (h.2.1.symm.trans k.2)
    · exact (show (4 : ℕ) ≠ 6 by decide) (h.2.1.symm.trans k.2)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end

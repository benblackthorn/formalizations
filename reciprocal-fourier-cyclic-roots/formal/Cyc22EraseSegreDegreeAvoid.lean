module

public import Cyc22EraseSegreDegreeWeights

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem admitted (live : ev t barrier ≠ 0) : Deletion.Admissible (weights t) := by
  apply Deletion.check_away origin (weights t) (balance t)
  intro J pos avoid
  rw [split_sum t J avoid]
  have proper : Marks.times J ≠ Finset.univ := by
    intro full
    apply avoid
    exact (Marks.time_mem J 0).mp (by rw [full]; exact Finset.mem_univ _)
  by_cases h : (Marks.times J).Nonempty
  · exact panel live h proper _
  have vac : Marks.times J = ∅ := by
    ext i
    simp only [Finset.notMem_empty,iff_false]
    exact fun hi => h ⟨i,hi⟩
  have nt : (Marks.tones J).Nonempty := by
    obtain ⟨s,hs⟩ := pos
    rcases s with i | j
    · exact False.elim (h ⟨i,(Marks.time_mem J i).mpr hs⟩)
    · exact ⟨j,(Marks.tone_mem J j).mpr hs⟩
  rw [vac,total,Finset.sum_empty,zero_add,Finset.sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr nt)))
    (neg_ne_zero.mpr one_ne_zero)

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end

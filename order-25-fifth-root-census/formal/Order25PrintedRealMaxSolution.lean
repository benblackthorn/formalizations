module

public import Order25PrintedRealMaxStatement
public import Order25PrintedProfileOrdinaryMax

/-! Verify the real maxima on the original profiles, including their zero-offset witnesses. -/

public section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open GapPair.Projected.General (letter)
open GapPair.Projected.FourierRigidity
  (printedProfile printedProfileMax hasPrintedProfile printed_profile_read
    printed_profile_real_max printed_profile_greatest)

/-- The zero-offset maximum over all phases and all ordinary representatives of a profile. -/
theorem printed_real_max_with_ordinary (i : Fin 10) :
    (∀ D : GapData.PhaseTable,
      GapData.defect ℝ (letter (printedProfile i) D) ≤ printedProfileMax i) ∧
    GapData.defect ℝ (letter (printedProfile i) 0) = printedProfileMax i ∧
    IsGreatest {d : ℕ | ∃ A : GapData.EMatrix,
      hasPrintedProfile i A ∧ GapData.defect ℝ A = d} (printedProfileMax i) :=
  ⟨(printed_profile_real_max i).1,(printed_profile_real_max i).2,
    printed_profile_greatest i⟩

/-- The same maximum using the physical ordered board formula. -/
theorem printedRealMaxima : printedRealMaxClaim := by
  intro i
  obtain ⟨upper,zero,largest⟩ := printed_real_max_with_ordinary i
  refine ⟨upper,zero,?_⟩
  change IsGreatest {d : ℕ | ∃ A : GapData.EMatrix,
    (∃ D : GapData.PhaseTable,
      GapData.ordinaryEquiv (letter (printedProfile i) D) A) ∧
    GapData.defect ℝ A = d} (printedProfileMax i)
  simpa only [printed_profile_read] using largest

/-- Zero-offset matrices in two labelled fibres. The value 64 in the first fibre rules out an
upper bound of 63. -/
theorem printedRealMax_zero_instances :
    GapData.defect ℝ (letter (printedProfile 1) 0) = 64 ∧
    GapData.defect ℝ (letter (printedProfile 7) 0) = 28 :=
  ⟨(printedRealMaxima (1 : Fin 10)).2.1,
    (printed_real_max_with_ordinary (7 : Fin 10)).2.1⟩

end LegendrePairs.Order25.FifthCensus.ProfileData

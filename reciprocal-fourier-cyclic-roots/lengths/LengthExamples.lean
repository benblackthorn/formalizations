module

public import LengthSolution
import RFT51ScalingWitness

/-! The loss calculation and the divisibility test refer to different counts. -/

public section
namespace CyclicLengths.T51

/-- The missing length equals the number of labelled boundary flats. -/
theorem exactLoss :
    Module.finrank ℂ Ring22 + BoundaryRoster.card = 495308262856 := by
  rw [schemeLengths.2.1.2, schemeLengths.2.2.2.1]

/-- Apply the divisibility calculation to an existing finite list. -/
theorem fullList :
    ∃ s : Finset (ZMod 14 → ℂ), ListsAll s ∧ 14 ∣ s.card ∧ s.card ≠ 8464307 := by
  obtain ⟨s, h, _⟩ := RF.CyclicRootRoles.T51.scaling_instance
  have result := distinctCount s h
  exact ⟨s, h, result.1, result.2.1⟩

end CyclicLengths.T51

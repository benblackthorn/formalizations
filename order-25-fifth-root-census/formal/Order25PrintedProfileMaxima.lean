module

import Order25ProfileMax00000
import Order25ProfileMax00001
import Order25ProfileMax00011
import Order25ProfileMax00012
import Order25ProfileMax00112
import Order25ProfileMax00121
import Order25ProfileMax00123
import Order25ProfileMax00124
import Order25ProfileMax01234
import Order25ProfileMax01254
public import Order25PrintedProfileCore

/-! Compute the maximum real defect for each profile. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter)

private theorem verified (p : Fin 10) : Verified p := by
  fin_cases p
  · exact verified_00000
  · exact verified_00001
  · exact verified_00011
  · exact verified_00012
  · exact verified_00112
  · exact verified_00121
  · exact verified_00123
  · exact verified_00124
  · exact verified_01234
  · exact verified_01254

/-- Printed profile maxima, attained at zero offset on the original board. -/
theorem printed_profile_real_max (p : Fin 10) :
    (∀ T : PhaseTable, GapData.defect ℝ (letter (printedProfile p) T) ≤ printedProfileMax p) ∧
    GapData.defect ℝ (letter (printedProfile p) 0) = printedProfileMax p :=
  printed_profile_real_max_of_certificate p (verified p)

/-- The constant profile is the literal zero word, not a sparse-row subset. -/
theorem original00000_max :
    (∀ T : PhaseTable, GapData.defect ℝ (letter (printedProfile 0) T) ≤ 96) ∧
    GapData.defect ℝ (letter (printedProfile 0) 0) = 96 := by
  change (∀ T : PhaseTable,
      GapData.defect ℝ (letter (printedProfile 0) T) ≤ printedProfileMax 0) ∧
    GapData.defect ℝ (letter (printedProfile 0) 0) = printedProfileMax 0
  exact printed_profile_real_max 0

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end

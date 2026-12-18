module

public import ConductorDescent.Applications.DigitDescend
public import ConductorDescent.Applications.DigitOffered
import ConductorDescent.Applications.DigitWindow1
import ConductorDescent.Applications.DigitWindow2
import ConductorDescent.Applications.DigitWindow3
import ConductorDescent.Applications.DigitWindow4
import ConductorDescent.Applications.DigitWindow5

/-!
# All six exceptional arrays have only the zero point

Concatenate adjacent checks and verify coverage by the
number of normalized lines. The mixed orientations at
mask 324 use two nested splits.
-/

public section

namespace ConductorDescent.DigitCheck

theorem none_175 : NoPoint 2 15 (offered 0 2 15) := by
  have h := tails_175_0
    |>.append tails_175_30000
    |>.append tails_175_60000
    |>.append tails_175_90000
    |>.append tails_175_120000
    |>.append tails_175_150000
    |>.append tails_175_180000
    |>.append tails_175_210000
    |>.append tails_175_240000
    |>.append tails_175_270000
    |>.append tails_175_300000
    |>.append tails_175_330000
    |>.append tails_175_360000
    |>.append tails_175_390000
    |>.append tails_175_420000
    |>.append tails_175_450000
    |>.append tails_175_453000
    |>.append tails_175_454000
  exact h.no_point (by decide) (by decide +kernel)

theorem none_324_outer : NoPoint 2 14 (offered 1 2 14) := by
  have h := tails_324_outer_0
    |>.append tails_324_outer_2500
    |>.append tails_324_outer_34500
    |>.append tails_324_outer_66500
  exact h.no_point (by decide) (by decide +kernel)

theorem none_324_lower : NoPoint 4 12 (offered 2 4 19) := by
  have h := tails_324_lower_0
    |>.append tails_324_lower_16384
    |>.append tails_324_lower_32768
    |>.append tails_324_lower_49152
    |>.append tails_324_lower_65536
    |>.append tails_324_lower_81920
  exact h.no_point (by decide) (by decide +kernel)

theorem none_324_mixed : NoPoint 4 19 (offered 2 4 19) := by
  have h := tails_324_mixed_0
    |>.append tails_324_mixed_4000
    |>.append tails_324_mixed_8000
    |>.append tails_324_mixed_12000
    |>.append tails_324_mixed_16000
  exact h.no_point_of_lower (by decide) none_324_lower

theorem none_324_inner : NoPoint 2 12 (offered 3 2 12) := by
  have h := tails_324_inner_0
    |>.append tails_324_inner_32768
    |>.append tails_324_inner_65536
  exact h.no_point (by decide) (by decide +kernel)

theorem none_325 : NoPoint 2 14 (offered 4 2 14) := by
  have h := tails_325_0
    |>.append tails_325_25000
    |>.append tails_325_50000
    |>.append tails_325_75000
  exact h.no_point (by decide) (by decide +kernel)

theorem none_326 : NoPoint 2 14 (offered 5 2 14) := by
  have h := tails_326_0
    |>.append tails_326_25000
    |>.append tails_326_50000
    |>.append tails_326_75000
  exact h.no_point (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck

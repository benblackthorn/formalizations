module

public import ConductorDescent.Applications.DigitSolved
import ConductorDescent.Applications.DigitSpecialOrdinary
import ConductorDescent.Applications.DigitSpecial325
import ConductorDescent.Applications.DigitSpecial326
import ConductorDescent.Applications.DigitNoPoints
import ConductorDescent.Applications.DigitSpecialForms1
import ConductorDescent.Applications.DigitSpecialForms2

/-!
# All codes at the four exceptional masks

Use the checked coefficient arrays for the exceptional splittings
and direct verifications for the other codes. Concatenating the
intervals accounts for all eight codes at each mask.
-/

public section

namespace ConductorDescent.DigitCheck

private theorem middle_324 : Solved 2593 6 := by
  have hb := both_of_supplied (by decide) agrees_324_inner none_324_inner
  intro i hi hu
  by_cases he : 2595 ≤ i ∧ i < 2597
  · exact hb.inner i he.1 he.2
  obtain ⟨p, hp, hcode⟩ : ∃ p < (mixed 324).width, (mixed 324).code p = i % 8 := by
    refine ⟨if i < 2595 then i - 2593 else i - 2595, ?_⟩
    simp only [mixed]
    split <;> split <;> omega
  rw [show i / 8 = 324 by omega, ← hcode]
  exact collapse_of_supplied19 hp (by change 324 < 327; decide) agrees_324_mixed
    (none_324_mixed p hp)

theorem mask_175 : Solved 1400 8 :=
  (both_of_supplied (by decide) agrees_175 none_175).interval solved_1401

theorem mask_324 : Solved 2592 8 :=
  (both_of_supplied (by decide) agrees_324_outer none_324_outer).interval middle_324

theorem mask_325 : Solved 2600 8 := by
  have h := both_of_supplied (by decide) agrees_325 none_325
  exact fixed_325_outer.interval ((solved_2601.append h.inner).append solved_2605)

theorem mask_326 : Solved 2608 8 :=
  (both_of_supplied (by decide) agrees_326 none_326).interval
    ((solved_2609.append solved_2611).append solved_2613)

theorem last_three : Solved 2592 24 := (mask_324.append mask_325).append mask_326

end ConductorDescent.DigitCheck

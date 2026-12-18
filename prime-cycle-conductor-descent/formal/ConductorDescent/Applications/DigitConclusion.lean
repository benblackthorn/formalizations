module

public import ConductorDescent.Applications.DigitSolved
public import ConductorDescent.Applications.DigitMembership
import ConductorDescent.Applications.DigitTo704
import ConductorDescent.Applications.DigitTo1400
import ConductorDescent.Applications.DigitExceptional
import ConductorDescent.Applications.DigitTo2016
import ConductorDescent.Applications.DigitTo2592

/-!
# Collapse of all 2,616 digit systems
-/

public section

namespace ConductorDescent.DigitCheck

open Motion OddCatalog

theorem all_solved : Solved 0 2616 :=
  through_704
    |>.append through_1400
    |>.append mask_175
    |>.append through_2016
    |>.append through_2592
    |>.append last_three

theorem all_systems (n : ℕ) (hn : n < 327) (c : ℕ) (hc : c < 8) : Collapse n c :=
  all_solved.system hc (Nat.zero_le _) (by omega)

end ConductorDescent.DigitCheck

module

public import ConductorDescent.Applications.FourCircuit

/-!
# A multiplier and a separating site for each record

Check the fourth of 4 windows.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

theorem range4 : irregular 95940 = 0 ∧ witnesses 95940 = DigitCheck.mask span :=
  ⟨by decide +kernel, by decide +kernel⟩

end ConductorDescent.FourBlocks

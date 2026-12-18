module

public import ConductorDescent.Applications.FourCircuit

/-!
# A multiplier and a separating site for each record

Check the third of 4 windows.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

theorem range3 : irregular 63960 = 0 ∧ witnesses 63960 = DigitCheck.mask span :=
  ⟨by decide +kernel, by decide +kernel⟩

end ConductorDescent.FourBlocks

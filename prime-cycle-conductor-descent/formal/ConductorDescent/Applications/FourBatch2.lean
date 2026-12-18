module

public import ConductorDescent.Applications.FourCircuit

/-!
# A multiplier and a separating site for each record

Check the second of 4 windows.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

theorem range2 : irregular 31980 = 0 ∧ witnesses 31980 = DigitCheck.mask span :=
  ⟨by decide +kernel, by decide +kernel⟩

end ConductorDescent.FourBlocks

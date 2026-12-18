module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the final size-nine windows
-/

public section

namespace ConductorDescent.Triples

theorem final_windows : bound 12471 10 8 9 + bound 12481 73 10 9 = 18396 :=
  by decide +kernel

end ConductorDescent.Triples

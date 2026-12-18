module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 8375
-/

public section

namespace ConductorDescent.Triples

theorem count_8375 : series 8375 2 = 20 := by decide +kernel

end ConductorDescent.Triples

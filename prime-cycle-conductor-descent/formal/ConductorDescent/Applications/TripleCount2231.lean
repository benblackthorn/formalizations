module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 2231
-/

public section

namespace ConductorDescent.Triples

theorem count_2231 : series 2231 2 = 14 := by decide +kernel

end ConductorDescent.Triples

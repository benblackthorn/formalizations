module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 9399
-/

public section

namespace ConductorDescent.Triples

theorem count_9399 : series 9399 2 = 24 := by decide +kernel

end ConductorDescent.Triples

module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 10423
-/

public section

namespace ConductorDescent.Triples

theorem count_10423 : series 10423 2 = 16 := by decide +kernel

end ConductorDescent.Triples

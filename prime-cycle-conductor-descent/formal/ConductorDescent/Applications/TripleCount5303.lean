module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 5303
-/

public section

namespace ConductorDescent.Triples

theorem count_5303 : series 5303 2 = 36 := by decide +kernel

end ConductorDescent.Triples

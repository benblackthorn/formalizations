module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 183
-/

public section

namespace ConductorDescent.Triples

theorem count_183 : series 183 2 = 96 := by decide +kernel

end ConductorDescent.Triples

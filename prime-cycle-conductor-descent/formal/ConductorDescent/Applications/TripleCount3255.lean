module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 3255
-/

public section

namespace ConductorDescent.Triples

theorem count_3255 : series 3255 2 = 30 := by decide +kernel

end ConductorDescent.Triples

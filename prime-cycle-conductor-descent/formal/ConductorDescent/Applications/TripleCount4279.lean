module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows starting at 4279
-/

public section

namespace ConductorDescent.Triples

theorem count_4279 : series 4279 2 = 26 := by decide +kernel

end ConductorDescent.Triples

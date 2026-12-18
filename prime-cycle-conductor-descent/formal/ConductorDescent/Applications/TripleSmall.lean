module

public import ConductorDescent.Applications.TripleTrials

/-!
# Check the windows of sizes four and five
-/

public section

namespace ConductorDescent.Triples

theorem small_windows : bound 0 26 11 4 + bound 26 7 13 4 +
    bound 33 128 10 5 + bound 161 15 10 5 + bound 176 7 12 5 = 23850 :=
  by decide +kernel

end ConductorDescent.Triples

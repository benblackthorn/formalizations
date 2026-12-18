module

public import ConductorDescent.SmallNorm.TernaryInitialGate
public import ConductorDescent.SmallNorm.TernaryQuadraticGate
public import ConductorDescent.SmallNorm.TernaryFinalGate
public import ConductorDescent.SmallNorm.TernaryCatalogue

/-!
# Three comparisons and a final list of readings
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Three invariant comparisons followed by a check against the retained catalogue. -/
@[expose]
def screen : Screen := ⟨initialGate, quadraticGate, finalGate, Item.retained⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary

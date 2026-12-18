module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Multiset.MapFold

/-!
# Multiplicity after taking powers
-/

public section

namespace ConductorDescent.Interval

/-- Multiplicity of a specified power, counting equal entries separately. -/
@[expose]
noncomputable def powerCount (q : ℕ) (a : ℂ) (X : Multiset ℂ) : ℕ :=
  (X.map (· ^ q)).count a

end ConductorDescent.Interval

module

public import ConductorDescent.Statements.Primary
public import ConductorDescent.Statements.ShortSums

/-!
# The larger range for projection to a prime power

The size inequality is signed. It also applies when the completed length is
smaller than the least prime. A pair forces the opposite weak inequality.
-/

public section

namespace ConductorDescent

universe u

/-- The bound on completed length for descent to a prime power. -/
@[expose]
def InPrimaryRange (p H : ℕ) : Prop :=
  2 * (H : ℤ) * ((H : ℤ) - p) < (p : ℤ) ^ 3

end ConductorDescent

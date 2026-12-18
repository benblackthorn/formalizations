module

public import ConductorDescent.Applications.LengthCycles
public import ConductorDescent.Statements.Cycles

/-!
# Corrected lags using only triangles and pentagons
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- A lag where only the short lengths are used. -/
@[expose]
def ShortLag (k : ℕ) (A B : G → ℂ) (t : G) : Prop :=
  LengthCycles k (fun q => q = 3 ∨ q = 5) (rowBag (correctedList A B t))

end ConductorDescent.SmallNorm.Time.Ten

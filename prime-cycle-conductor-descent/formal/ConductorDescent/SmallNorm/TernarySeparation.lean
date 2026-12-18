module

public import ConductorDescent.SmallNorm.SeptLag
/-!
# Separation by cosets of the 105th roots
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- At every nonidentity lag the corrected list sums to zero on each coset of the 105th roots. -/
@[expose]
def Separated (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → ∀ z : ℂ, ((rowBag (correctedList A B t)).filter
    (fun x => x ^ 105 = z)).sum = 0

end ConductorDescent.SmallNorm.Time.Eleven.Ternary

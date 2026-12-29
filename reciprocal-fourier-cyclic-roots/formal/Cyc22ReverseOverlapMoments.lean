module

public import Cyc22ReverseOverlapSupply

/-! The exact finite-field coefficients forced on the three short addresses. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- The j-th weighted moment on the short-only rows Y for the three actual row holes H. -/
@[expose] def moment (H Y : Keys) (j : ℕ) : F :=
  ∑ x ∈ Y, x ^ j * ∏ z ∈ H, (x - z)

/-- The order-four coefficient; the unknown w is not divided by the third moment. -/
@[expose] def fourth (H Y : Keys) (p w t : F) : F :=
  moment H Y 4 * t ^ 4 / 24 +
    ((-p / 20) * moment H Y 4 + (p * (∑ z ∈ H, z) / 30) * moment H Y 3) * t ^ 2 / 2 + w * t

/-- Equalities on the same three short frequencies. No upper bound or count is assumed. -/
structure Forcing (H Y D : Keys) (p : F) : Prop where
  first : moment H Y 1 = 0
  second : moment H Y 2 = 0
  cubic : ∀ t ∈ D, ∀ v ∈ D,
    moment H Y 3 * (t ^ 3 / 6 + (-p / 20) * t) =
    moment H Y 3 * (v ^ 3 / 6 + (-p / 20) * v)
  quartic : ∃ w : F, ∀ t ∈ D, ∀ v ∈ D, fourth H Y p w t = fourth H Y p w v

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

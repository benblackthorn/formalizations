module

public import Cyc22IntegralTraces

/-! Three-root recurrence with the zero mode removed at its exact index. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {g : Digits} {E J : F}

theorem g22 (h : SmallLaw g 0 E J) :
    6 * g 2 2 = -E * (1 * g 0 0) := by
  have e := h 0 2 (by decide) (by decide)
  change fac 3 * g 2 2 = 0 * (fac 2 * g 1 1) - E * (fac 1 * g 0 0) + J * 0 at e
  rw [show fac 3 = 6 by decide,
    show fac 2 = 2 by decide,
    show fac 1 = 1 by decide] at e
  linear_combination e

theorem g23 (h : SmallLaw g 0 E J) :
    24 * g 2 3 = -E * (2 * g 0 1) := by
  have e := h 1 2 (by decide) (by decide)
  change fac 4 * g 2 3 = 0 * (fac 3 * g 1 2) - E * (fac 2 * g 0 1) + J * 0 at e
  rw [show fac 4 = 24 by decide,
    show fac 3 = 6 by decide,
    show fac 2 = 2 by decide] at e
  linear_combination e

theorem g32 (h : SmallLaw g 0 E J) :
    6 * g 3 2 = -E * (1 * g 1 0) := by
  have e := h 0 3 (by decide) (by decide)
  change fac 3 * g 3 2 = 0 * (fac 2 * g 2 1) - E * (fac 1 * g 1 0) + J * 0 at e
  rw [show fac 3 = 6 by decide,
    show fac 2 = 2 by decide,
    show fac 1 = 1 by decide] at e
  linear_combination e

theorem g34 (h : SmallLaw g 0 E J) :
    120 * g 3 4 = -E * (6 * g 1 2) + J * (2 * g 0 1) := by
  have e := h 2 3 (by decide) (by decide)
  change fac 5 * g 3 4 = 0 * (fac 4 * g 2 3) - E * (fac 3 * g 1 2) + J * (fac 2 * g 0 1) at e
  rw [show fac 5 = 120 by decide,
    show fac 4 = 24 by decide,
    show fac 3 = 6 by decide,
    show fac 2 = 2 by decide] at e
  linear_combination e

theorem g43 (h : SmallLaw g 0 E J) :
    24 * g 4 3 = -E * (2 * g 2 1) + J * (1 * g 1 0) := by
  have e := h 1 4 (by decide) (by decide)
  change fac 4 * g 4 3 = 0 * (fac 3 * g 3 2) - E * (fac 2 * g 2 1) + J * (fac 1 * g 1 0) at e
  rw [show fac 4 = 24 by decide,
    show fac 3 = 6 by decide,
    show fac 2 = 2 by decide,
    show fac 1 = 1 by decide] at e
  linear_combination e

theorem g45 (h : SmallLaw g 0 E J) :
    720 * g 4 5 = -E * (24 * g 2 3) + J * (6 * g 1 2) := by
  have e := h 3 4 (by decide) (by decide)
  change fac 6 * g 4 5 = 0 * (fac 5 * g 3 4) - E * (fac 4 * g 2 3) + J * (fac 3 * g 1 2) at e
  rw [show fac 6 = 720 by decide,
    show fac 5 = 120 by decide,
    show fac 4 = 24 by decide,
    show fac 3 = 6 by decide] at e
  linear_combination e

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

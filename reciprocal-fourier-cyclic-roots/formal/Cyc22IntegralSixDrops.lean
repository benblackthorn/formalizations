module

public import Cyc22IntegralTraces

/-! Six-root recurrence at precisely the six comparison indices. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {f : Digits} {u v w A B : F}

theorem f25 (h : LargeLaw f 0 u v w A B) :
    720 * f 2 5 = -u * (24 * f 0 3) := by
  have e := h 0 2 (by decide) (by decide)
  change fac 6 * f 2 5 = 0 * (fac 5 * f 1 4) - u * (fac 4 * f 0 3) +
    v * 0 - w * 0 +
    A * 0 - B * 0 at e
  rw [show fac 6 = 720 by decide,
    show fac 5 = 120 by decide,
    show fac 4 = 24 by decide] at e
  linear_combination e

theorem f26 (h : LargeLaw f 0 u v w A B) :
    5040 * f 2 6 = -u * (120 * f 0 4) := by
  have e := h 1 2 (by decide) (by decide)
  change fac 7 * f 2 6 = 0 * (fac 6 * f 1 5) - u * (fac 5 * f 0 4) +
    v * 0 - w * 0 +
    A * 0 - B * 0 at e
  rw [show fac 7 = 5040 by decide,
    show fac 6 = 720 by decide,
    show fac 5 = 120 by decide] at e
  linear_combination e

theorem f35 (h : LargeLaw f 0 u v w A B) :
    720 * f 3 5 = -u * (24 * f 1 3) + v * (6 * f 0 2) := by
  have e := h 0 3 (by decide) (by decide)
  change fac 6 * f 3 5 = 0 * (fac 5 * f 2 4) - u * (fac 4 * f 1 3) +
    v * (fac 3 * f 0 2) - w * 0 +
    A * 0 - B * 0 at e
  rw [show fac 6 = 720 by decide,
    show fac 5 = 120 by decide,
    show fac 4 = 24 by decide,
    show fac 3 = 6 by decide] at e
  linear_combination e

theorem f37 (h : LargeLaw f 0 u v w A B) :
    40320 * f 3 7 = -u * (720 * f 1 5) + v * (120 * f 0 4) := by
  have e := h 2 3 (by decide) (by decide)
  change fac 8 * f 3 7 = 0 * (fac 7 * f 2 6) - u * (fac 6 * f 1 5) +
    v * (fac 5 * f 0 4) - w * 0 +
    A * 0 - B * 0 at e
  rw [show fac 8 = 40320 by decide,
    show fac 7 = 5040 by decide,
    show fac 6 = 720 by decide,
    show fac 5 = 120 by decide] at e
  linear_combination e

theorem f46 (h : LargeLaw f 0 u v w A B) :
    5040 * f 4 6 = -u * (120 * f 2 4) + v * (24 * f 1 3) - w * (6 * f 0 2) := by
  have e := h 1 4 (by decide) (by decide)
  change fac 7 * f 4 6 = 0 * (fac 6 * f 3 5) - u * (fac 5 * f 2 4) +
    v * (fac 4 * f 1 3) - w * (fac 3 * f 0 2) +
    A * 0 - B * 0 at e
  rw [show fac 7 = 5040 by decide,
    show fac 6 = 720 by decide,
    show fac 5 = 120 by decide,
    show fac 4 = 24 by decide,
    show fac 3 = 6 by decide] at e
  linear_combination e

theorem f48 (h : LargeLaw f 0 u v w A B) :
    362880 * f 4 8 = -u * (5040 * f 2 6) + v * (720 * f 1 5) - w * (120 * f 0 4) := by
  have e := h 3 4 (by decide) (by decide)
  change fac 9 * f 4 8 = 0 * (fac 8 * f 3 7) - u * (fac 7 * f 2 6) +
    v * (fac 6 * f 1 5) - w * (fac 5 * f 0 4) +
    A * 0 - B * 0 at e
  rw [show fac 9 = 362880 by decide,
    show fac 8 = 40320 by decide,
    show fac 7 = 5040 by decide,
    show fac 6 = 720 by decide,
    show fac 5 = 120 by decide] at e
  linear_combination e

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

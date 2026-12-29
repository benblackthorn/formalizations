module

public import Cyc22BandEight64NoHoleEqualMeanField
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

local notation "F₆₇" => ZMod 67
theorem prime67 : Fact (Nat.Prime 67) := ⟨by decide⟩
attribute [local instance] prime67

/-- A split place is used only to detect nonvanishing over the integers.
No rank comparison in the reverse direction is valid or needed. -/
theorem split_nonzero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (D : ℤ[X]) (hD : aeval (9 : F₆₇) D ≠ 0) : aeval ξ D ≠ 0 := by
  intro hz
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) hz
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨S,hS⟩ := dvd
  have split := congrArg (aeval (9 : F₆₇) : ℤ[X] →ₐ[ℤ] F₆₇)
    (cyclotomic_prime_mul_X_sub_one ℤ 11)
  rw [map_mul, map_sub, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one,
    show (9 : F₆₇)^11 - 1 = 0 by decide] at split
  have phi := (mul_eq_zero.mp split).resolve_right (show (9 : F₆₇) - 1 ≠ 0 by decide)
  exact hD (by rw [hS, map_mul, phi, zero_mul])

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

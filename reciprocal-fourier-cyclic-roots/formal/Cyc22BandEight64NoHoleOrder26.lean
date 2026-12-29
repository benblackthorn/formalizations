module

public import Cyc22PrimeInterpolation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem phi11_mod11_exact : cyclotomic 11 (ZMod 11) = (X-1)^10 := by
  have h : (X - 1 : (ZMod 11)[X]) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ZMod 11)
  apply mul_right_cancel₀ h
  rw [cyclotomic_prime_mul_X_sub_one,← pow_succ]
  change (X : (ZMod 11)[X])^11 - 1 = (X-1)^11
  rw [sub_pow_char,one_pow]

/-- Extract the sixteen powers in the integer polynomial ring first.
The primitive zero is still a zero of the integer quotient, so reduction
at eleven gives ten additional powers rather than ten in total. -/
theorem integral_order26 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (D : ℤ[X]) (h16 : (X-1)^16 ∣ D) (hz : aeval ξ D = 0) :
    (X-1)^26 ∣ (mapRingHom (Int.castRingHom (ZMod 11))) D := by
  obtain ⟨R,hr⟩ := h16
  rw [hr,map_mul,map_pow,map_sub,aeval_X,map_one] at hz
  have hne : ξ-1 ≠ 0 := sub_ne_zero.mpr (hξ.ne_one (by decide))
  have rx : aeval ξ R = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) rx
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨S,hs⟩ := dvd
  let f := mapRingHom (Int.castRingHom (ZMod 11))
  have fx : f X = X := map_X _
  have fp : f (cyclotomic 11 ℤ) = (X-1)^10 :=
    (map_cyclotomic 11 (Int.castRingHom (ZMod 11))).trans phi11_mod11_exact
  refine ⟨f S,?_⟩
  change f D = (X-1)^(16+10) * f S
  rw [hr,hs,map_mul,map_mul,map_pow,map_sub,map_one,fx,fp,pow_add,mul_assoc]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

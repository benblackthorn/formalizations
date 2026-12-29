module

public import Cyc22CyclotomicNormalizedGrades
import Mathlib.Algebra.Field.ZMod

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeatPhysicalComposition

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Translating, reducing, and then substituting X·U preserves the actual
primitive-root vanishing through degree 20. U can be the finite exponential
normalizer over F_11; no characteristic-zero exponential is evaluated. -/
theorem translated_comp_dvd
    {W : ℂ} (hW : IsPrimitiveRoot W 11) {P R : ℤ[X]}
    (hP : P = (X - 1)^11 * R) (hzero : aeval W P = 0)
    (U : (ZMod 11)[X]) :
    X^21 ∣ ((P.taylor 1).map (Int.castRingHom (ZMod 11))).comp (X * U) := by
  have hW1 : W - 1 ≠ 0 := sub_ne_zero.mpr (hW.ne_one (by decide))
  rw [hP, map_mul, map_pow, map_sub, aeval_X, map_one] at hzero
  have rootR : aeval W R = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hW1)
  have dvd := minpoly.isIntegrallyClosed_dvd (hW.isIntegral (by decide)) rootR
  rw [← cyclotomic_eq_minpoly hW (by decide)] at dvd
  obtain ⟨S, rfl⟩ := dvd
  refine ⟨U^21 * ((S.taylor 1).map (Int.castRingHom (ZMod 11))).comp (X * U), ?_⟩
  rw [hP, taylor_mul, taylor_pow,
    show (X - 1 : ℤ[X]) = X - C 1 by simp, taylor_X_sub_C,
    taylor_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_taylor, map_cyclotomic, map_one, Phi11Support.taylor_phi11,
    mul_comp, pow_comp, X_comp, mul_comp, pow_comp, X_comp]
  ring

end RF.CyclicRootRoles.At22.ZeroRepeatPhysicalComposition

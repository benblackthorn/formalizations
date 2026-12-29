module

public import Cyc22EraseFourIntegral
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Polynomial

/-- Displacement polynomial X minus one. -/
@[expose] def B : P := X - 1

/-- Auxiliary polynomial in powers of the displacement from one. -/
@[expose] def J : P := 5 + 15*B + 30*B^2 + 42*B^3 + 42*B^4 + 30*B^5 + 15*B^6 + 5*B^7 + B^8

/-- One plus the displacement times the auxiliary polynomial J. -/
@[expose] def V : P := 1 + B*J

/-- Alternating cubic in the product of the displacement and J. -/
@[expose] def U : P := 1 - B*J + (B*J)^2 - (B*J)^3

theorem phi : cyclotomic 11 ℤ = 11 * V + B^10 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have x : (X : P) ≠ 1 := by
    intro equal
    have e := congrArg (aeval (0 : ℂ)) equal
    apply (zero_ne_one : (0 : ℂ) ≠ 1)
    simpa only [aeval_X, map_one] using e
  apply mul_right_cancel₀ (sub_ne_zero.mpr x)
  rw [cyclotomic_prime_mul_X_sub_one]
  unfold V J B
  ring

theorem units : 12 * U * V = 12 - 12*B^4*J^4 := by
  unfold U V
  ring

theorem integral_divisor {η : ℂ} (hη : IsPrimitiveRoot η 11)
    {f : P} (zero : aeval η f = 0) : cyclotomic 11 ℤ ∣ f := by
  have isInt : IsIntegral ℤ η := by
    refine ⟨(X^11 - 1 : P),monic_X_pow_sub_one (by decide),?_⟩
    change aeval η (X^11 - 1 : P) = 0
    rw [map_sub, map_pow, aeval_X, map_one, hη.pow_eq_one, sub_self]
  rw [cyclotomic_eq_minpoly hη (by decide)]
  exact minpoly.isIntegrallyClosed_dvd isInt zero

theorem at_root {η : ℂ} (hη : IsPrimitiveRoot η 11) :
    11 * aeval η V + (aeval η B)^10 = 0 := by
  have z : aeval η (cyclotomic 11 ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly hη (by decide)]
    exact minpoly.aeval ℤ η
  rw [phi, map_add, map_mul, map_pow] at z
  simpa only [map_ofNat] using z

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end

module

public import RFMonicLadder
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder

open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {A ι : Type*} [CommRing A]

variable [Fintype ι]

/-- The full quotient, not its localization at one character, has
regular parameter a. Only its section at a is assumed finite. -/
theorem regular [IsDomain A] (a : A) (ha : a ≠ 0) (G : ι → MvPolynomial ι A)
    [Module.Finite A (MvPolynomial ι A ⧸
      (Ideal.span (Set.range G) ⊔ Ideal.span {MvPolynomial.C a}))] :
    ∀ y : MvPolynomial ι A ⧸ Ideal.span (Set.range G),
      Ideal.Quotient.mk _ (MvPolynomial.C a) * y = 0 → y = 0 := by
  obtain ⟨P⟩ := build a (Ideal.span (Set.range G))
  exact quotient_regular G P fun _ hx => (mul_eq_zero.mp hx).resolve_left
    (MvPolynomial.C_ne_zero.mpr ha)

variable {k : Type*} [Field k]

/-- For the product-row argument the coefficient ring is k[t].
A finite special fibre over k is enough. -/
theorem variable_regular (G : ι → MvPolynomial ι k[X])
    [Module.Finite k (MvPolynomial ι k[X] ⧸
      (Ideal.span (Set.range G) ⊔ Ideal.span {MvPolynomial.C X}))] :
    ∀ y : MvPolynomial ι k[X] ⧸ Ideal.span (Set.range G),
      Ideal.Quotient.mk _ (MvPolynomial.C X) * y = 0 → y = 0 := by
  let := Module.Finite.of_restrictScalars_finite k k[X]
    (MvPolynomial ι k[X] ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {MvPolynomial.C X}))
  exact regular X X_ne_zero G

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder

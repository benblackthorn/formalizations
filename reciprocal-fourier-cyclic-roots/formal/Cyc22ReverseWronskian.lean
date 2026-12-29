module

public import Cyc22ReverseGrid
public import Mathlib.Algebra.Polynomial.Derivative

/-! The degree-four remainder: differentiation in characteristic eleven. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

/-- Wronskian of the two polynomials in the stated order. -/
@[expose] noncomputable def wr (P H : Polynomial F) : Polynomial F :=
  P * H.derivative - P.derivative * H

theorem wr_identity {A B P : Polynomial F} (h : block A - block B = (X^11-X)*P) :
    wr P (block A) = wr P (block B) - P^2 := by
  have h₀ : derivative (X^11-X : Polynomial F) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    have he : ((11 : ℕ) : F) = 0 := by decide
    rw [he, map_zero, zero_mul, zero_sub]
  have hd := congrArg (fun T : Polynomial F => derivative T) h
  rw [derivative_sub, derivative_mul, h₀] at hd
  unfold wr
  rw [sub_eq_iff_eq_add.mp hd, sub_eq_iff_eq_add.mp h]
  ring

theorem wr_divides (A P : Polynomial F) : A ∣ wr P (block A) := by
  let D : Polynomial F := X^2-1
  refine ⟨P * (D.derivative * A + D * (A.derivative + A.derivative)) -
    P.derivative * D * A,?_⟩
  change P * derivative (D*A^2) - P.derivative * (D*A^2) = _
  rw [pow_two A, derivative_mul, derivative_mul]
  ring

/-- The coefficient of degree four is (4−1) times the product of the leading coefficients. -/
theorem wr_four {P H : Polynomial F} (hp : P.natDegree = 1) (hh : H.natDegree = 4) :
    (wr P H - P^2).natDegree = 4 := by
  have dp : P.derivative.natDegree ≤ 0 :=
    (natDegree_derivative_le P).trans (by omega)
  have dh : H.derivative.natDegree ≤ 3 :=
    (natDegree_derivative_le H).trans (by omega)
  have h₂ : (P^2).natDegree < 4 := by rw [natDegree_pow, hp]; decide
  have h₀ : (P * H.derivative).natDegree ≤ 4 :=
    natDegree_mul_le_of_le hp.le dh
  have h₁ : (P.derivative * H).natDegree ≤ 4 :=
    natDegree_mul_le_of_le dp hh.le
  refine natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le h₀ h₁)) h₂.le)) ?_
  have ep : P.coeff 1 ≠ 0 := by
    rw [← hp,coeff_natDegree,leadingCoeff_ne_zero]
    intro e
    rw [e,natDegree_zero] at hp
    contradiction
  have eh : H.coeff 4 ≠ 0 := by
    rw [← hh,coeff_natDegree,leadingCoeff_ne_zero]
    intro e
    rw [e,natDegree_zero] at hh
    contradiction
  have e₀ : (P * H.derivative).coeff 4 = P.coeff 1 * H.derivative.coeff 3 :=
    coeff_mul_add_eq_of_natDegree_le hp.le dh
  have e₁ : (P.derivative * H).coeff 4 = P.derivative.coeff 0 * H.coeff 4 :=
    coeff_mul_add_eq_of_natDegree_le dp hh.le
  rw [wr, coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt h₂, e₀, e₁,
    coeff_derivative, coeff_derivative]
  have he : P.coeff 1 * (H.coeff 4 * 4) - P.coeff 1 * 1 * H.coeff 4 - 0 =
      3 * (P.coeff 1 * H.coeff 4) := by ring
  have hz := mul_ne_zero (by decide : (3 : F) ≠ 0) (mul_ne_zero ep eh)
  rw [← he] at hz
  norm_num at hz ⊢; exact hz

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end

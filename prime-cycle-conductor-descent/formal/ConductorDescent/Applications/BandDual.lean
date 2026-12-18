module

public import ConductorDescent.Applications.BandPolynomial
public import ConductorDescent.Applications.TimeConjugation
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reversal and Frobenius

The dual polynomial reverses the exponents and applies the
seventh Frobenius power to the time-character values.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}

/-- Reverse a polynomial and conjugate the coefficients. -/
@[expose]
noncomputable def reciprocal (σ : K →+* K) (P : K[X]) : K[X] := P.reverse.map σ

theorem reciprocal_dvd (σ : K →+* K) {P Q : K[X]} (h : P ∣ Q) :
    reciprocal σ P ∣ reciprocal σ Q := by
  obtain ⟨F, rfl⟩ := h
  exact ⟨reciprocal σ F, by rw [reciprocal, reverse_mul_of_domain, Polynomial.map_mul]; rfl⟩

variable [CharP K 5]

theorem conjugate (hω : IsPrimitiveRoot ω 29) (j x : ZMod 29) :
    Progression.bar K (χ ω (j * x)) = χ ω (-j * x) := by
  rw [Progression.bar_character hω]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← char_add hω, neg_mul, neg_add_cancel, char_zero]

theorem dual_eq (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (h : Band U a w) (hc : RowCounts U) :
    reciprocal (Progression.bar K) (rowPoly ω j U a) = dualPoly ω j U a w := by
  let ρ : K[X] →+ K[X] :=
    ⟨⟨reflect w, reflect_zero⟩, fun x y => reflect_add x y w⟩
  rw [reciprocal, Polynomial.reverse, h.degree hc hω hj, rowPoly, dualPoly, rowPoly]
  have hr (P : K[X]) : reflect w P = ρ P := rfl
  rw [hr, map_sum ρ, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.limits i
  have hn : (U i - a).toNat ≤ w := by omega
  have he : w - (U i - a).toNat = ((-U) i - -(a + w)).toNat := by
    rw [Pi.neg_apply]
    omega
  rw [← hr, reflect_C_mul_X_pow, revAt_le hn, he, Polynomial.map_mul, map_C,
    Polynomial.map_pow, map_X, conjugate hω]

end ConductorDescent.HeightFactors

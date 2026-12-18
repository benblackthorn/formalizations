module

public import ConductorDescent.Applications.BlockCharacters
import ConductorDescent.Boundary.Roots

/-!
# Energy of a partial Fourier transform

Expanding a product of two transforms gives a weighted sum over
all directed edges between the two blocks. Summing over frequencies
with identical blocks leaves just the diagonal.
-/

public section

namespace ConductorDescent

open BinaryOverlap

variable {ω : ℂ} {A : CyclicTime 29 → ℂ}

private theorem star_character (hω : IsPrimitiveRoot ω 29) (x : ZMod 29) :
    star (χ ω x) = χ ω (-x) := by
  have hx : χ ω x ^ 29 = 1 := by
    rw [χ, pow_right_comm, hω.pow_eq_one, one_pow]
  rw [Boundary.star_eq_inv (by decide : (29 : ℕ) ≠ 0) hx]
  exact inv_eq_of_mul_eq_one_right (by rw [← char_add hω, add_neg_cancel, char_zero])

theorem partial_product (hω : IsPrimitiveRoot ω 29) (S T : Finset (ZMod 29))
    (j : ZMod 29) :
    partialSpectrum A S ω j * star (partialSpectrum A T ω j) =
      ∑ x ∈ S, ∑ y ∈ T, A (Multiplicative.ofAdd x) * star (A (Multiplicative.ofAdd y)) *
        χ ω (j * (x - y)) := by
  rw [partialSpectrum, partialSpectrum, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul, star_character hω, mul_sub, sub_eq_add_neg, char_add hω]
  ring

theorem partial_parseval (hω : IsPrimitiveRoot ω 29) (ha : ∀ x, ‖A x‖ = 1)
    (S : Finset (ZMod 29)) :
    (∑ j, partialSpectrum A S ω j * star (partialSpectrum A S ω j)) = (S.card : ℂ) * 29 := by
  simp_rw [partial_product hω]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal hω, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hx, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ha, one_pow, Complex.ofReal_one, one_mul, Nat.cast_ofNat]

end ConductorDescent

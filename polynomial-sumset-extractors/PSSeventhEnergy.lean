module

public import PolynomialSums
import Mathlib.Algebra.CharP.Two
import Mathlib.Basic.Complex.BigOperators
import PSFourier

/-! Separate coincident frequencies before bounding the remaining character sums. -/

public section
noncomputable section
open Classical
open scoped ComplexConjugate
namespace PolynomialSums.Seventh

/-- Expanding the squared norm pairs frequencies by their binary sum. -/
private theorem parse_square {n : ℕ} {ι : Type} (S : Finset ι) (φ : V n → V (n + n))
    (Z : ι → V (n + n)) (d : ι → ℂ) :
    (∑ x, ‖∑ i ∈ S, d i * (bitSign (φ x ⬝ᵥ Z i) : ℂ)‖ ^ 2) =
      ‖∑ i ∈ S, ∑ j ∈ S, d i * conj (d j) * (∑ x, bitSign (φ x ⬝ᵥ (Z i + Z j)) : ℝ)‖ := by
  let g := fun x => ∑ i ∈ S, d i * (bitSign (φ x ⬝ᵥ Z i) : ℂ)
  calc
    _ = ‖∑ x, g x * conj (g x)‖ := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
      exact (Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    _ = _ := by
      congr 1
      simp only [g, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_add, bitSign_add, Complex.ofReal_mul]
      ring

/-- The exact coincidences pay the ambient size. Each remaining term pays the
uniform nonzero-frequency bound, even with arbitrary complex amplitudes. -/
theorem character_energy {n : ℕ} {ι : Type} (S : Finset ι) (φ : V n → V (n + n))
    (hφ : ∀ t : V (n + n), t ≠ 0 →
      (∑ x, bitSign (φ x ⬝ᵥ t)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2)
    (Z : ι → V (n + n)) (w : ι → ℝ) (d : ι → ℂ)
    (hd : ∀ i, ‖d i‖ ≤ w i) :
    (∑ x, ‖∑ i ∈ S, d i * (bitSign (φ x ⬝ᵥ Z i) : ℂ)‖ ^ 2) ≤
      (2 : ℝ) ^ n * (∑ i ∈ S, ∑ j ∈ S, if Z i = Z j then w i * w j else 0) +
        2 ^ (n / 2 + 2) * (∑ i ∈ S, w i) ^ 2 := by
  have hw (i : ι) : 0 ≤ w i := (norm_nonneg _).trans (hd i)
  rw [parse_square, sq (∑ i ∈ S, w i), Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hij := mul_le_mul (hd i) (hd j) (norm_nonneg _) (hw i)
  refine le_trans (mul_le_mul_of_nonneg_right hij (abs_nonneg _)) ?_
  rw [mul_comm (w i * w j)]
  have zero : Z i + Z j = 0 ↔ Z i = Z j := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
  by_cases h : Z i = Z j
  · rw [ite_eq_left h, zero.mpr h]
    simp only [dotProduct_zero]
    have h0 : (∑ _ : V n, bitSign 0) = (2 : ℝ) ^ n := by simp [bitSign]
    rw [h0, abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (hw _) (hw _)))
  · rw [ite_eq_right h, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right
      (abs_le_of_sq_le_sq (hφ _ (mt zero.mp h)) (by positivity))
      (mul_nonneg (hw _) (hw _))

end PolynomialSums.Seventh

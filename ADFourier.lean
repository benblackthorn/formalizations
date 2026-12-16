module

public import ADRate
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Existence of a finite perfect pairing, Fourier inversion and Parseval for repeated sums. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Finite characters separate the points of every finite abelian group. -/
theorem exists_perfect (G : Type) [Fintype G] [AddCommGroup G] :
    ∃ (D : Type) (_ : Fintype D) (_ : AddCommGroup D) (e : G → D → ℂ), perfect e := by
  refine ⟨AddChar G ℂ, inferInstance, inferInstance, fun x y => y x,
    fun x y => y.norm_apply x, fun x z y => y.map_add_eq_mul x z,
    fun x y w => y.add_apply w x, fun _ h => AddChar.forall_apply_eq_zero.mp h, ?_⟩
  exact fun y h => AddChar.ext y 0 (fun x => (h x).trans (AddChar.zero_apply x).symm)

variable {G D : Type} [Fintype G] [AddCommGroup G] [AddCommGroup D]
  {e : G → D → ℂ} {k : ℕ}

/-- The coefficient of an independent sum is a product. -/
theorem perfect.coeff_sum (he : perfect e) (p : Fin k → Law G) (y : D) :
    weightedCoeff e (sumLaw p) (fun _ => 1) y =
      ∏ i, weightedCoeff e (p i) (fun _ => 1) y := by
  simp only [weightedCoeff, sumLaw_mass, mul_one, sumMass, Complex.ofReal_sum,
    Complex.ofReal_prod, apply_ite Complex.ofReal, Complex.ofReal_zero, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm, Fintype.prod_sum (fun i x => ((p i).mass x : ℂ) * e x y)]
  refine Finset.sum_congr rfl fun xs _ => ?_
  simp [he.sum_left, Finset.prod_mul_distrib]

/-- The coefficient of an independent power. -/
theorem perfect.coeff_power (he : perfect e) (p : Law G) (t : ℕ) (y : D) :
    weightedCoeff e (sumLaw (fun _ : Fin t => p)) (fun _ => 1) y =
      weightedCoeff e p (fun _ => 1) y ^ t := by
  rw [he.coeff_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [Fintype D]

/-- Orthogonality recovers each point mass from the unweighted coefficients. -/
theorem perfect.invert (he : perfect e) (p : Law G) (z : G) :
    ∑ y, weightedCoeff e p (fun _ => 1) y * e (-z) y =
      (Fintype.card G : ℂ) * p.mass z := by
  simp only [weightedCoeff, mul_one, Finset.sum_mul, mul_assoc, ← he.add_left]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, he.sum_right, ← sub_eq_add_neg, sub_eq_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, he.card_eq]
  exact mul_comm _ _

/-- Fourier majorant for the largest atom. -/
theorem fourier_majorant (he : perfect e) (p : Fin k → Law G) (t : ℕ) (z : G) :
    (Fintype.card G : ℝ) * repeatedMass p t z ≤
      ∑ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ^ t := by
  let r := sumLaw (fun _ : Fin t => sumLaw p)
  have h := norm_sum_le Finset.univ (fun y => weightedCoeff e r (fun _ => 1) y * e (-z) y)
  rw [he.invert, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg (r.nonneg z)] at h
  simp only [r, he.coeff_power, norm_mul, he.norm_eq, mul_one, norm_pow, sumLaw_mass] at h
  rw [repeatedMass_eq]
  exact h

/-- Logarithm of the sum of squared coefficients measures the entropy deficit. -/
theorem perfect.log_parseval (he : perfect e) (p : Law G) :
    bits (∑ y, ‖weightedCoeff e p (fun _ => 1) y‖ ^ 2) =
      bits (Fintype.card G) - -bits (∑ z, p.mass z ^ 2) := by
  have h := he.sum_norm_sq (fun x => (p.mass x : ℂ))
  simp only [Complex.norm_of_nonneg (p.nonneg _), ← he.card_eq] at h
  simp only [weightedCoeff, mul_one, h, sub_neg_eq_add]
  exact bits_mul_pos (by exact_mod_cast Fintype.card_pos) (sum_sq_mass_pos p)

/-- Parseval applied to t independent copies. -/
theorem perfect.log_parseval_power (he : perfect e) (p : Law G) (t : ℕ) :
    bits (∑ y, (‖weightedCoeff e p (fun _ => 1) y‖ ^ t) ^ 2) =
      bits (Fintype.card G) - -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) := by
  simpa only [he.coeff_power, norm_pow, sumLaw_mass] using
    he.log_parseval (sumLaw (fun _ : Fin t => p))

end ApproximateDuality

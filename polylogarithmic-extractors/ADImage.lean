module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADBinary
public import ADSlope

/-! Image laws and conditional weights under projection. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Reciprocal order in terms of its base-two logarithm. -/
theorem two_rpow_neg_bits {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (-bits x) = x⁻¹ := by
  rw [Real.rpow_neg two_pos.le, rpow_bits hx]

/-! ### Image laws and conditional weights -/

section Image

variable {I G : Type} [Fintype I] [Fintype G]

/-- The mass of a point under an image law. -/
theorem imageLaw_mass (p : Law I) (φ : I → G) (x : G) :
    (Law.map p φ).mass x = ∑ i, if φ i = x then p.mass i else 0 := by
  unfold Law.map
  rfl

/-- The mass of a coset under an image law is the mass of its preimage. -/
theorem cosetMass_imageLaw [AddCommGroup G] (p : Law I) (φ : I → G) (H : AddSubgroup G)
    (x : G) : cosetMass (Law.map p φ) H x = ∑ i, if φ i - x ∈ H then p.mass i else 0 := by
  have h := sum_image_mul φ p.mass (fun z => if z - x ∈ H then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h]
  rfl

/-- The conditional mean of a weight given the label. -/
def pushWeight (p : Law I) (φ : I → G) (f : I → ℂ) (x : G) : ℂ :=
  (∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0) / ((Law.map p φ).mass x : ℂ)

/-- The image mass times the conditional weight is the weighted image mass. -/
theorem imageLaw_mul_pushWeight (p : Law I) (φ : I → G) (f : I → ℂ) (x : G) :
    ((Law.map p φ).mass x : ℂ) * pushWeight p φ f x =
      ∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0 := by
  unfold pushWeight
  by_cases h0 : (Law.map p φ).mass x = 0
  · have hz : ∀ i, φ i = x → p.mass i = 0 := by
      intro i hi
      rw [imageLaw_mass, Finset.sum_eq_zero_iff_of_nonneg] at h0
      · simpa [hi] using h0 i (Finset.mem_univ _)
      · intro j _
        split_ifs
        exacts [p.nonneg j, le_rfl]
    rw [h0, Complex.ofReal_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · simp [hz i hi]
    · rfl
  · rw [mul_div_cancel₀]
    exact_mod_cast h0

/-- Conditional weights are bounded by one when the weights are. -/
theorem norm_pushWeight_le (p : Law I) (φ : I → G) (f : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (x : G) : ‖pushWeight p φ f x‖ ≤ 1 := by
  unfold pushWeight
  rw [norm_div]
  have hnum : ‖∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0‖ ≤ (Law.map p φ).mass x := by
    refine (norm_sum_le _ _).trans ?_
    rw [imageLaw_mass]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i)]
      exact mul_le_of_le_one_right (p.nonneg i) (hf i)
    · simp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((Law.map p φ).nonneg x)]
  exact div_le_one_of_le₀ hnum ((Law.map p φ).nonneg x)

end Image

end ApproximateDuality

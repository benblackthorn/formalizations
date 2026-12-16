module

public import ADBinary
public import ADLog
public import ADSlope

/-! Weights under projection and the point bound for rectangles. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Reciprocal order in terms of its base-two logarithm. -/
theorem two_rpow_neg_bits {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (-bits x) = x⁻¹ := by
  rw [Real.rpow_neg two_pos.le, rpow_bits hx]

/-! ### Image laws and conditional weights -/

section Image

variable {I J G D : Type} [Fintype I] [Fintype J] [Fintype G] [Fintype D]

/-- Summing a function of the label against a weighted image measure. -/
theorem sum_image_mul {R : Type} [CommSemiring R] (φ : I → G) (w : I → R) (k : G → R) :
    ∑ x, (∑ i, if φ i = x then w i else 0) * k x = ∑ i, w i * k (φ i) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- The mass of a point under an image law. -/
theorem imageLaw_mass (p : Law I) (φ : I → G) (x : G) :
    (imageLaw p φ).mass x = ∑ i, if φ i = x then p.mass i else 0 := by
  unfold imageLaw
  rfl

/-- The mass of a coset under an image law is the mass of its preimage. -/
theorem cosetMass_imageLaw [AddCommGroup G] (p : Law I) (φ : I → G) (H : AddSubgroup G)
    (x : G) : cosetMass (imageLaw p φ) H x = ∑ i, if φ i - x ∈ H then p.mass i else 0 := by
  have h := sum_image_mul φ p.mass (fun z => if z - x ∈ H then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h]
  rfl

/-- The conditional mean of a weight given the label. -/
def pushWeight (p : Law I) (φ : I → G) (f : I → ℂ) (x : G) : ℂ :=
  (∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0) / ((imageLaw p φ).mass x : ℂ)

/-- The image mass times the conditional weight is the weighted image mass. -/
theorem imageLaw_mul_pushWeight (p : Law I) (φ : I → G) (f : I → ℂ) (x : G) :
    ((imageLaw p φ).mass x : ℂ) * pushWeight p φ f x =
      ∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0 := by
  unfold pushWeight
  by_cases h0 : (imageLaw p φ).mass x = 0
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
  have hnum : ‖∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0‖ ≤ (imageLaw p φ).mass x := by
    refine (norm_sum_le _ _).trans ?_
    rw [imageLaw_mass]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i)]
      exact mul_le_of_le_one_right (p.nonneg i) (hf i)
    · simp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((imageLaw p φ).nonneg x)]
  exact div_le_one_of_le₀ hnum ((imageLaw p φ).nonneg x)

/-- Passing to image laws and conditional weights preserves the weighted bias. -/
theorem bias_push (p : Law I) (r : Law J) (φ : I → G) (ψ : J → D) (f : I → ℂ) (g : J → ℂ)
    (e : G → D → ℂ) :
    ∑ x, ∑ y, ((imageLaw p φ).mass x : ℂ) * (imageLaw r ψ).mass y * pushWeight p φ f x *
        pushWeight r ψ g y * e x y =
      ∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * e (φ i) (ψ j) := by
  have h1 : ∀ x y, ((imageLaw p φ).mass x : ℂ) * (imageLaw r ψ).mass y * pushWeight p φ f x *
        pushWeight r ψ g y * e x y =
      (((imageLaw p φ).mass x : ℂ) * pushWeight p φ f x) *
        ((((imageLaw r ψ).mass y : ℂ) * pushWeight r ψ g y) * e x y) := fun x y => by ring
  simp_rw [h1, imageLaw_mul_pushWeight, ← Finset.mul_sum]
  rw [sum_image_mul φ (fun i => (p.mass i : ℂ) * f i)]
  simp_rw [sum_image_mul ψ (fun j => (r.mass j : ℂ) * g j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Image

/-! ### Rectangles -/

section Rectangle

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- The point bound: two most likely points form a rectangle at loss the larger log order. -/
theorem rectangle_point {A : Type} (p : Law G) (r : Law D) (e : G → D → A) {L : ℝ}
    (hG : bits (Fintype.card G) ≤ L) (hD : bits (Fintype.card D) ≤ L) : rectangle p r e L := by
  apply rectangle_of_points
  · rw [← two_rpow_neg_bits (by exact_mod_cast Fintype.card_pos)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hG)
  · rw [← two_rpow_neg_bits (by exact_mod_cast Fintype.card_pos)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hD)

end Rectangle

end ApproximateDuality

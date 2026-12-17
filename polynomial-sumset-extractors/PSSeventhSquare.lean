module

public import PolynomialSums
import PSFourier

/-! Squaring the conditional mean produces two copies with the same row. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Seventh

variable {n R : ℕ}

private theorem mean_square (p : Law n) (v : V n → ℝ) :
    (∑ x, p.mass x * v x) ^ 2 ≤ ∑ x, p.mass x * v x ^ 2 := by
  let a := ∑ x, p.mass x * v x
  have h := Finset.sum_nonneg (s := Finset.univ)
    (f := fun x => p.mass x * (v x - a) ^ 2) (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _))
  have e (x : V n) : p.mass x * (v x - a) ^ 2 =
      p.mass x * v x ^ 2 - 2 * a * (p.mass x * v x) + a ^ 2 * p.mass x := by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total] at h
  change 0 ≤ (∑ x, p.mass x * v x ^ 2) - 2 * a * a + a ^ 2 * 1 at h
  change a ^ 2 ≤ _
  linarith only [h]

private theorem conditional_square (p : Law n) (u G : V n → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ x, (p.mass x : ℂ) * u x * G x‖ ^ 2 ≤ ∑ x, p.mass x * ‖G x ^ 2‖ := by
  simp only [Complex.norm_pow]
  refine le_trans ?_ (mean_square p (fun x => ‖G x‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  apply Finset.sum_le_sum
  intro x _
  rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_of_nonneg (p.nonneg x)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.nonneg x) (hu x)) (norm_nonneg _)

/-- For a pair of columns, the two feature vectors and the two correcting
labels add in their respective binary spaces. -/
theorem square_columns (p q : Law n) (u v : V n → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    (g : V n → V n → F) (a b : V n → F)
    (φ ψ : V n → V (n + n)) (A B : V n → V R)
    (hg : ∀ x y, g x y = a x + b y + φ x ⬝ᵥ ψ y + A x ⬝ᵥ B y) :
    ∃ d : V n × V n → ℂ, (∀ i, ‖d i‖ ≤ q.mass i.1 * q.mass i.2) ∧
      weightedBias p q u v g ^ 2 ≤
        ∑ x, p.mass x *
          ‖∑ i : V n × V n, d i * (bitSign (φ x ⬝ᵥ (ψ i.1 + ψ i.2)) : ℂ) *
            bitSign (A x ⬝ᵥ (B i.1 + B i.2))‖ := by
  let U (x : V n) := u x * (bitSign (a x) : ℂ)
  let W (y : V n) := (q.mass y : ℂ) * v y * (bitSign (b y) : ℂ)
  let Fxy (x y : V n) := W y * (bitSign (φ x ⬝ᵥ ψ y) : ℂ) * (bitSign (A x ⬝ᵥ B y) : ℂ)
  have hU (x) : ‖U x‖ ≤ 1 := by
    simpa only [U, Complex.norm_mul, norm_bitSign, mul_one] using hu x
  have hW (y) : ‖W y‖ ≤ q.mass y := by
    simp only [W, Complex.norm_mul, norm_bitSign, mul_one, Complex.norm_of_nonneg (q.nonneg y)]
    exact mul_le_of_le_one_right (q.nonneg y) (hv y)
  refine ⟨fun i => W i.1 * W i.2, ?_, ?_⟩
  · intro i
    rw [Complex.norm_mul]
    exact mul_le_mul (hW _) (hW _) (norm_nonneg _) (q.nonneg _)
  have factor : weightedBias p q u v g =
      ‖∑ x, (p.mass x : ℂ) * U x * (∑ y, Fxy x y)‖ := by
    unfold weightedBias
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [U, Fxy, W, hg, bitSign_add, Complex.ofReal_mul]
    ring
  rw [factor]
  refine (conditional_square p U (fun x => ∑ y, Fxy x y) hU).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [Fxy, dotProduct_add, bitSign_add, Complex.ofReal_mul]
  ring

end PolynomialSums.Seventh

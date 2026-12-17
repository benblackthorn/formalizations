module

public import PolynomialSums

/-! Uniform averages over finite sets. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_const [Nonempty α] (c : ℝ) :
    (uniformMean fun _ : α => c) = c := by
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- A constant left factor can be taken outside the uniform mean. -/
theorem mean_mul_left (u : α → ℝ) (c : ℝ) :
    (uniformMean fun x => c * u x) = c * uniformMean u := by
  rw [uniformMean, uniformMean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_le [Nonempty α] {u : α → ℝ} {c : ℝ} (h : ∀ x, u x ≤ c) :
    uniformMean u ≤ c := by
  refine le_trans ?_ (mean_const (α := α) c).le
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_swap (u : α → β → ℝ) :
    (uniformMean fun x => uniformMean fun y => u x y) =
      uniformMean fun y => uniformMean fun x => u x y := by
  simp only [uniformMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

end PolynomialSums

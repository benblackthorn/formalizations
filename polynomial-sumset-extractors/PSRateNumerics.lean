module

public import PolynomialSums

/-! Transfer of tests, grid costs and the correlation budget for small programs. -/

public section
namespace PolynomialSums

/-- A bounded test changes by at most the total mass discrepancy.
The arrays need not be probability distributions. -/
theorem mixture_mean_bound {N M : ℕ} (p : Fin N → ℝ) (q : Fin M → Fin N → ℝ)
    (w : Fin M → ℝ) (s : Fin N → ℝ) (hs : ∀ x, |s x| ≤ 1) :
    |(∑ x, p x * s x) - ∑ i, w i * ∑ x, q i x * s x| ≤
      ∑ x, |p x - ∑ i, w i * q i x| := by
  have hm : (∑ i, w i * ∑ x, q i x * s x) = ∑ x, (∑ i, w i * q i x) * s x := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs x)

/-- For a test bounded by one and a convex mixture within ℓ¹ distance δ of the target,
a target mean above 2δ forces a mean above δ on some member. -/
theorem grid_transfer : GridTransfer := by
  intro N M p q w s δ hw hw₁ hs hgap
  have h := (mixture_mean_bound p q w s hs).trans hgap
  refine ⟨h, ?_⟩
  intro hp
  by_contra! hall
  have hb : (∑ i, w i * ∑ x, q i x * s x) ≤ δ := calc
    _ ≤ ∑ i, w i * δ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall i) (hw i)
    _ = δ := by rw [← Finset.sum_mul, hw₁, one_mul]
  apply (not_le.mpr hp)
  rw [two_mul]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans h)).trans (add_le_add le_rfl hb)

/-- When the list length covers the ambient dimension, the bilinear form costs
at most one more block of `(n + r + 1) * T` bits. -/
theorem grid_price_of_size {n T : ℕ} (r : ℕ) (hn : n ≤ T) :
    2 * n * T + 2 * r * T + 2 * T + n ^ 2 ≤ 3 * (n + r + 1) * T := by
  have hlinear : 2 * n * T + 2 * r * T + 2 * T = 2 * (n + r + 1) * T := by
    rw [mul_add, mul_add, mul_one, add_mul, add_mul]
  rw [hlinear, sq, Nat.succ_mul 2, add_mul]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul (by omega) hn)

/-- The two extra bits in the size condition cover all three blocks of the grid record. -/
theorem grid_price : GridPrice := by
  intro n r b T hsize
  have hbase : n + r + 1 ≤ T :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.two_pos)).trans hsize
  have hfactor : 2 ^ (2 * b + 6) * 3 ≤ 2 ^ (2 * b + 8) := by
    rw [pow_add, pow_add 2 (2 * b) 8, mul_assoc]
    exact Nat.mul_le_mul_left _ (by decide)
  refine (Nat.mul_le_mul_left _ (grid_price_of_size r (by omega : n ≤ T))).trans ?_
  rw [← mul_assoc, ← mul_assoc, sq]
  exact Nat.mul_le_mul_right T ((Nat.mul_le_mul_right _ hfactor).trans hsize)

/-- The size condition bounds the program's contribution to correlation by `1 / 2 ^ b`. -/
theorem small_budget_of_size {n k t b s : ℕ}
    (hsize : (s + 1) * 2 ^ (k + t + b + 1) ≤ 2 ^ n) :
    2 * ((s : ℝ) + 1) * 2 ^ (k + t) / 2 ^ n ≤ 1 / 2 ^ b := by
  rw [div_le_div_iff₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _), one_mul]
  calc
    _ = ((s : ℝ) + 1) * 2 ^ (k + t + b + 1) := by
      rw [mul_comm 2 ((s : ℝ) + 1), pow_succ', pow_add _ (k + t) b]
      simp only [mul_assoc]
    _ ≤ 2 ^ n := by exact_mod_cast hsize

/-- The bias and the program contribution together cost at most `2 / 2 ^ b`. -/
theorem small_budget : SmallBudget := by
  intro n k t b s hsize
  calc
    _ ≤ 1 / (2 : ℝ) ^ b + 1 / 2 ^ b := add_le_add le_rfl (small_budget_of_size hsize)
    _ = 2 / 2 ^ b := by rw [← add_div, one_add_one_eq_two]

end PolynomialSums

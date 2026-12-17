module

public import ApproximateDuality

/-! Elementary facts about base-two logarithms shared by the proof modules. -/

public section
noncomputable section

namespace ApproximateDuality

/-- The natural logarithm of two is positive. -/
theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Base-two logarithm is monotone on the positive reals. -/
theorem bits_le_bits {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos'.le

/-- Base-two logarithm turns products of nonzero reals into sums. -/
theorem bits_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : bits (x * y) = bits x + bits y := by
  unfold bits
  rw [Real.log_mul hx hy, add_div]

/-- Base-two logarithm of an inverse. -/
theorem bits_inv (x : ℝ) : bits x⁻¹ = -bits x := by
  unfold bits
  rw [Real.log_inv, neg_div]

/-- Base-two logarithm of a finite product of nonzero reals. -/
theorem bits_prod {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    bits (∏ i, f i) = ∑ i, bits (f i) := by
  unfold bits
  rw [Real.log_prod (fun i _ => hf i), div_eq_mul_inv, Finset.sum_mul]
  rfl

/-- Base-two logarithm vanishes at one. -/
theorem bits_one : bits 1 = 0 := by
  simp [bits]

/-- Base-two logarithm is nonpositive on `[0, 1]`. -/
theorem bits_nonpos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : bits x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0 h1) log_two_pos'.le

/-- `bits 2 = 1`. -/
theorem bits_two : bits 2 = 1 := div_self (Real.log_pos one_lt_two).ne'

/-- The base-two logarithm of a power. -/
theorem bits_pow (x : ℝ) (n : ℕ) : bits (x ^ n) = n * bits x := by
  simp [bits, Real.log_pow, mul_div_assoc]

/-- The base-two logarithm is nonnegative from one on. -/
theorem bits_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ bits x :=
  bits_one ▸ bits_le_bits one_pos hx

/-- The base-two logarithm is at least one from two on. -/
theorem one_le_bits {x : ℝ} (hx : 2 ≤ x) : 1 ≤ bits x :=
  bits_two ▸ bits_le_bits two_pos hx

/-- Two to the power `bits x` is `x` for positive `x`. -/
theorem rpow_bits {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ bits x = x := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos two_pos, bits, mul_div_cancel₀ _ h2, Real.exp_log hx]

/-- Product formula for positive arguments. -/
theorem bits_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x * y) = bits x + bits y := bits_mul hx.ne' hy.ne'

/-- Quotient formula for positive arguments. -/
theorem bits_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : bits (x / y) = bits x - bits y := by
  unfold bits; rw [Real.log_div hx.ne' hy.ne', sub_div]

/-- The base-two logarithm of a power of two. -/
theorem bits_two_pow (m : ℕ) : bits ((2 : ℝ) ^ m) = m := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [bits, Real.log_pow]
  field_simp

/-- The base-two logarithm of a natural number is at most the number. -/
theorem bits_natCast_le (n : ℕ) : bits n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bits]
  have h : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  calc bits n ≤ bits ((2 : ℝ) ^ n) := bits_le_bits (by exact_mod_cast hn) h
    _ = n := by rw [bits_pow, bits_two, mul_one]

/-- The base-two logarithm of a real power of two. -/
theorem bits_rpow_two (x : ℝ) : bits ((2 : ℝ) ^ x) = x := by
  unfold bits
  rw [Real.log_rpow two_pos, mul_div_assoc, div_self log_two_pos'.ne', mul_one]

end ApproximateDuality

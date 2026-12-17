module

public import ApproximateDuality

/-! Quantitative thresholds for the log size of a rectangle. -/

public section
noncomputable section

namespace ApproximateDuality

/-- The square-root loss improves strictly on the point bound in the indicated range. -/
theorem rectangle_crossover {q C h n : ℝ} (hq : 2 ≤ q) (hh : 0 ≤ h)
    (hcut : q ^ (2 * C) * h < n) : q ^ C * Real.sqrt (n * h) < n := by
  have hq0 : 0 ≤ q := by linarith
  have hn := lt_of_le_of_lt (mul_nonneg (Real.rpow_nonneg hq0 _) hh) hcut
  rw [mul_comm (2 : ℝ) C, Real.rpow_mul hq0, Real.rpow_two] at hcut
  rw [← sq_lt_sq₀ (mul_nonneg (Real.rpow_nonneg hq0 _) (Real.sqrt_nonneg _)) hn.le,
    mul_pow, Real.sq_sqrt (mul_nonneg hn.le hh)]
  convert mul_lt_mul_of_pos_left hcut hn using 1 <;> ring

/-- When the dimension is above the crossover, the log bound beats counting all left vectors. -/
theorem matching_crossover {m C d : ℝ} (hm : 2 ≤ m)
    (hcut : m ^ (2 * C) / bits m ^ 2 < d) : m ^ C * Real.sqrt d < d * bits m := by
  have hm0 : 0 ≤ m := by linarith
  have hb : 0 < bits m := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hd := lt_of_le_of_lt (div_nonneg (Real.rpow_nonneg hm0 _) (sq_nonneg _)) hcut
  rw [div_lt_iff₀ (pow_pos hb 2), mul_comm (2 : ℝ) C, Real.rpow_mul hm0, Real.rpow_two] at hcut
  rw [← sq_lt_sq₀ (mul_nonneg (Real.rpow_nonneg hm0 _) (Real.sqrt_nonneg _))
    (mul_pos hd hb).le, mul_pow, Real.sq_sqrt hd.le]
  convert mul_lt_mul_of_pos_right hcut hd using 1
  ring

/-- The least even moment order above the mixing threshold fits the descent budget. -/
theorem even_length {q C h n : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ C) (hh : 1 ≤ h) (hhn : h ≤ n)
    (ha : q ^ (C + 4) * Real.sqrt (h / n) < 1) :
    let a := q ^ (C + 4) * Real.sqrt (h / n)
    let t := 2 * ⌈(q ^ C / a) / 2⌉₊
    Even t ∧ q ^ C / a ≤ (t : ℝ) ∧ 4 * (h + 1) * (t : ℝ) ^ 2 ≤ n / 2 := by
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  have hn : 0 < n := by linarith
  let r := Real.sqrt (h / n)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hh0 hn)
  let a := q ^ (C + 4) * r
  let u := q ^ C / a
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hq0 _) hr
  have hu : 1 ≤ u := by
    apply (le_div_iff₀ ha0).2
    rw [one_mul]
    exact le_trans ha.le (Real.one_le_rpow (by linarith) hc)
  let t := 2 * ⌈u / 2⌉₊
  have ht : (t : ℝ) = 2 * (⌈u / 2⌉₊ : ℝ) := by simp [t]
  have htlo : u ≤ (t : ℝ) := by linarith [Nat.le_ceil (u / 2)]
  refine ⟨even_two_mul _, htlo, ?_⟩
  have hthi : (t : ℝ) ≤ 3 * u := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ u / 2 by linarith)]
  have huq : u * r = 1 / q ^ 4 := by
    unfold u a
    rw [Real.rpow_add hq0, show q ^ (4 : ℝ) = q ^ (4 : ℕ) by norm_cast]
    have hpos := Real.rpow_pos_of_pos hq0 C
    field_simp
  have hq4 : (16 : ℝ) ≤ q ^ 4 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq 4 using 1
    norm_num
  have htr : (t : ℝ) * r ≤ 1 / 4 := by
    calc
      _ ≤ 3 * u * r := mul_le_mul_of_nonneg_right hthi hr.le
      _ = 3 / q ^ 4 := by rw [mul_assoc, huq]; ring
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < q ^ 4)).2 (by linarith)
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg t) hr.le) htr 2
  rw [mul_pow, show r ^ 2 = h / n from Real.sq_sqrt (div_pos hh0 hn).le, ← mul_div_assoc,
    div_le_iff₀ hn] at hs
  change 4 * (h + 1) * (t : ℝ) ^ 2 ≤ n / 2
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (t : ℝ))]

end ApproximateDuality

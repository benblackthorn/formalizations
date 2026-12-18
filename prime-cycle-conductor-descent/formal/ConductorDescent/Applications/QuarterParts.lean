module

public import ConductorDescent.Applications.SignedLabels

/-!
# A diagonal cut of two quarter arcs

After recording two quarter arcs, a single additional bit distinguishes
two ranges of width at most a quarter turn for the difference of their
signed arguments. The bit records the order of the two remainders or
the side of the descending diagonal, depending on orientation.
-/

public section

namespace ConductorDescent.Quarter

open Real

/-- Position measured from the left endpoint of a quarter arc. -/
@[expose]
noncomputable def offset (z : ℂ) : ℝ :=
  z.arg + π - ((quarter z).val : ℝ) * (π / 2)

private theorem bounds (z : ℂ) : 0 < offset z ∧ offset z ≤ π / 2 := by
  have h := Complex.arg_mem_Ioc z
  unfold offset quarter
  split_ifs <;> norm_num <;> constructor <;> linarith [h.1, h.2]

/-- Remainder in the quarter arc of the oriented power. -/
@[expose]
noncomputable def part (z : ℂ) (j : ℕ) : ℝ :=
  offset (orientedLabel z ^ j)

/-- The signed change of the remainder. -/
@[expose]
noncomputable def drift (z : ℂ) (j k : ℕ) : ℝ :=
  if orientedLabel z = z then part z j - part z k else part z k - part z j

theorem drift_small (z : ℂ) (j k : ℕ) : |drift z j k| < π / 2 := by
  have a := bounds (orientedLabel z ^ j)
  have b := bounds (orientedLabel z ^ k)
  rw [abs_lt]
  unfold drift part
  split <;> constructor <;> linarith

theorem drift_turn {z : ℂ} {j k : ℕ} (hn : ‖z‖ = 1) (hk : k < j)
    (hs : quarter (orientedLabel z ^ j) = quarter (orientedLabel z ^ k)) :
    turn (drift z j k) = z ^ (j - k) := by
  have nz := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero : ‖z‖ ≠ 0)
  have he : part z j - part z k =
      (orientedLabel z ^ j).arg - (orientedLabel z ^ k).arg := by
    unfold part offset
    rw [hs]
    ring
  unfold drift
  split
  · next hz =>
      rw [he, hz, turn_sub, turn_arg (by rw [norm_pow, hn, one_pow]),
        turn_arg (by rw [norm_pow, hn, one_pow]), pow_sub₀ _ nz hk.le, div_eq_mul_inv]
  next hz =>
    rw [← neg_sub, he, (oriented_choice z).resolve_left hz, neg_sub, turn_sub,
      turn_arg (by rw [norm_pow, norm_inv, hn, inv_one, one_pow]),
      turn_arg (by rw [norm_pow, norm_inv, hn, inv_one, one_pow]),
      inv_pow, inv_pow, inv_div_inv, pow_sub₀ _ nz hk.le, div_eq_mul_inv]

/-- The ascending or descending diagonal of the square of remainders. -/
@[expose]
noncomputable def side (x y : ℂ) (j : ℕ) : Bool :=
  if orientedLabel x = x ↔ orientedLabel y = y then decide (part x j ≤ part y j)
  else decide (part x j + part y j ≤ π / 2)

private theorem diff_bound (a b c d : ℝ)
    (ha : 0 < a ∧ a ≤ π / 2) (hb : 0 < b ∧ b ≤ π / 2)
    (hc : 0 < c ∧ c ≤ π / 2) (hd : 0 < d ∧ d ≤ π / 2)
    (he : a ≤ b ↔ c ≤ d) : |(a - c) - (b - d)| < π / 2 := by
  rw [abs_lt]
  by_cases h : a ≤ b
  · constructor <;> linarith [he.mp h]
  have := mt he.mpr h
  constructor <;> linarith

private theorem sum_bound (a b c d : ℝ)
    (ha : 0 < a ∧ a ≤ π / 2) (hb : 0 < b ∧ b ≤ π / 2)
    (hc : 0 < c ∧ c ≤ π / 2) (hd : 0 < d ∧ d ≤ π / 2)
    (he : a + b ≤ π / 2 ↔ c + d ≤ π / 2) : |(a - c) + (b - d)| < π / 2 := by
  rw [abs_lt]
  by_cases h : a + b ≤ π / 2
  · constructor <;> linarith [he.mp h]
  have := mt he.mpr h
  constructor <;> linarith

/-- Within one triangle both signed differences stay within a quarter turn. -/
theorem diagonal {x y : ℂ} {j k : ℕ} (he : side x y j = side x y k) :
    |drift x j k - drift y j k| < π / 2 := by
  have hp (u : ℂ) (m : ℕ) : 0 < part u m ∧ part u m ≤ π / 2 :=
    bounds (orientedLabel u ^ m)
  by_cases hx : orientedLabel x = x <;> by_cases hy : orientedLabel y = y <;>
    simp [side, drift, hx, hy] at he ⊢
  · exact diff_bound _ _ _ _ (hp x j) (hp y j) (hp x k) (hp y k) he
  · rw [sub_eq_add_neg, neg_sub]
    exact sum_bound _ _ _ _ (hp x j) (hp y j) (hp x k) (hp y k) he
  · rw [sub_eq_add_neg, neg_sub]
    exact sum_bound _ _ _ _ (hp x k) (hp y k) (hp x j) (hp y j) he.symm
  exact diff_bound _ _ _ _ (hp x k) (hp y k) (hp x j) (hp y j) he.symm

end ConductorDescent.Quarter

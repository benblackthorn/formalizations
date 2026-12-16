module

public import ADLog

/-! # Halving and stopping (Lemma 8.2, Section 8.2)

The purely numerical part of the halving argument. A state `(v, x)` records the logarithm `v`
of the current ambient coset size and the logarithm `x` of the retained subset. While `x`
exceeds `g + K`, one step loses at most `K` from `x` and halves the excess `v - g`.
Starting from excess `M`, the process stops after about `bits (2 + M / K)` steps.
-/

public section
noncomputable section

namespace ApproximateDuality

/-- The recurrence behind the halving argument: if the excess `v - g` is at most `2^n K`,
then the retained logarithm is at most `g + K + n K`. -/
theorem spectrum_halving_aux (Q : ℝ → ℝ → Prop) (g K : ℝ) (hK : 0 < K)
    (hsize : ∀ v x, Q v x → x ≤ v)
    (hstep : ∀ v x, Q v x → g + K < x →
      ∃ v' x', Q v' x' ∧ x - K ≤ x' ∧ v' - g ≤ (v - g) / 2) (n : ℕ) :
    ∀ v x, Q v x → v - g ≤ 2 ^ n * K → x ≤ g + K + n * K := by
  induction n with
  | zero =>
    intro v x hQ hv
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at hv ⊢
    linarith [hsize v x hQ]
  | succ n ih =>
    intro v x hQ hv
    push_cast
    by_cases hx : x ≤ g + K
    · have : (0 : ℝ) ≤ ((n : ℝ) + 1) * K := by positivity
      linarith
    · obtain ⟨v', x', hQ', hx', hv'⟩ := hstep v x hQ (lt_of_not_ge hx)
      rw [pow_succ] at hv
      have := ih v' x' hQ' (by linarith)
      linarith

/-- Lemma 8.2, numerical halving and stopping: starting from excess `M`, the retained
logarithm never exceeds `g + 4 K log₂ (2 + M / K)`. -/
theorem spectrum_halving (Q : ℝ → ℝ → Prop) (g M K b : ℝ) (hM : 0 ≤ M) (hK : 0 < K)
    (hstart : Q (g + M) b) (hsize : ∀ v x, Q v x → x ≤ v)
    (hstep : ∀ v x, Q v x → g + K < x →
      ∃ v' x', Q v' x' ∧ x - K ≤ x' ∧ v' - g ≤ (v - g) / 2) :
    b ≤ g + 4 * K * bits (2 + M / K) := by
  have hMK : 0 ≤ M / K := div_nonneg hM hK.le
  have hL1 : 1 ≤ bits (2 + M / K) := one_le_bits (by linarith)
  have hpow : 2 + M / K ≤ (2 : ℝ) ^ ⌈bits (2 + M / K)⌉₊ :=
    calc 2 + M / K = (2 : ℝ) ^ bits (2 + M / K) := (rpow_bits (by linarith)).symm
      _ ≤ (2 : ℝ) ^ (⌈bits (2 + M / K)⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈bits (2 + M / K)⌉₊ := Real.rpow_natCast 2 _
  have hv : g + M - g ≤ 2 ^ ⌈bits (2 + M / K)⌉₊ * K := by
    rw [add_sub_cancel_left]
    exact (div_le_iff₀ hK).mp (by linarith)
  have hb := spectrum_halving_aux Q g K hK hsize hstep _ (g + M) b hstart hv
  have hN := Nat.ceil_lt_add_one (show 0 ≤ bits (2 + M / K) by linarith)
  linarith [mul_le_mul_of_nonneg_right hN.le hK.le, mul_le_mul_of_nonneg_right hL1 hK.le]

end ApproximateDuality

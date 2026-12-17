module

public import PolynomialSums

/-! An absolute joint error bound from the two collision terms. -/

public section
noncomputable section
namespace PolynomialSums.Seventh

variable {n k R : ℕ}

private theorem collision_mass (p : Law n) (hp : p.MinEntropyAtLeast k) :
    (∑ x, p.mass x ^ 2) * 2 ^ k ≤ 1 := by
  rw [Finset.sum_mul, ← p.total]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq, mul_assoc]
  exact mul_le_of_le_one_right (p.nonneg x) (hp x)

private theorem small_terms {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : c * 2 ^ k ≤ 1) (hq : d * 2 ^ k ≤ 1) (hr : R ≤ k) (hk : n + 24 ≤ 2 * k) :
    Real.sqrt (17 * (2 : ℝ) ^ (n + R) * c * d ^ 2) +
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * c) < (1 / 5) ^ 2 := by
  have h₁ : (2 : ℝ) ^ (n + R) * c * d ^ 2 * 2 ^ 24 ≤ 1 := by
    calc
      _ = (2 : ℝ) ^ (n + R + 24) * (c * d ^ 2) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ (k + (k + k)) * (c * d ^ 2) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
      _ = c * 2 ^ k * (d * 2 ^ k) ^ 2 := by rw [pow_add, pow_add]; ring
      _ ≤ 1 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have h₂ : (2 : ℝ) ^ (n / 2 + 2) * c * 2 ^ 10 ≤ 1 := by
    calc
      _ = c * 2 ^ (n / 2 + 2 + 10) := by rw [pow_add]; ring
      _ ≤ c * 2 ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by omega)) hc
      _ ≤ 1 := hp
  have hx : Real.sqrt (17 * (2 : ℝ) ^ (n + R) * c * d ^ 2) ≤ 1 / 512 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h₁]⟩
  have hy : Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * c) ≤ 1 / 32 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h₂]⟩
  exact lt_of_le_of_lt (add_le_add hx hy) (by norm_num)

/-- The conditional signs on the worse side convert the bias
estimate into a simultaneous guarantee for both revealed inputs. -/
theorem collision_joint (reveal : BiasRevealed) (p q : Law n) (g : V n → V n → F)
    (bound : ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      weightedBias p q u v g ^ 2 ≤
        Real.sqrt (17 * (2 : ℝ) ^ (n + R) * (∑ x, p.mass x ^ 2) * (∑ y, q.mass y ^ 2) ^ 2) +
        Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * ∑ x, p.mass x ^ 2))
    (hr : R ≤ k) (hk : n + 24 ≤ 2 * k)
    (hp : p.MinEntropyAtLeast k) (hq : q.MinEntropyAtLeast k) :
    let out : V n → V n → V 1 := fun x y _ => g x y
    max (jointTV p q out) (jointTV q p (fun y x => out x y)) < 1 / 10 := by
  intro out
  obtain ⟨u, v, hu, hv, h⟩ := reveal n p q g
  have hsq := (bound u v hu hv).trans_lt (small_terms
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (collision_mass p hp) (collision_mass q hq) hr hk)
  have ht : weightedBias p q u v g < 1 / 5 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  change 2 * max (jointTV p q out) (jointTV q p (fun y x => out x y)) ≤ _ at h
  linarith only [h, ht]

end PolynomialSums.Seventh

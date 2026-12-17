module

public import ADGrowth
public import ADMixLower

/-! The accuracy consequence of Theorem 1.5. -/

public section
noncomputable section

namespace ApproximateDuality

/-- A sufficient power of the killing integer absorbs the leading absolute constant. -/
private theorem accuracy_exponent {q C ε : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) :
    bits C + bits (2 / ε) ≤ q ^ (bits C + 1) * bits (2 / ε) := by
  have hc : 0 < C := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc' : 0 ≤ bits C := div_nonneg (Real.log_nonneg hC) hl.le
  have hl' : 1 ≤ bits (2 / ε) := by
    rw [bits, le_div_iff₀ hl, one_mul]
    exact Real.log_le_log two_pos ((le_div_iff₀ he).mpr (by linarith))
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hb : bits C ≤ 2 * (C - 1) := by
    rw [bits, div_le_iff₀ hl]
    nlinarith [Real.log_le_sub_one_of_pos hc]
  have hp : 2 * C ≤ q ^ (bits C + 1) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hq
      (show 0 ≤ bits C + 1 by linarith)
    rwa [Real.rpow_add two_pos, rpow_bits hc, Real.rpow_one, mul_comm C] at h
  nlinarith [mul_le_mul_of_nonneg_right hp (zero_le_one.trans hl')]

/-- For a given target error one can take the exponent C + log₂ C + 1. -/
theorem rate_error {q C ε t s : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1)
    (ht : q ^ (C + (bits C + 1)) * s * bits (2 / ε) ≤ t) :
    C * (2 : ℝ) ^ (-t / (q ^ C * s)) ≤ ε := by
  have hc : 0 < C := by linarith
  have hq' : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  have ht' : bits C + bits (2 / ε) ≤ t / (q ^ C * s) := by
    apply (accuracy_exponent hq hC he he').trans
    rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hq' _) hs')]
    rw [Real.rpow_add hq'] at ht
    convert ht using 1
    ring
  rw [neg_div, Real.rpow_neg two_pos.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht'
  rw [Real.rpow_add two_pos, rpow_bits hc, rpow_bits (div_pos two_pos he)] at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp he.le)
  field_simp
  linarith

/-- With the repetition estimate in hand, logarithmically many extra repetitions suffice
for the pointwise estimate with relative error ε. The chosen subgroup also witnesses the
bound with its cost replaced by the minimum cost. -/
theorem accuracy_of_repetition (hr : repetition) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ q k t : ℕ, 2 ≤ q → 1 ≤ k → 1 ≤ t →
      ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ (p : Fin k → Law F) (s ε : ℝ), 1 ≤ s → 0 < ε → ε ≤ 1 →
      (q : ℝ) ^ D * s * bits (2 / ε) ≤ t →
      ∃ B : AddSubgroup F, ∀ z, repeatedMass p t z ≤
        (2 : ℝ) ^ (-((1 - ε) * (logSize B + s * ∑ i, collision (p i) B))) := by
  obtain ⟨C, hC, h⟩ := hr
  have hbits : 0 ≤ bits C :=
    div_nonneg (Real.log_nonneg hC) (Real.log_pos one_lt_two).le
  refine ⟨C + (bits C + 1), by linarith, ?_⟩
  intro q k t hq hk ht F _ _ kill p s ε hs he he' hlen
  obtain ⟨⟨B, hb⟩, _⟩ := h q k t hq hk ht F kill p s hs
  refine ⟨B, fun z => (hb z).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right
  · exact sub_le_sub_left (rate_error (by exact_mod_cast hq) hC hs he he' hlen) _
  · exact add_nonneg (logSize_nonneg B) (mul_nonneg (zero_le_one.trans hs)
      (Finset.sum_nonneg fun i _ => collision_nonneg (p i) B))

end ApproximateDuality

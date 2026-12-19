module

public import WalshRank

/-! # Fixing a sample with few incorrect entries -/

public section
noncomputable section
open Classical
namespace WalshRank

/-- A pointwise error bound gives a positive-weight outcome with few disagreements. -/
theorem fix_coins : FixCoins := by
  classical
  intro n r k f Ω _ p M hp_nonneg hp_sum hrank hpoint
  let errors (ω : Ω) : ℝ := changes (liftTable f) (M ω)
  let disagrees (ω : Ω) (xy : Word n × Word n) : Prop :=
    M ω xy.1 xy.2 ≠ (f xy.1 xy.2 : ℂ)
  let bound : ℝ := (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ k
  have weightedErrors (ω : Ω) :
      p ω * errors ω = ∑ xy, if disagrees ω xy then p ω else 0 := by
    have count : errors ω = ∑ xy, if disagrees ω xy then (1 : ℝ) else 0 := by
      simp only [errors, changes, entries, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.sum_boole, disagrees, liftTable, Matrix.of_apply, ne_comm]
    rw [count, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xy _
    by_cases h : disagrees ω xy <;> simp [h]
  have inputCount : (Fintype.card (Word n × Word n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul]
  have expected : (∑ ω, p ω * errors ω) ≤ bound := calc
    (∑ ω, p ω * errors ω) = ∑ xy, ∑ ω, if disagrees ω xy then p ω else 0 := by
      simp only [weightedErrors]
      exact Finset.sum_comm
    _ ≤ ∑ _ : Word n × Word n, ((2 : ℝ) ^ k)⁻¹ := by
      apply Finset.sum_le_sum
      intro xy _
      simpa only [disagrees, ite_not] using hpoint xy.1 xy.2
    _ = bound := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, inputCount, ← div_eq_mul_inv]
  have select : ∃ ω, 0 < p ω ∧ errors ω ≤ bound := by
    by_contra noChoice
    have term_lt (ω : Ω) (hpos : 0 < p ω) : p ω * bound < p ω * errors ω :=
      mul_lt_mul_of_pos_left (lt_of_not_ge fun hle => noChoice ⟨ω, hpos, hle⟩) hpos
    have term_le (ω : Ω) : p ω * bound ≤ p ω * errors ω := by
      rcases (hp_nonneg ω).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul, zero_mul]
      · exact (term_lt ω hpos).le
    have hsum_ne : (∑ ω, p ω) ≠ 0 := hp_sum.trans_ne one_ne_zero
    obtain ⟨ω₀, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hpos := lt_of_le_of_ne (hp_nonneg ω₀) hne.symm
    have hsum := Finset.sum_lt_sum (fun ω _ => term_le ω) ⟨ω₀, hmem, term_lt ω₀ hpos⟩
    rw [← Finset.sum_mul, hp_sum, one_mul] at hsum
    exact (not_lt_of_ge expected) hsum
  obtain ⟨ω, hpos, hbound⟩ := select
  refine ⟨ω, hpos, hrank ω, ?_⟩
  rw [Sparse, Real.rpow_natCast]
  exact (le_div_iff₀ (pow_pos zero_lt_two k)).mp hbound

end WalshRank

module

public import WalshRank

import WVote

/-! # Amplification by independent majority votes -/

public section
noncomputable section
open Classical

namespace WalshRank

private theorem failure_moment {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (fails : Ω → Prop) [DecidablePred fails] (h : ℕ) (hp : ∑ ω, p ω = 1) :
    (∑ sample : Fin h → Ω, (∏ i, p (sample i)) *
        (2 : ℝ) ^ (Finset.univ.filter fun i => fails (sample i)).card) =
      (1 + ∑ ω, if fails ω then p ω else 0) ^ h := by
  have hfactor (ω : Ω) :
      p ω * (if fails ω then (2 : ℝ) else 1) = p ω + (if fails ω then p ω else 0) := by
    by_cases hω : fails ω
    · simp [hω, mul_two]
    · simp [hω]
  calc
    _ = ∑ sample : Fin h → Ω, ∏ i, p (sample i) *
        (if fails (sample i) then (2 : ℝ) else 1) := by
      apply Finset.sum_congr rfl
      intro sample _
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    _ = (∑ ω, p ω * (if fails ω then (2 : ℝ) else 1)) ^ h :=
      (Fintype.sum_pow (fun ω => p ω * (if fails ω then (2 : ℝ) else 1)) h).symm
    _ = _ := by simp only [hfactor, Finset.sum_add_distrib, hp]

private theorem amplification_decay (k : ℕ) :
    (4 / 3 : ℝ) ^ (16 * k) / (2 : ℝ) ^ (8 * k) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have hratio : (8 / 9 : ℝ) ^ 8 < 1 / 2 := by norm_num
  calc
    _ = ((8 / 9 : ℝ) ^ 8) ^ k := by
      rw [show 16 * k = 2 * (8 * k) by omega, pow_mul, ← div_pow,
        show (4 / 3 : ℝ) ^ 2 / 2 = 8 / 9 by norm_num, pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hratio.le _
    _ = _ := by rw [one_div, inv_pow]

/-- A vote on `16 * k` samples takes pointwise error at most `1 / 3` to at most `(2 ^ k)⁻¹`. -/
theorem amplify : Amplify := by
  intro n r k f hr _hk hsign hprank
  obtain ⟨Ω, inst, p, M, hp, hp_sum, hM, herror⟩ := hprank
  let h := 16 * k
  let weight (sample : Fin h → Ω) : ℝ := ∏ i, p (sample i)
  let boosted (sample : Fin h → Ω) : CM n := vote fun i => M (sample i)
  have hweight (sample : Fin h → Ω) : 0 ≤ weight sample :=
    Finset.prod_nonneg fun i _ => hp (sample i)
  refine ⟨Fin h → Ω, inferInstance, weight, boosted, hweight, ?_, ?_, ?_⟩
  · change (∑ sample : Fin h → Ω, ∏ i, p (sample i)) = 1
    rw [← Fintype.sum_pow, hp_sum, one_pow]
  · intro sample
    have hrank : (boosted sample).rank ≤ (2 * r) ^ (2 * h) :=
      vote_rank (fun i => M (sample i)) hr (fun i => hM (sample i))
    simpa only [show 2 * h = 32 * k by
      dsimp [h]
      omega] using hrank
  · intro x y
    let fails (ω : Ω) : Prop := M ω x y ≠ (f x y : ℂ)
    let failures (sample : Fin h → Ω) : ℕ :=
      (Finset.univ.filter fun i => fails (sample i)).card
    have hthreshold (sample : Fin h → Ω)
        (hbad : boosted sample x y ≠ (f x y : ℂ)) : 8 * k ≤ failures sample := by
      by_contra hsmall
      apply hbad
      apply vote_correct (fun i => M (sample i)) x y (f x y) (hsign x y)
      change 2 * failures sample < h
      dsimp [h]
      omega
    have hfail : (∑ ω, if fails ω then p ω else 0) ≤ 1 / 3 := by
      simpa only [fails, ite_not] using herror x y
    have hmean : 1 + (∑ ω, if fails ω then p ω else 0) ≤ (4 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num]
      exact add_le_add le_rfl hfail
    have hmean_nonneg : 0 ≤ 1 + (∑ ω, if fails ω then p ω else 0) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun ω _ => by
        split_ifs
        · exact hp ω
        · exact le_rfl)
    have hmoment :
        (∑ sample : Fin h → Ω, weight sample * (2 : ℝ) ^ failures sample) ≤
          (4 / 3 : ℝ) ^ h := by
      calc
        _ = (1 + ∑ ω, if fails ω then p ω else 0) ^ h := failure_moment p fails h hp_sum
        _ ≤ _ := pow_le_pow_left₀ hmean_nonneg hmean h
    have htwo : 0 < (2 : ℝ) ^ (8 * k) := pow_pos (by norm_num) _
    calc
      (∑ sample : Fin h → Ω, if boosted sample x y = (f x y : ℂ) then 0 else weight sample)
          ≤ (∑ sample : Fin h → Ω, weight sample * (2 : ℝ) ^ failures sample) /
              (2 : ℝ) ^ (8 * k) := by
        apply (le_div_iff₀ htwo).2
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro sample _
        by_cases hgood : boosted sample x y = (f x y : ℂ)
        · rw [ite_eq_left hgood, zero_mul]
          exact mul_nonneg (hweight sample) (pow_nonneg (by norm_num) _)
        · rw [ite_eq_right hgood]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (hthreshold sample hgood)) (hweight sample)
      _ ≤ (4 / 3 : ℝ) ^ h / (2 : ℝ) ^ (8 * k) :=
        div_le_div_of_nonneg_right hmoment htwo.le
      _ ≤ _ := amplification_decay k

end WalshRank

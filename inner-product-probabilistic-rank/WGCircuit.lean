module

public import WalshRank
import WCorrelation
import WGLevels
import WGWeights

/-! # From the probabilistic rank budget to weighted circuit correlation -/

public section
noncomputable section
open Classical
namespace WalshRank.Bridge
open Gates

private theorem logSize_pow_two (b : ℕ) : logSize (2 ^ b) = (b : ℝ) + 1 := by
  rw [logSize, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one]

private theorem logSize_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    logSize a ≤ logSize b := by
  unfold logSize
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by norm_num))

private theorem natLog_add_one_le_logSize {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ logSize m := by
  have h := logSize_mono (Nat.one_le_pow (Nat.log 2 m) 2 (by decide))
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hm))
  simpa only [logSize_pow_two, Nat.cast_add, Nat.cast_one] using h

/-- The rank budget implies the weighted correlation bound for the sign and bit outputs. -/
theorem circuits : CircuitBound := by
  obtain ⟨c, hc, hcorrelation⟩ := correlation
  intro d hd
  obtain ⟨K, _, hrankBound⟩ := formula_rank d hd
  let C : ℝ := 1 + 2 * (K : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨c / C ^ 2, div_pos hc (pow_pos hC _), ?_⟩
  intro n S t f hn hS ht hf
  let L := Nat.log 2 S + 1
  let T := Nat.log 2 t + 1
  let b := K * L ^ (2 * d - 1) * (L + T)
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hS_pow : S ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) S).le
  have ht_pow : t ≤ 2 ^ T := (Nat.lt_pow_succ_log_self (by decide) t).le
  obtain ⟨hsign, hrank⟩ := hrankBound n S t L T f hL hS_pow ht_pow hf
  have hr : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)

  have hL_log : (L : ℝ) ≤ logSize S := natLog_add_one_le_logSize hS
  have hT_log : (T : ℝ) ≤ logSize t := natLog_add_one_le_logSize ht
  have hS_product : logSize S ≤ logSize (S * t) :=
    logSize_mono hS (by simpa only [mul_one] using Nat.mul_le_mul_left S ht)
  have ht_product : logSize t ≤ logSize (S * t) :=
    logSize_mono ht (by simpa only [one_mul] using Nat.mul_le_mul_right t hS)
  have hsum : (L : ℝ) + (T : ℝ) ≤ 2 * logSize (S * t) := by
    rw [two_mul]
    exact add_le_add (hL_log.trans hS_product) (hT_log.trans ht_product)
  have hlogS : 1 ≤ logSize S := (show 1 ≤ (L : ℝ) by exact_mod_cast hL).trans hL_log
  let A := logSize S ^ (2 * d - 1) * logSize (S * t)
  have hA : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlogS) (hlogS.trans hS_product)
  have hbudget : (b : ℝ) ≤ 2 * (K : ℝ) * A := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_log (2 * d - 1)
    calc
      (b : ℝ) = (K : ℝ) * (L : ℝ) ^ (2 * d - 1) * ((L : ℝ) + (T : ℝ)) := by
        simp only [b, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
      _ ≤ (K : ℝ) * logSize S ^ (2 * d - 1) * (2 * logSize (S * t)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)) hsum
          (by positivity) (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (zero_le_one.trans hlogS) _))
      _ = 2 * (K : ℝ) * A := by
        dsimp only [A]
        ring
  have hlogRank : logSize (2 ^ b) ≤ C * A := by
    dsimp only [C]
    rw [logSize_pow_two, add_comm (b : ℝ), add_mul, one_mul]
    exact add_le_add hA hbudget
  have hlogRank_pos : 0 < logSize (2 ^ b) := by
    rw [logSize_pow_two]
    positivity

  have hdenom : A ^ 2 = logSize S ^ (4 * d - 2) * logSize (S * t) ^ 2 := by
    have hdegree : (2 * d - 1) * 2 = 4 * d - 2 := by omega
    dsimp only [A]
    rw [mul_pow, ← pow_mul, hdegree]
  have hsq : logSize (2 ^ b) ^ 2 ≤ C ^ 2 * A ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlogRank_pos.le hlogRank _
  have hexponent : -c * n / logSize (2 ^ b) ^ 2 ≤ -(c / C ^ 2) * n / A ^ 2 := by
    rw [neg_mul, neg_div, neg_mul, neg_div, div_mul_eq_mul_div₀, div_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogRank_pos _) hsq)

  rw [← hdenom]
  refine weights n (2 ^ b) _ ?_ hr f hsign hrank
  intro g hsign_g hrank_g
  exact (hcorrelation n (2 ^ b) g hn hr hsign_g hrank_g).1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent)
      (by norm_num))

end WalshRank.Bridge

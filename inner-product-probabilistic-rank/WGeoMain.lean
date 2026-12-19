module

public import WalshRank

import WCorrelation
import WGCircuit
import WInterpretation

/-! # Prediction and circuit rates -/

public section
noncomputable section
open Classical

namespace WalshRank.Bridge

private theorem logSize_le_of_le_pow {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h : r ≤ (2 * n) ^ k) : logSize r ≤ ((k : ℝ) + 1) * logSize n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hpow : (r : ℝ) ≤ (2 * (n : ℝ)) ^ k := by exact_mod_cast h
  have harg : 2 * (r : ℝ) ≤ (2 * (n : ℝ)) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) hpow hr'.le (by norm_num)
  calc
    logSize r ≤ Real.logb 2 ((2 * (n : ℝ)) ^ (k + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) harg
    _ = ((k : ℝ) + 1) * logSize n := by
      rw [Real.logb_pow, Nat.cast_add, Nat.cast_one, logSize]

private theorem decay_mono {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hab : a ≤ b) :
    (2 : ℝ) ^ (-m / a) ≤ (2 : ℝ) ^ (-m / b) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left hm ha hab)

/-- A polynomial rank bound forces the agreement advantage to decay at the stated rate. -/
theorem polynomial_prediction : PolynomialPrediction := by
  obtain ⟨c, hc, hcorr⟩ := correlation
  refine ⟨c, hc, ?_⟩
  intro n r C f hn hr hpoly hf hprank
  have hlog : logSize r ≤ ((C : ℝ) + 1) * logSize n :=
    logSize_le_of_le_pow hn hr (hpoly.trans (Nat.pow_le_pow_left (show n ≤ 2 * n by omega) C))
  have hlog_pos := zero_lt_one.trans_le (one_le_logSize hr)
  rw [agreement_fraction n f hf, show (1 + corr f) / 2 - 1 / 2 = corr f / 2 by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    |corr f| / 2 ≤ (2 : ℝ) ^ (-c * n / logSize r ^ 2) :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
        rw [mul_comm _ (2 : ℝ)]
        exact (hcorr n r f hn hr hf hprank).1)
    _ ≤ _ := by
      rw [neg_mul]
      exact decay_mono (mul_nonneg hc.le (Nat.cast_nonneg n)) (pow_pos hlog_pos _)
        (pow_le_pow_left₀ hlog_pos.le hlog 2)

/-- The weighted circuit estimate gives both stated rates at every positive depth. -/
theorem circuit_rates : CircuitRates := by
  intro d hd
  obtain ⟨c, hc, hbound⟩ := circuits d hd
  refine ⟨c, hc, ?_⟩
  intro n S t f hn hS ht hf
  have hweighted := hbound n S t f hn hS ht hf
  have hdegree : 4 * d - 2 + 2 = 4 * d := by omega
  constructor
  · intro ht_eq
    simpa only [ht_eq, mul_one, ← pow_add, hdegree] using hweighted
  · intro C hSC htN
    let L := ((C : ℝ) + 3) * logSize n
    have hS_pow : S ≤ (2 * n) ^ C :=
      hSC.trans (Nat.pow_le_pow_left (show n ≤ 2 * n by omega) C)
    have ht_pow : t ≤ (2 * n) ^ 2 := by
      rw [pow_two]
      calc
        t ≤ n + 2 := htN
        _ ≤ 2 * n * 2 := by omega
        _ ≤ 2 * n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    have hSt : 1 ≤ S * t := Nat.mul_pos hS ht
    have hSt_pow : S * t ≤ (2 * n) ^ (C + 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul hS_pow ht_pow
    have hlogS : logSize S ≤ L :=
      (logSize_le_of_le_pow hn hS hS_pow).trans (mul_le_mul_of_nonneg_right
        (by linarith) (zero_le_one.trans (one_le_logSize hn)))
    have hlogSt : logSize (S * t) ≤ L := by
      simpa only [L, Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
        using logSize_le_of_le_pow hn hSt hSt_pow
    have hlogS_pos := zero_lt_one.trans_le (one_le_logSize hS)
    have hlogSt_pos := zero_lt_one.trans_le (one_le_logSize hSt)
    have hdenom : logSize S ^ (4 * d - 2) * logSize (S * t) ^ 2 ≤ L ^ (4 * d) := calc
      _ ≤ L ^ (4 * d - 2) * L ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hlogS_pos.le hlogS _)
          (pow_le_pow_left₀ hlogSt_pos.le hlogSt _)
          (pow_nonneg hlogSt_pos.le _) (pow_nonneg (hlogS_pos.le.trans hlogS) _)
      _ = _ := by rw [← pow_add, hdegree]
    have hdecay : (2 : ℝ) ^ (-c * n / (logSize S ^ (4 * d - 2) * logSize (S * t) ^ 2)) ≤
        (2 : ℝ) ^ (-c * n / L ^ (4 * d)) := by
      rw [neg_mul]
      exact decay_mono (mul_nonneg hc.le (Nat.cast_nonneg n))
        (mul_pos (pow_pos hlogS_pos _) (pow_pos hlogSt_pos _)) hdenom
    have hrate := mul_le_mul_of_nonneg_left hdecay (by norm_num : (0 : ℝ) ≤ 2)
    intro a b ha hb
    obtain ⟨hsign, hbit⟩ := hweighted a b ha hb
    exact ⟨hsign.trans hrate, hbit.trans hrate⟩

end WalshRank.Bridge

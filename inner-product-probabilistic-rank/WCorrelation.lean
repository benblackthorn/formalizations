module

public import WalshRank
import WBoost
import WSelect
import WSign
import WRGap

/-! # Correlation from sparse overlap -/

public section
noncomputable section
open Classical

namespace WalshRank

private theorem abs_le_rpow_of_overlap {a k : ℝ}
    (h : a ^ 2 ≤ (2 : ℝ) ^ (1 - 3 * k / 32)) :
    |a| ≤ (2 : ℝ) ^ (1 / 2 - 3 * k / 64) := by
  apply abs_le_of_sq_le_sq _ (Real.rpow_nonneg (by norm_num) _)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  convert h using 2
  push_cast
  ring

/-- Fix the coins at the requested error once the rank meets the sparse overlap cutoff. -/
theorem corr_of_budget {n r k d : ℕ} {f : Table n}
    (hr : 1 ≤ r) (hk : 0 < (k : ℝ)) (hkn : (k : ℝ) ≤ n)
    (hsign : IsSign f) (hpr : PRank f ((2 * r) ^ d) ((2 : ℝ) ^ k)⁻¹)
    (hsq : ((d : ℝ) * logSize r) ^ 2 ≤ (k : ℝ) * n / 8) :
    |corr f| ≤ (2 : ℝ) ^ (1 / 2 - 3 * (k : ℝ) / 64) := by
  have hsize : 0 < 2 * (r : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hr)
  have hbase : (2 : ℝ) ^ logSize r = 2 * (r : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hsize
  have hexp : (d : ℝ) * logSize r ≤ cutoff n k := Real.le_sqrt_of_sq_le hsq
  have hcut : (((2 * r) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ cutoff n k := by
    push_cast
    rw [← hbase, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rwa [mul_comm])
  obtain ⟨hlift, hcos, _⟩ := sign_overlap n f hsign
  obtain ⟨Ω, fintypeΩ, p, M, hp, hsum, hrank, herr⟩ := hpr
  obtain ⟨ω, _, hωrank, hsparse⟩ := fix_coins n ((2 * r) ^ d) k f Ω fintypeΩ p M
    hp hsum hrank herr
  have hB : ((M ω).rank : ℝ) ≤ (((2 * r) ^ d : ℕ) : ℝ) := by exact_mod_cast hωrank
  have hcorr := Bridge.overlap n k (liftTable f) (M ω) hk hkn hlift hsparse (hB.trans hcut)
  rw [hcos] at hcorr
  exact abs_le_rpow_of_overlap hcorr.le

/-- The binary logarithm of twice a positive natural number is at least one. -/
theorem one_le_logSize {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logSize n := by
  calc
    1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ logSize n := by
      apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      exact_mod_cast (show 2 ≤ 2 * n by omega)

/-- Sparse overlap, amplification, fixing the coins and the sign-table overlap
identity give both correlation bounds. -/
theorem Bridge.correlation : Correlation := by
  let c : ℝ := 1 / (128 * 8192)
  refine ⟨c, by norm_num [c], ?_⟩
  intro n r f _ hr hsign hprank
  have htrivial := (sign_overlap n f hsign).2.2
  have hlog := one_le_logSize hr
  have hlog_sq : 1 ≤ logSize r ^ 2 := one_le_pow₀ hlog
  let x : ℝ := n / (8192 * logSize r ^ 2)
  have hden : (1 : ℝ) ≤ 8192 * logSize r ^ 2 := by linarith only [hlog_sq]
  have hden_pos : 0 < 8192 * logSize r ^ 2 := lt_of_lt_of_le zero_lt_one hden
  have hexponent : -c * n / logSize r ^ 2 = -x / 128 := by
    rw [mul_div_assoc]
    dsimp only [c, x]
    rw [div_mul_eq_div_div_swap]
    ring
  have hprefactor : (2 : ℝ) ^ (1 + -x / 128) = 2 * (2 : ℝ) ^ (-x / 128) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hexponent, ← hprefactor]
  -- The small-rank hypothesis makes the constant in the overlap estimate absorbable.
  have hlarge (hsmall : logSize r ≤ c * Real.sqrt n) : 64 ≤ x := by
    have hsq := pow_le_pow_left₀ (zero_le_one.trans hlog) hsmall 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    apply (le_div_iff₀ hden_pos).mpr
    calc
      (64 : ℝ) * (8192 * logSize r ^ 2) ≤ (64 * 8192) * (c ^ 2 * n) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = ((64 * 8192) * c ^ 2) * n := by ring
      _ ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) (by norm_num [c])
  by_cases hx : 1 ≤ x
  · let k : ℕ := ⌊x⌋₊
    have hk : 1 ≤ k := (Nat.one_le_floor_iff x).mpr hx
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkx : (k : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
    have hxk : x / 2 ≤ (k : ℝ) := by
      have hfloor : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith only [hfloor, hk']
    have hkn : (k : ℝ) ≤ n := hkx.trans (div_le_self (Nat.cast_nonneg n) hden)
    have hsq : (((32 * k : ℕ) : ℝ) * logSize r) ^ 2 ≤ (k : ℝ) * n / 8 := calc
      _ = ((k : ℝ) / 8) * ((k : ℝ) * (8192 * logSize r ^ 2)) := by push_cast; ring
      _ ≤ ((k : ℝ) / 8) * n :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mp hkx) (by positivity)
      _ = _ := by ring
    have hb := corr_of_budget hr (zero_lt_one.trans_le hk') hkn hsign
      (amplify n r k f hr hk hsign hprank) hsq
    have hdecay : |corr f| ≤ (2 : ℝ) ^ (1 / 2 - x / 64) :=
      hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxk, hk']))
    constructor
    · exact hdecay.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx]))
    · intro hsmall
      exact hdecay.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlarge hsmall]))
  · have hx' : x < 1 := lt_of_not_ge hx
    constructor
    · calc
        |corr f| ≤ 1 := htrivial
        _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx'])
    · intro hsmall
      linarith only [hx', hlarge hsmall]

end WalshRank

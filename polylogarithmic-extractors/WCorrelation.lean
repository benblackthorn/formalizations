module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the omitted declarations and changes to headings. -/

public import WalshRank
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

end WalshRank

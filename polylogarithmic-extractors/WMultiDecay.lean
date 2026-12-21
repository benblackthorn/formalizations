module

public import WalshRank
import WCorrelation
import WGWeights
import WSign

/-! # Estimate the whole product at the final precision -/

public section
noncomputable section

namespace WalshRank.Product

/-- Approximate the product once at error `2⁻ᵏ`, taking `k` from the overlap cutoff.
The number of factors contributes additively to the exponent. -/
theorem product_decay {n r t : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    {F : Table n} (hs : IsSign F)
    (hf : ∀ k : ℕ, PRank F ((2 * r) ^ (66 * (2 * t + k))) ((2 : ℝ) ^ k)⁻¹)
    (u v : Word n → ℝ) (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    |corr (fun x y => u x * v y * F x y)| ≤
      (2 : ℝ) ^ ((t : ℝ) - (1 / 16777216 : ℝ) * n / logSize r ^ 2) := by
  let h : ℝ := n / (262144 * logSize r ^ 2)
  let k : ℕ := ⌊h⌋₊
  have hexp : (1 / 16777216 : ℝ) * n / logSize r ^ 2 = h / 64 := by
    dsimp only [h]
    rw [div_mul_eq_div_div_swap]
    ring
  rw [hexp]
  refine Gates.weighted_bound ?_ hs (hf k) u v hu hv
  intro g hsg hpr
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  by_cases large : 2 * (t : ℝ) ≤ h
  · have htk : 2 * t ≤ k := Nat.le_floor (by exact_mod_cast large)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkx : (k : ℝ) ≤ h := Nat.floor_le (by linarith only [ht', large])
    have hh : h < (k : ℝ) + 1 := Nat.lt_floor_add_one h
    have hhalf : h / 2 ≤ (k : ℝ) := by linarith only [hh, hk']
    have hlog : 1 ≤ (logSize r) ^ 2 := one_le_pow₀ (one_le_logSize hr)
    have hden : (1 : ℝ) ≤ 262144 * logSize r ^ 2 := by linarith only [hlog]
    have hkn := hkx.trans (div_le_self (Nat.cast_nonneg n) hden)
    have hrk : ((66 * (2 * t + k) : ℕ) : ℝ) ≤ 132 * (k : ℝ) := by
      exact_mod_cast (show 66 * (2 * t + k) ≤ 132 * k by omega)
    have hbound := (le_div_iff₀ (zero_lt_one.trans_le hden)).mp hkx
    have hl := zero_le_one.trans (one_le_logSize hr)
    have hsq : (((66 * (2 * t + k) : ℕ) : ℝ) * logSize r) ^ 2 ≤ (k : ℝ) * n / 8 := calc
      _ ≤ (132 * (k : ℝ) * logSize r) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hl) (mul_le_mul_of_nonneg_right hrk hl) 2
      _ ≤ ((k : ℝ) / 8) * ((k : ℝ) * (262144 * logSize r ^ 2)) := by
        nlinarith only [sq_nonneg ((k : ℝ) * logSize r)]
      _ ≤ (k : ℝ) / 8 * n := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
    apply (corr_of_budget hr (zero_lt_one.trans_le hk') hkn hsg hpr hsq).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhalf, ht', hk'])
  · calc
      |corr g| ≤ 1 := (sign_overlap n g hsg).2.2
      _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [large, ht'])

end WalshRank.Product

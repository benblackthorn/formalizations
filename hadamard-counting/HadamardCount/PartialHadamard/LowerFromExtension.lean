/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Lower
import HadamardCount.PartialHadamard.Survival.FromExtension
import HadamardCount.PartialHadamard.Survival.SupportedNetsExist

/-!
# The lower bound of Theorem 4.4(2) from the conclusions of Lemma 4.2

Given the conclusions of Lemma 4.2 for good matrices, the nets `𝒩_S` of Section 4.2
(`HadamardCount.PartialHadamard.Survival.SupportedNetsExist`) and Lemma 4.3
(`HadamardCount.PartialHadamard.Survival.FromExtension`) give constants
`0 < c_* < 2 log 2` and `C_* > 0` with the lower bound of Theorem 4.4(2).
-/

public section

namespace HadamardCount.PartialHadamard

/-- The lower bound of Theorem 4.4(2) from the conclusions of Lemma 4.2. Let `c > 0` and
`C ≥ 0`. For each `n ≥ n₁`, `4 ∣ n` and `1 ≤ t ≤ c n / log n`, suppose that the
following bounds hold for every choice of `SupportedNets n t`. The lower bounds
`L_k = extensionLowerBound C n k` are positive for `1 ≤ k ≤ t`. Each good matrix that
the row process reaches at those heights satisfies the extension count and both
moment bounds. Then there are `0 < c_* < 2 log 2`
and `C_* > 0` with
`H(t, n) ≥ 2^(tn - t(t - 1)/4 · log₂(πn/8) - C_*(t + t³/n))` whenever `4 ∣ n` and
`1 ≤ t ≤ c_* n / log n`. -/
theorem partial_hadamard_count_lower_of_extension
    (c C : ℝ) (n₁ : ℕ) (hc : 0 < c) (hC : 0 ≤ C)
    (extension : ∀ n t : ℕ, n₁ ≤ n → 4 ∣ n → 1 ≤ t →
      (t : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) →
      ∀ nets : SupportedNets n t, ProcessExtensionHypotheses nets (extensionLowerBound C n)) :
    ∃ cₛ Cₛ : ℝ, 0 < cₛ ∧ cₛ < 2 * Real.log 2 ∧ 0 < Cₛ ∧
      ∀ n t : ℕ, 4 ∣ n → 1 ≤ t → (t : ℝ) ≤ cₛ * (n : ℝ) / Real.log (n : ℝ) →
        (2 : ℝ)^((t : ℝ) * (n : ℝ) -
          ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
          Cₛ * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤
            (partialHadamardCount t n : ℝ) := by
  let N := max n₁ columnThreshold
  let cₛ := min c (min cStar (1 / ((N : ℝ) + 1)))
  let Cₛ := (Real.log (25 / 6) + Real.log 2 + C) / Real.log 2
  have hl₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hCₛ : 0 < Cₛ := by
    have hp : 0 < Real.log (25 / 6 : ℝ) := Real.log_pos (by norm_num)
    dsimp [Cₛ]
    positivity
  have hcₛ : 0 < cₛ := by
    apply lt_min hc
    apply lt_min (by norm_num [cStar])
    positivity
  have hcₛ₁ : cₛ ≤ c := min_le_left _ _
  have hcₛ₂ : cₛ ≤ cStar := (min_le_right _ _).trans (min_le_left _ _)
  have hcₛ₃ : cₛ ≤ 1 / ((N : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hcₛ₄ : cₛ < 2 * Real.log 2 := by
    have h := log_nat_ge_half_of_two_le (n := 2) le_rfl
    norm_num [cStar] at hcₛ₂
    norm_num at h
    linarith
  refine ⟨cₛ, Cₛ, hcₛ, hcₛ₄, hCₛ, ?_⟩
  intro n t h₄ ht hheight
  have hn0 : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    have hz : cₛ * (n : ℝ) / Real.log (n : ℝ) = 0 := by simp [he]
    have htp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    linarith
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn0 h₄
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlg := log_nat_ge_half_of_two_le (show 2 ≤ n by omega)
  have hlog : 0 < Real.log (n : ℝ) := by linarith
  by_cases ht₁ : t = 1
  · subst t
    rw [partialHadamardCount_one, Nat.cast_pow,
      show (((2 : ℕ) : ℝ)) = 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) n]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    norm_num
    have hp := mul_nonneg hCₛ.le (show (0 : ℝ) ≤ 1 + (n : ℝ)⁻¹ by positivity)
    linarith
  · have ht₂ : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have htpos : 0 < t := by omega
    have hN : N ≤ n := by
      by_contra! hh
      have hh' : (n : ℝ) < N := by exact_mod_cast hh
      have ha := (le_div_iff₀ hlog).1 hheight
      have hb := ha.trans (mul_le_mul_of_nonneg_right hcₛ₃ hnr.le)
      have hcl : (1 : ℝ) ≤ (t : ℝ) * Real.log (n : ℝ) := by
        have h' := mul_le_mul ht₂ hlg (by norm_num : (0 : ℝ) ≤ 1/2)
          (Nat.cast_nonneg (α := ℝ) t)
        norm_num at h'
        exact h'
      have hd := hcl.trans hb
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (N : ℝ) + 1)] at hd
      linarith
    let nets := supportedNetsExist n t
    have hE : (t : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) :=
      hheight.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcₛ₁ hnr.le)
        hlog.le)
    let ext := extension n t ((le_max_left _ _).trans hN) h₄ ht hE nets
    have hs := stopped_process_survival_of_extension
      ((le_max_right _ _).trans hN)
      (hheight.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcₛ₂ hnr.le)
        hlog.le))
      nets (extensionLowerBound C n) ext
    have hsurv : (1 / 2 : ℝ) ≤
      surviving (rowProcess nets).stopped t :=
      by linarith
    exact exponent_lower_of_product hn0 htpos hC
      (product_lower_of_process hn0 htpos C nets ext hsurv)

end HadamardCount.PartialHadamard

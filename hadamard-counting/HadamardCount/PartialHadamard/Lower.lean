/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.PartialHadamard
public import HadamardCount.PartialHadamard.Survival.SurvivalMain
import HadamardCount.PartialHadamard.Core
public import HadamardCount.PartialHadamard.Normalize
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import HadamardCount.PartialHadamard.Survival.UniformRowProcess

/-!
# The lower bound of Theorem 4.4(2) from the row process

Let `n, t > 0` and assume the extension-count bounds `L_k` of Lemma 4.2(1)
along the stopped row process. If survival to height `t` has probability at least
`1/2`, then `H(t, n) ≥ (1/2) 2^n ∏_{k<t} L_k`. For `C ≥ 0` in these bounds,
summing their logarithms gives the exponent bound of Theorem 4.4(2).
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The bound `L_k = (6/25) 2^n (8/(πn))^(k/2) e^(-Ck²/n)` of Lemma 4.2(1) for `k ≥ 1`, and
`L_0 = 1`, since the first row `1_n` is fixed. -/
@[expose]
noncomputable def extensionLowerBound (C : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then 1 else
    (6 / 25 : ℝ) * (2 : ℝ)^n * (8 / (Real.pi * (n : ℝ)))^((k : ℝ)/2) *
      Real.exp (-C * (k : ℝ)^2 / (n : ℝ))

theorem extensionLowerBound_pos (C : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < extensionLowerBound C n k := by
  unfold extensionLowerBound
  split_ifs
  · norm_num
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity

/-- The matrices that survive to height `t` lie in `𝓗(t, n)` and have first row `1_n`. -/
theorem process_alive_card_le_normalized {n t : ℕ} (ht : 0 < t)
    (nets : SupportedNets n t) :
    (aliveFinset (rowProcess nets).stopped t).card ≤
      (normalizedFinset t n ht).card := by
  let K := (rowProcess nets).stopped
  let e : Path (Row n) t ↪ Matrix (Fin t) (Fin n) ℤ :=
    ⟨matrixOfWords, matrixOfWords_injective⟩
  have hm : (aliveFinset K t).map e ⊆ normalizedFinset t n ht := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hA
    have hl : processContinues nets t p := (mem_aliveFinset K t p).1 hp
    have hv := (hl.resolve_left (by omega)).2.1
    exact (mem_normalizedFinset ht).2 ⟨hv.1, hv.2 ht⟩
  calc
    (aliveFinset K t).card = ((aliveFinset K t).map e).card := (Finset.card_map e).symm
    _ ≤ _ := Finset.card_le_card hm

/-- Let `n, t > 0` and assume the extension-count bounds `L_k` along the stopped row
process. If survival to height `t` has probability at least `1/2`, then
`H(t, n) ≥ (1/2) 2^n ∏_{k<t} L_k`. Each surviving matrix has probability at most
`∏_{k<t} L_k⁻¹`, and column signs multiply the number with first row `1_n` by `2^n`. -/
theorem product_lower_of_process {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (C : ℝ) (nets : SupportedNets n t)
    (ext : ProcessExtensionHypotheses nets (extensionLowerBound C n))
    (hSurv : (1 / 2 : ℝ) ≤
      surviving (rowProcess nets).stopped t) :
    (1 / 2 : ℝ) * (2 : ℝ)^n * (∏ k ∈ Finset.range t, extensionLowerBound C n k) ≤
      (partialHadamardCount t n : ℝ) := by
  let L := extensionLowerBound C n
  let U := rowProcess nets
  let K := U.stopped
  have hbound : ∀ k < t, ∀ p : Path (Row n) k,
      U.alive k p → L k ≤ ((U.choices k p).card : ℝ) := by
    intro k hk p hp
    by_cases h : k = 0
    · subst k
      simp [U, L, rowProcess, processChoices, extensionLowerBound]
    · have hv : processContinues nets k p := hp
      obtain ⟨ht', hv', hg'⟩ := hv.resolve_left h
      simpa [U, rowProcess, processChoices, h, extensionCount] using
        ext.lower k p (by omega) ht' hv' hg'
  have hp0 : 0 ≤ ∏ k ∈ Finset.range t, L k :=
    Finset.prod_nonneg (fun _ _ => (extensionLowerBound_pos C hn _).le)
  have ha : surviving K t * (∏ k ∈ Finset.range t, L k) ≤ ((aliveFinset K t).card : ℝ) :=
    surviving_mul_extension_product_le_card U t L (fun k _ => extensionLowerBound_pos C hn k) hbound
  have hcard : ((aliveFinset K t).card : ℝ) ≤ ((normalizedFinset t n ht).card : ℝ) := by
    exact_mod_cast process_alive_card_le_normalized ht nets
  have hcounts := le_trans (mul_le_mul_of_nonneg_right hSurv hp0) (ha.trans hcard)
  rw [partialHadamardCount_eq_normalized ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (1 / 2 : ℝ) * (2 : ℝ)^n * (∏ k ∈ Finset.range t, L k) =
        ((1 / 2 : ℝ) * (∏ k ∈ Finset.range t, L k)) * (2 : ℝ)^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcounts (by positivity)

private theorem sum_cast_range (t : ℕ) :
    (∑ k ∈ Finset.range t, (k : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_sq_cast_range_le (t : ℕ) :
    (∑ k ∈ Finset.range t, (k : ℝ)^2) ≤ (t : ℝ)^3 := by
  calc
    (∑ k ∈ Finset.range t, (k : ℝ)^2) ≤ ∑ _ ∈ Finset.range t, (t : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have h : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _
    _ = _ := by simp [nsmul_eq_mul, pow_succ]; ring

private theorem sum_range_nonzero_constant (t : ℕ) (ht : 0 < t) (c : ℝ) :
    (∑ k ∈ Finset.range t, if k = 0 then (0 : ℝ) else c) = ((t : ℝ) - 1) * c := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases h0 : t = 0
    · subst t
      simp
    · rw [ih (by omega), ite_eq_right h0, Nat.cast_succ]
      ring

theorem extensionLowerBound_log (C : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log (extensionLowerBound C n k) =
      (if k = 0 then 0 else (n : ℝ) * Real.log 2 - Real.log (25 / 6)) -
      (k : ℝ)/2 * Real.log (Real.pi * (n : ℝ) / 8) -
      C / (n : ℝ) * (k : ℝ)^2 := by
  by_cases hk : k = 0
  · subst k
    simp [extensionLowerBound]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : 0 < (8 / (Real.pi * (n : ℝ))) := by positivity
    have hr : Real.log (8 / (Real.pi * (n : ℝ))) = -Real.log (Real.pi * (n : ℝ) / 8) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [Real.pi_ne_zero, hn'.ne']
    have hc : Real.log (6 / 25) = -Real.log (25 / 6) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    simp only [extensionLowerBound, ite_eq_right hk]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_rpow hp _, Real.log_pow, hr, hc]
    ring

/-- For `n, t > 0` and `C ≥ 0`, the bound `(1/2) 2^n ∏_{k<t} L_k ≤ H(t, n)`
gives the lower bound of Theorem 4.4(2) with `C_* = (log(25/6) + log 2 + C) / log 2`. -/
theorem exponent_lower_of_product {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {C : ℝ} (hC : 0 ≤ C)
    (hprod : (1 / 2 : ℝ) * (2 : ℝ)^n * (∏ k ∈ Finset.range t, extensionLowerBound C n k) ≤
      (partialHadamardCount t n : ℝ)) :
    (2 : ℝ)^((t : ℝ) * (n : ℝ) -
      ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
      ((Real.log (25 / 6) + Real.log 2 + C) / Real.log 2) *
        ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤ (partialHadamardCount t n : ℝ) := by
  let R : ℝ := (1 / 2 : ℝ) * (2 : ℝ)^n * (∏ k ∈ Finset.range t, extensionLowerBound C n k)
  have hP : 0 < ∏ k ∈ Finset.range t, extensionLowerBound C n k :=
    Finset.prod_pos (fun k _ => extensionLowerBound_pos C hn k)
  have hR : 0 < R := by dsimp [R]; positivity
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlogR : Real.log R =
      (t : ℝ) * (n : ℝ) * Real.log 2 -
      (t : ℝ) * ((t : ℝ) - 1) / 4 * Real.log (Real.pi * (n : ℝ) / 8) -
      (((t : ℝ) - 1) * Real.log (25 / 6) + Real.log 2) -
      C / (n : ℝ) * ∑ k ∈ Finset.range t, (k : ℝ)^2 := by
    dsimp [R]
    rw [Real.log_mul (by positivity) hP.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_prod (fun k _ => (extensionLowerBound_pos C hn k).ne')]
    have h : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hterm (k : ℕ) : (k : ℝ)/2 * Real.log (Real.pi * (n : ℝ) / 8) =
        (Real.log (Real.pi * (n : ℝ) / 8) / 2) * (k : ℝ) := by ring
    simp_rw [h, extensionLowerBound_log C hn, Finset.sum_sub_distrib, hterm, ← Finset.mul_sum]
    rw [sum_range_nonzero_constant t ht, sum_cast_range]
    ring
  apply le_trans _ hprod
  change _ ≤ R
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hR]
  apply Real.exp_le_exp.mpr
  rw [hlogR]
  let a := Real.log (25 / 6 : ℝ)
  let b := Real.log (2 : ℝ)
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hbin : 0 ≤ (t : ℝ)^3 / (n : ℝ) := by positivity
  have h1 : ((t : ℝ) - 1) * a ≤ (t : ℝ) * a := by linarith
  have h2 : b ≤ (t : ℝ) * b := by
    simpa using mul_le_mul_of_nonneg_right ht' hln2.le
  have h3 : C / (n : ℝ) * ∑ k ∈ Finset.range t, (k : ℝ)^2 ≤
    C * ((t : ℝ)^3 / (n : ℝ)) := by
    calc
      _ ≤ (C / (n : ℝ)) * (t : ℝ)^3 :=
        mul_le_mul_of_nonneg_left (sum_sq_cast_range_le t) (div_nonneg hC hn'.le)
      _ = _ := by ring
  have hbudget :
      (((t : ℝ) - 1) * a + b) + C / (n : ℝ) * ∑ k ∈ Finset.range t, (k : ℝ)^2 ≤
        (a + b + C) * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ)) := by
    nlinarith only [h1, h2, h3, mul_nonneg ha hbin, mul_nonneg hln2.le hbin,
      mul_nonneg hC (Nat.cast_nonneg (α := ℝ) t)]
  calc
    _ = (t : ℝ) * (n : ℝ) * b -
        (t : ℝ) * ((t : ℝ) - 1) / 4 * Real.log (Real.pi * (n : ℝ) / 8) -
        (a + b + C) * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ)) := by
      unfold Real.logb a b
      field_simp [hln2.ne']
    _ ≤ _ := by unfold a b at *; linarith

end HadamardCount.PartialHadamard

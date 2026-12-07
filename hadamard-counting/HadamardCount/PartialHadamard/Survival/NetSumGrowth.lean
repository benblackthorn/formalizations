/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.SurvivalMain
import HadamardCount.PartialHadamard.Core
import Mathlib.Order.Interval.Finset.Nat

/-!
# Step 1 of the proof of Lemma 4.3: one-step growth of the net sum

After the first row, appending a row `x` adds `β(x · v)²` to the exponent of the term
for each net vector `v`. Under the extension hypotheses of Lemma 4.2, one step
from a continuing path has expected net sum at most `2.2` times its current net sum
(`rowProcess_netSum_step`). The proof uses `E[e^(β(x·v)²)] ≤ 2.2` from Lemma 4.2(2).
At height one the net sum is `1`, and the weighted expression used at larger heights
evaluates to at most `1` on that first row.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

theorem netSumScore_snoc {k n : ℕ} (hk : 0 < k) (p : Path (Row n) k)
    (x : Row n) (v : Fin n → ℝ) :
    netSumScore (matrixOfWords (Fin.snoc p x)) v =
      netSumScore (matrixOfWords p) v + (extensionDot x v)^2 := by
  unfold netSumScore
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hk.ne', ite_false]
  unfold rowDot extensionDot
  simp

private theorem netSum_one_le {n t s : ℕ} (hn : 1 ≤ s)
    (nets : SupportedNets n t) (hs : s ≤ maxSupportSize n t) :
    (∑ S ∈ (netSumSupports n t).filter (fun S => S.card = s),
      (nets.points S).card * netSumWeight n t S.card) ≤ 1 / (maxSupportSize n t : ℝ) := by
  classical
  have hF : (netSumSupports n t).filter (fun S => S.card = s) =
      (Finset.univ : Finset (Fin n)).powersetCard s := by
    ext S
    constructor
    · intro hm
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, (Finset.mem_filter.mp hm).2⟩
    · intro hm
      have hc := (Finset.mem_powersetCard.mp hm).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), ?_⟩, hc⟩
      exact ⟨by simpa only [hc] using hn, by simpa only [hc] using hs⟩
  rw [hF]
  by_cases hsn : s ≤ n
  · have hchoose : (0 : ℝ) < (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos hsn
    have hM : (0 : ℝ) < (maxSupportSize n t : ℝ) := by
      exact_mod_cast (by omega : 0 < maxSupportSize n t)
    calc
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (nets.points S).card * netSumWeight n t S.card)
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (5 : ℝ)^s * netSumWeight n t s := by
        apply Finset.sum_le_sum
        intro S hS
        have h := (Finset.mem_powersetCard.1 hS).2
        rw [h]
        apply mul_le_mul_of_nonneg_right _ (netSumWeight_nonneg _ _ _)
        have hcard := nets.card_le S
        rw [h] at hcard
        exact_mod_cast hcard
      _ = _ := by
        simp [Finset.card_powersetCard, nsmul_eq_mul, netSumWeight]
        field_simp [hchoose.ne', hM.ne', (by positivity : (0 : ℝ) < (5 : ℝ)^s).ne']
  · have he : (Finset.univ : Finset (Fin n)).powersetCard s = ∅ := by
      apply Finset.card_eq_zero.1
      simp [Finset.card_powersetCard, Nat.choose_eq_zero_of_lt (lt_of_not_ge hsn)]
    simp [he]

/-- For a matrix with one row, the weighted sum `netSumAtDepth` is at most `1`, the value of
the net sum there. -/
theorem netSumAtDepth_first_le {n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin 1) (Fin n) ℤ) : netSumAtDepth nets A ≤ 1 := by
  classical
  have hc (v : Fin n → ℝ) : netSumScore A v = 0 := by
    simp [netSumScore]
  let D := Finset.Icc 1 (maxSupportSize n t)
  have hm : ∀ S ∈ netSumSupports n t, S.card ∈ D := by
    intro S hS
    exact Finset.mem_Icc.mpr (Finset.mem_filter.1 hS).2
  unfold netSumAtDepth
  simp_rw [hc, mul_zero, Real.exp_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    (∑ s ∈ D, ∑ S ∈ (netSumSupports n t).filter (fun S => S.card = s),
        (nets.points S).card * netSumWeight n t S.card) ≤
          ∑ _ ∈ D, (1 : ℝ) / (maxSupportSize n t : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      have h := Finset.mem_Icc.mp hs
      exact netSum_one_le h.1 nets h.2
    _ ≤ 1 := by
      by_cases h0 : maxSupportSize n t = 0
      · simp [D, h0]
      · simp [D, Nat.card_Icc, nsmul_eq_mul, h0]

theorem netSumAtDepth_le_netSum {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : netSumAtDepth nets A ≤ netSum nets A := by
  unfold netSum
  by_cases h : k = 1
  · subst k
    simpa using netSumAtDepth_first_le nets A
  · simp [h]

/-- One step of the row process from a matrix from which it continues multiplies the expected
weighted sum `netSumAtDepth` by at most `2.2`: Lemma 4.2(2) applies to each net vector, and
the weights are nonnegative. -/
theorem netSumAtDepth_one_step {n t k : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) (hk : 0 < k) (p : Path (Row n) k)
    (hp : processContinues nets k p) :
    (∑ x, (rowProcess nets).stopped.jump k p x *
        netSumAtDepth nets (matrixOfWords (Fin.snoc p x))) ≤
      netSumGrowth * netSumAtDepth nets (matrixOfWords p) := by
  let K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  obtain ⟨hkt, hv, hg⟩ := hp.resolve_left (by omega)
  have hbound (S : Finset (Fin n)) (v : Fin n → ℝ) (hv' : v ∈ nets.points S) :
      (∑ x, K.jump k p x * Real.exp (beta * (extensionDot x v)^2)) ≤ netSumGrowth := by
    rw [process_step_average nets hk p hp]
    have hu : squaredNorm v ≤ 1 := (nets.unit S v hv').1.le
    exact ext.square k p hk hkt hv hg v hu
  calc
    (∑ x, K.jump k p x * netSumAtDepth nets (matrixOfWords (Fin.snoc p x))) =
      ∑ S ∈ netSumSupports n t, ∑ v ∈ nets.points S,
        (netSumWeight n t S.card * Real.exp (beta * netSumScore (matrixOfWords p) v)) *
          ∑ x, K.jump k p x * Real.exp (beta * (extensionDot x v)^2) := by
      simp_rw [netSumAtDepth, netSumScore_snoc hk, mul_add, Real.exp_add, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ S ∈ netSumSupports n t, ∑ v ∈ nets.points S,
        (netSumWeight n t S.card * Real.exp (beta * netSumScore (matrixOfWords p) v)) *
          netSumGrowth := by
      apply Finset.sum_le_sum
      intro S _
      apply Finset.sum_le_sum
      intro v hv'
      exact mul_le_mul_of_nonneg_left (hbound S v hv')
        (mul_nonneg (netSumWeight_nonneg _ _ _) (Real.exp_nonneg _))
    _ = _ := by simp_rw [netSumAtDepth, Finset.mul_sum, mul_comm netSumGrowth]

/-- The net sum along the row process grows by at most the factor `2.2` in expectation at
each step from a sequence where the process continues, and the process puts no mass
beyond a sequence where it stops. -/
theorem rowProcess_netSum_step {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) (k : ℕ) (p : Path (Row n) k) :
    (∑ x, (rowProcess nets).stopped.jump k p x *
      processNetSum nets (k + 1) (Fin.snoc p x)) ≤
        restrict ((rowProcess nets).stopped.alive k p)
          (netSumGrowth * processNetSum nets k p) := by
  let K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  change (∑ x, K.jump k p x * processNetSum nets (k + 1) (Fin.snoc p x)) ≤
    restrict (K.alive k p) (netSumGrowth * processNetSum nets k p)
  by_cases ha : K.alive k p
  · rw [restrict_of_true ha]
    by_cases hk : k = 0
    · subst k
      simp only [processNetSum, ite_true, Nat.zero_add, one_ne_zero, ite_false,
        netSum_one, mul_one, hK.total, restrict_of_true ha]
      norm_num [netSumGrowth]
    · have hk' : 0 < k := by omega
      have hs : k + 1 ≠ 1 := by omega
      simp only [processNetSum, hk, ite_false, Nat.succ_ne_zero, netSum, hs]
      apply (netSumAtDepth_one_step nets L ext hk' p ha).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num [netSumGrowth])
      exact netSumAtDepth_le_netSum nets _
  · rw [restrict_of_false ha]
    simp [jump_eq_zero_of_dead K hK ha]

end HadamardCount.PartialHadamard

/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.StoppedProcess
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Step 1 of the proof of Lemma 4.3: stopping at a threshold

Let `T > 0`, `g ≥ 1` and `U ≥ 0` on the sequences of a valid stopped process. At every
continuing sequence, assume `U ≤ T` and, through height `t`, that the next expected value of
`U` is at most `g` times its current value. Then the total mass of sequences with `U > T`,
summed over heights `0` through `t`, is at most `g^t / T` times the initial expectation of `U`.
For `g ≥ 1` and `T = exp((log g + 1) max(t, 10))`, the factor `g^t / T` is at most `e^(-10)`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- The mass of the sequences of length `k` with `U > T`. -/
@[expose]
noncomputable def thresholdMass (K : StoppedProcess α)
    (U : (k : ℕ) → Path α k → ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  ∑ p, restrict (T < U k p) (mass K k p)

private noncomputable def discardedMoment (K : StoppedProcess α)
    (U : (k : ℕ) → Path α k → ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  ∑ p, restrict (T < U k p) (mass K k p * U k p)

/-- For a valid stopped process, take `T > 0`, `g ≥ 1` and `U ≥ 0`. Assume `U ≤ T` at every
continuing sequence. At every such sequence of height `k ≤ t`, assume the next expected
value of `U` is at most `g` times its current value. The total mass of sequences with
`U > T`, summed over heights `0` through `t`, is at most `g^t / T` times the initial
expectation of `U`. -/
theorem netSum_threshold_bound (K : StoppedProcess α) (hK : K.Valid)
    (U : (k : ℕ) → Path α k → ℝ) (T g : ℝ) (hT : 0 < T) (hg : 1 ≤ g)
    (t : ℕ) (hU : ∀ k p, 0 ≤ U k p)
    (hAlive : ∀ k p, K.alive k p → U k p ≤ T)
    (hGrowth : ∀ k : ℕ, k ≤ t → ∀ p : Path α k,
      (∑ x, K.jump k p x * U (k + 1) (Fin.snoc p x)) ≤
        restrict (K.alive k p) (g * U k p)) :
    (∑ k ∈ Finset.range (t + 1), thresholdMass K U T k) ≤
      (g^t / T) * expectation K 0 (U 0) := by
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  let P : ℕ → ℝ := fun k => expectation K k (U k) / g^k
  let D : ℕ → ℝ := fun k => discardedMoment K U T k / g^k
  have hP (k : ℕ) : 0 ≤ P k :=
    div_nonneg (expectation_nonneg K hK k (U k) (hU k)) (pow_nonneg hg0.le _)
  have hstep (k : ℕ) (hk : k ≤ t) : P (k + 1) + D k ≤ P k := by
    have hlocal (p : Path α k) :
        (∑ x, K.jump k p x * U (k + 1) (Fin.snoc p x)) +
          g * restrict (T < U k p) (U k p) ≤ g * U k p := by
      by_cases ha : K.alive k p
      · have hcut : ¬ (T < U k p) := not_lt_of_ge (hAlive k p ha)
        simpa [ha, hcut] using hGrowth k hk p
      · have hzero : (∑ x, K.jump k p x * U (k + 1) (Fin.snoc p x)) ≤ 0 :=
          by simpa [ha] using hGrowth k hk p
        have he := mul_le_mul_of_nonneg_left
          (restrict_le_self (P := T < U k p) (hU k p)) hg0.le
        linarith
    have hcombine :
        expectation K (k + 1) (U (k + 1)) + g * discardedMoment K U T k ≤
          g * expectation K k (U k) := by
      rw [expectation_succ]
      unfold discardedMoment expectation
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p _ => ?_)
      have h := mul_le_mul_of_nonneg_left (hlocal p) (mass_nonneg K hK k p)
      by_cases hcut : T < U k p
      · simpa only [restrict_of_true hcut, mul_add, mul_assoc, mul_left_comm, mul_comm] using h
      · simpa only [restrict_of_false hcut, mul_zero, add_zero, mul_assoc, mul_left_comm,
          mul_comm] using h
    have hpow : 0 < g^k := pow_pos hg0 k
    change expectation K (k + 1) (U (k + 1)) / g^(k+1) +
      discardedMoment K U T k / g^k ≤ expectation K k (U k) / g^k
    rw [pow_succ]
    calc
      expectation K (k + 1) (U (k + 1)) / (g^k * g) +
          discardedMoment K U T k / g^k =
          (expectation K (k + 1) (U (k + 1)) + g * discardedMoment K U T k) /
            (g^k * g) := by field_simp [hpow.ne', hg0.ne']
      _ ≤ (g * expectation K k (U k)) / (g^k * g) :=
        div_le_div_of_nonneg_right hcombine (mul_nonneg hpow.le hg0.le)
      _ = expectation K k (U k) / g^k := by field_simp [hpow.ne', hg0.ne']
  have htel : ∀ j : ℕ, j ≤ t + 1 → P j + ∑ k ∈ Finset.range j, D k ≤ P 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      have hjt : j ≤ t := by omega
      linarith [hstep j hjt, ih (by omega)]
  have hsumD : (∑ k ∈ Finset.range (t + 1), D k) ≤ expectation K 0 (U 0) := by
    have h := htel (t + 1) le_rfl
    have hP0 : P 0 = expectation K 0 (U 0) := by simp [P]
    linarith [hP (t + 1)]
  have hcutStep (k : ℕ) (hk : k ≤ t) : thresholdMass K U T k ≤ (g^t / T) * D k := by
    have hpow : 0 < g^k := pow_pos hg0 k
    have hmono : g^k ≤ g^t := pow_le_pow_right₀ hg hk
    simp only [thresholdMass, D, discardedMoment, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum (fun p _ => ?_)
    by_cases hcut : T < U k p
    · simp only [restrict_of_true hcut]
      have hE : 0 ≤ U k p := hU k p
      have hM : 0 ≤ mass K k p := mass_nonneg K hK k p
      have h1 : mass K k p ≤ mass K k p * U k p / T := by
        apply (le_div_iff₀ hT).2
        exact mul_le_mul_of_nonneg_left hcut.le hM
      have h2 : 1 ≤ g^t / g^k := (one_le_div hpow).2 hmono
      have hnon : 0 ≤ mass K k p * U k p / T := div_nonneg (mul_nonneg hM hE) hT.le
      calc
        mass K k p ≤ mass K k p * U k p / T := h1
        _ ≤ (g^t / g^k) * (mass K k p * U k p / T) := by
          simpa using mul_le_mul_of_nonneg_right h2 hnon
        _ = (g^t / T) * (mass K k p * U k p / g^k) := by ring
    · simp [hcut]
  calc
    (∑ k ∈ Finset.range (t + 1), thresholdMass K U T k) ≤
        ∑ k ∈ Finset.range (t + 1), (g^t / T) * D k :=
      Finset.sum_le_sum (fun k hk => hcutStep k (by
        have h := Finset.mem_range.mp hk
        omega))
    _ = (g^t / T) * ∑ k ∈ Finset.range (t + 1), D k := (Finset.mul_sum _ _ _).symm
    _ ≤ (g^t / T) * expectation K 0 (U 0) :=
      mul_le_mul_of_nonneg_left hsumD (by positivity)

/-- `g^t / exp((log g + 1) max(t, 10)) ≤ e^(-10)` for `g ≥ 1`. -/
theorem netSum_growth_over_threshold (g : ℝ) (hg : 1 ≤ g) (t : ℕ) :
    g^t / Real.exp ((Real.log g + 1) * (((max t 10) : ℕ) : ℝ)) ≤ Real.exp (-10) := by
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hl : 0 ≤ Real.log g := Real.log_nonneg hg
  have ht : (t : ℝ) ≤ (((max t 10) : ℕ) : ℝ) := by exact_mod_cast le_max_left t 10
  have h10 : (10 : ℝ) ≤ (((max t 10) : ℕ) : ℝ) := by exact_mod_cast le_max_right t 10
  have ht' : (t : ℝ) * Real.log g ≤ (((max t 10) : ℕ) : ℝ) * Real.log g :=
    mul_le_mul_of_nonneg_right ht hl
  have he : g^t = Real.exp ((t : ℝ) * Real.log g) := by
    rw [Real.exp_nat_mul, Real.exp_log hg0]
  rw [he, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith

end HadamardCount.PartialHadamard

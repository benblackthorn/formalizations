/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Survival.PhaseIteration
public import HadamardCount.PartialHadamard.Process
import HadamardCount.PartialHadamard.Core
import HadamardCount.PartialHadamard.Survival.VoronoiPhase

/-!
# Step 3 of the proof of Lemma 4.3: the bound at one point

Assume `ProcessExtensionHypotheses nets L`, `k ≥ 1` and `θ ∈ 𝓕_k`. The total mass of
height-`k` sequences with `Ψ_k(θ) < 6κ n min(‖θ‖², 1)` is at most
`(k + 1) 3^k e^(-7n/100000 · min(‖θ‖², 1))`. The proof recentres `θ` without changing the
phase sums and iterates the moment recursion from the first row `1_n`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

private theorem process_phaseMoment_one {n t : ℕ} (nets : SupportedNets n t) (θ : ℕ → ℝ) :
    phaseMoment (rowProcess nets).stopped θ 1 =
      Real.exp (-alphaZero * ((n : ℝ) * (Real.sin (θ 0))^2)) := by
  classical
  let K := (rowProcess nets).stopped
  have hJ (p : Path (Row n) 0) (x : Row n) :
      K.jump 0 p x = restrict (x = onesRow n) 1 := by
    unfold K rowProcess UniformRowProcess.stopped uniformJump processContinues processChoices
    simp [restrict]
  have hz (p : Path (Row n) 0) :
      prefixPhaseSum θ (Fin.snoc p (onesRow n)) = (n : ℝ) * (Real.sin (θ 0))^2 := by
    unfold prefixPhaseSum phaseSum columnPhase
    simp [onesRow, extensionSign, Fin.snoc_zero, nsmul_eq_mul]
  change expectation K (0 + 1) (fun p => Real.exp (-alphaZero * prefixPhaseSum θ p)) = _
  rw [expectation_succ]
  simp only [mass, one_mul, hJ]
  simp_rw [restrict, ite_mul, zero_mul, one_mul]
  simp [Finset.sum_ite_eq', hz]

private theorem process_phaseMoment_one_base {n t : ℕ} (nets : SupportedNets n t) (θ : ℕ → ℝ)
    (hθ : |θ 0| ≤ Real.pi / 2 + 1 / 8) :
    phaseMoment (rowProcess nets).stopped θ 1 ≤
      Real.exp (-(13 / 100000 : ℝ) * (n : ℝ) * phasePenalty θ 1) := by
  classical
  rw [process_phaseMoment_one nets θ]
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  apply Real.exp_le_exp.mpr
  by_cases hsm : |θ 0| ≤ 1 / 8
  · have h0 : ¬ ∃ j : ℕ, j < 1 ∧ 1 / 8 < |θ j| := by
      rintro ⟨j, hj, hj'⟩
      have h : j = 0 := by omega
      subst j
      exact not_lt_of_ge hsm hj'
    have hpen : phasePenalty θ 1 ≤ (θ 0)^2 := by
      rw [phasePenalty, ite_eq_right h0]
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
        min_le_left ((θ 0)^2) (1 : ℝ)
    have hs := sin_sq_near_zero_lower hsm
    have hm := mul_le_mul_of_nonneg_left hs hN
    have hpm := mul_le_mul_of_nonneg_left hpen hN
    unfold alphaZero
    nlinarith [mul_nonneg hN (sq_nonneg (θ 0))]
  · have hp : phasePenalty θ 1 = 1 := by
      simpa using phasePenalty_succ_large θ 0 (lt_of_not_ge hsm)
    rw [hp, mul_one]
    have hs := sin_sq_midrange_lower (le_of_lt (lt_of_not_ge hsm)) hθ
    have hmul := mul_le_mul_of_nonneg_left hs.le hN
    unfold alphaZero
    nlinarith

/-- Assume `ProcessExtensionHypotheses nets L`, `k ≥ 1` and `θ` in the Voronoi cell `𝓕_k`.
The mass of height-`k` sequences of the row process with `Ψ_k(θ) < 6κ n min(‖θ‖², 1)` is
at most `(k + 1) 3^k e^(-7n/100000 · min(‖θ‖², 1))`. -/
theorem rowProcess_pointwise_failure {n t k : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) (hk : 1 ≤ k) (θ : Fin k → ℝ)
    (hθ : θ ∈ voronoiCell k) :
    (∑ p, restrict (phaseSum (matrixOfWords p) θ < 6 * kappa * (n : ℝ) *
      min (squaredNorm θ) 1) (mass (rowProcess nets).stopped k p)) ≤
    ((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp
      (-(7 / 100000 : ℝ) * (n : ℝ) * min (squaredNorm θ) 1) := by
  classical
  let K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  let r := min (squaredNorm θ) 1
  obtain ⟨θ', hrec, hfirst, hmid, hall⟩ := voronoi_recenter (by omega) θ hθ
  let a : ℕ → ℝ := fun m => if h : m < k then θ' ⟨m, h⟩ else 0
  have ha (i : Fin k) : a i.val = θ' i := by simp [a, i.isLt]
  have ha0 : |a 0| ≤ Real.pi / 2 + 1 / 8 := by
    simpa [a, (show 0 < k by omega)] using hfirst
  have hmf : phaseMoment K a k ≤ ((k : ℝ) + 1) * (3 : ℝ)^k *
      Real.exp (-(13 / 100000 : ℝ) * (n : ℝ) * phasePenalty a k) := by
    apply phaseMoment_iterated (phaseMoment K a) a _ (Nat.cast_nonneg n) k hk
    · exact process_phaseMoment_one_base nets a ha0
    · intro m hm _ hsm
      exact phaseMoment_small K hK a hsm
        (fun p hp v hv => process_step_mgf nets L ext hm p hp v hv)
    · intro m hm hmk hsm
      have hupper : |a m| ≤ Real.pi / 2 - 1 / 8 := by
        have hm0 : m ≠ 0 := by omega
        simpa [a, hmk] using hmid ⟨m, hmk⟩ hm0
      exact phaseMoment_moderate K hK a hsm.le hupper
        (fun p hp v hv => process_step_mgf nets L ext hm p hp v hv)
  have hpen : r ≤ phasePenalty a k := by
    by_cases hlarge : ∃ j : ℕ, j < k ∧ 1 / 8 < |a j|
    · rw [phasePenalty, ite_eq_left hlarge]
      exact min_le_right _ _
    · have hAll (i : Fin k) : |θ' i| ≤ 1 / 8 := by
        rw [← ha i]
        exact le_of_not_gt (fun h => hlarge ⟨i.val, i.isLt, h⟩)
      have hsame := hall hAll
      have hsum : (∑ j ∈ Finset.range k, (a j)^2) = squaredNorm θ := by
        rw [← Fin.sum_univ_eq_sum_range]
        unfold squaredNorm
        exact Finset.sum_congr rfl (fun j _ => by rw [ha j, hsame])
      rw [phasePenalty, ite_eq_right hlarge, hsum]
  have hnorm (p : Path (Row n) k) : prefixPhaseSum a p = phaseSum (matrixOfWords p) θ := by
    change phaseSum (matrixOfWords p) (fun i => a i.val) = _
    have ht : (fun i : Fin k => a i.val) = θ' := funext ha
    rw [ht]
    exact hrec n (matrixOfWords p) (matrixOfWords_sign p)
  calc
    (∑ p, restrict (phaseSum (matrixOfWords p) θ < 6*kappa*(n:ℝ)*r) (mass K k p))
        = ∑ p, restrict (prefixPhaseSum a p < 6*kappa*(n:ℝ)*r) (mass K k p) := by simp [hnorm]
    _ ≤ Real.exp (alphaZero * (6*kappa*(n:ℝ)*r)) * phaseMoment K a k :=
      exponential_markov K hK k (prefixPhaseSum a) _ alphaZero (by norm_num [alphaZero])
    _ ≤ Real.exp (alphaZero * (6*kappa*(n:ℝ)*r)) *
        (((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ) *
          phasePenalty a k)) :=
      mul_le_mul_of_nonneg_left hmf (Real.exp_nonneg _)
    _ = (((k : ℝ) + 1) * (3 : ℝ)^k) *
        Real.exp (alphaZero * (6*kappa*(n:ℝ)*r) -
          (13 / 100000 : ℝ) * (n : ℝ) * phasePenalty a k) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      unfold alphaZero kappa
      have h := mul_le_mul_of_nonneg_left hpen (Nat.cast_nonneg (α := ℝ) n)
      nlinarith

end HadamardCount.PartialHadamard

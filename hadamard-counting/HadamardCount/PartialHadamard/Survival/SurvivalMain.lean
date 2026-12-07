/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Survival.GridFailure
public import HadamardCount.PartialHadamard.Survival.PhaseGrid
import HadamardCount.PartialHadamard.Good
public import HadamardCount.PartialHadamard.Process
public import HadamardCount.PartialHadamard.Survival.NetSumStopping
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 4.3 from the estimates of its three steps

The mass that the row process loses at height `k` splits into the mass of matrices over the
threshold of (I1) and the mass of matrices that satisfy (I1) but fail (I2). Step 1 bounds
the first by `e^(-10)` in total, and Steps 2 and 3 bound the second by `1/n³` at each
height, so `P(τ ≤ t) ≤ 1/2` (`stopped_process_survival_of_estimates`).
`ProcessSurvivalEstimates` lists the estimates that the three steps supply.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The net sum along the row process: `1` at height `0`, and the net sum of the matrix of the
rows otherwise. -/
@[expose]
noncomputable def processNetSum {n t : ℕ} (nets : SupportedNets n t) (k : ℕ)
    (p : Path (Row n) k) : ℝ :=
  if k = 0 then 1 else netSum nets (matrixOfWords p)

/-- The threshold `exp((log 2.2 + 1) max(t, 10))` of condition (I1). -/
@[expose]
noncomputable def netSumThreshold (t : ℕ) : ℝ :=
  Real.exp ((Real.log netSumGrowth + 1) * (((max t 10) : ℕ) : ℝ))

/-- At height `k ≥ 1`, the rows of `p` form a partial Hadamard matrix with first row `1_n` that
satisfies (I1) but not (I2). -/
@[expose]
def phaseOnlyFailure {n t : ℕ} (nets : SupportedNets n t) (k : ℕ)
    (p : Path (Row n) k) : Prop :=
  1 ≤ k ∧ processValid k p ∧ NetSumLe nets (matrixOfWords p) ∧ ¬ PhaseSumGe (matrixOfWords p)

/-- The mass at height `k` of the sequences that satisfy (I1) but fail (I2). -/
@[expose]
noncomputable def phaseFailureMass {n t : ℕ} (nets : SupportedNets n t)
    (K : StoppedProcess (Row n)) (k : ℕ) : ℝ :=
  ∑ p, restrict (phaseOnlyFailure nets k p) (mass K k p)

/-- The matrix `(1_nᵀ)` with one row satisfies (I2) on `𝓕_1`.
Its phase sum is `Ψ_1(θ) = n sin²θ ≥ κ n min(θ², 1)`. -/
theorem phaseSumGe_firstRow {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℤ)
    (ho : firstRowOnes (by decide) A) : PhaseSumGe A := by
  intro θ hθ
  have hv : |θ 0| ≤ Real.pi / 2 := voronoiCell_coordinate_bound hθ 0
  have hj := Real.mul_abs_le_abs_sin hv
  have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  have hcoef : (1 / 2 : ℝ) * |θ 0| ≤ |Real.sin (θ 0)| :=
    (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hj
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) * |θ 0|) hcoef 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  have hnorm : squaredNorm θ = (θ 0)^2 := by simp [squaredNorm]
  have hd : phaseSum A θ = (n : ℝ) * (Real.sin (θ 0))^2 := by
    have hrow (j : Fin n) : A 0 j = 1 := ho j
    simp [phaseSum, columnPhase, hrow, nsmul_eq_mul]
  rw [hnorm, hd]
  have hh : kappa * min ((θ 0)^2) 1 ≤ (Real.sin (θ 0))^2 := by
    unfold kappa
    have hmin : min ((θ 0)^2) 1 ≤ (θ 0)^2 := min_le_left _ _
    nlinarith [sq_nonneg (θ 0)]
  calc
    kappa * (n : ℝ) * min ((θ 0)^2) 1 =
        (n : ℝ) * (kappa * min ((θ 0)^2) 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)

/-- The estimates of the three steps of the proof of Lemma 4.3: the one-step growth of the net
sum (Step 1); the bound `1200² k log n / n ≤ 1` on the squared radius, and (I2) inside that
radius for matrices that satisfy (I1) (Step 2); and, at each `θ` of the region outside
it, a bound on the mass of the matrices with `Ψ_k(θ) < 6κ n min(‖θ‖², 1)` (Step 3).
`HadamardCount.PartialHadamard.Survival.FromExtension` derives them from the conclusions of
Lemma 4.2. -/
structure ProcessSurvivalEstimates {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) : Prop where
  netSum_step : ∀ k : ℕ, k ≤ t → ∀ p : Path (Row n) k,
    (∑ x, (rowProcess nets).stopped.jump k p x *
      processNetSum nets (k + 1) (Fin.snoc p x)) ≤
        restrict ((rowProcess nets).stopped.alive k p)
          (netSumGrowth * processNetSum nets k p)
  radius : ∀ k : ℕ, 2 ≤ k → k ≤ t → logRadiusSq n k ≤ 1
  near : ∀ k : ℕ, 2 ≤ k → k ≤ t → ∀ p : Path (Row n) k,
    processValid k p → NetSumLe nets (matrixOfWords p) → ∀ θ : Fin k → ℝ,
    θ ∈ voronoiCell k → squaredNorm θ < logRadiusSq n k →
      kappa * (n : ℝ) * min (squaredNorm θ) 1 ≤ phaseSum (matrixOfWords p) θ
  pointwise : ∀ k : ℕ, 2 ≤ k → k ≤ t → ∀ θ : Fin k → ℝ, OutsideLogRadius n θ →
    (∑ p, restrict (phaseSum (matrixOfWords p) θ < 6 * kappa * (n : ℝ) *
      min (squaredNorm θ) 1) (mass (rowProcess nets).stopped k p)) ≤
    ((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp
      (-(7 / 100000 : ℝ) * (n : ℝ) * min (squaredNorm θ) 1)

/-- At height `k ≤ t`, the mass that the row process loses is the mass over the threshold of
(I1) plus the mass that satisfies (I1) but fails (I2). -/
theorem rowProcess_loss_partition {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) (k : ℕ) (hk : k ≤ t) :
    lost (rowProcess nets).stopped k =
      thresholdMass (rowProcess nets).stopped (processNetSum nets) (netSumThreshold t) k +
        phaseFailureMass nets (rowProcess nets).stopped k := by
  set K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  unfold lost thresholdMass phaseFailureMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hz : k = 0
  · subst k
    have he : 1 ≤ netSumThreshold t := by
      apply Real.one_le_exp
      have hl : 0 ≤ Real.log netSumGrowth := Real.log_nonneg (by norm_num [netSumGrowth])
      positivity
    have hc : K.alive 0 p := Or.inl rfl
    simp [hc, processNetSum, not_lt_of_ge he, phaseOnlyFailure]
  · have hk0 : 0 < k := by omega
    by_cases hp : 0 < mass K k p
    · have hv : processValid k p := process_valid_of_positive_mass nets hk0 p hp
      by_cases he : NetSumLe nets (matrixOfWords p) <;> by_cases hg : PhaseSumGe (matrixOfWords p)
      · have hd : ¬ netSumThreshold t < processNetSum nets k p := by
          simpa [netSumThreshold, processNetSum, hz, NetSumLe] using not_lt_of_ge he
        have ha : K.alive k p := Or.inr ⟨hk, hv, he, hg⟩
        simp [hd, ha, phaseOnlyFailure, hg]
      · have hd : ¬ netSumThreshold t < processNetSum nets k p := by
          simpa [netSumThreshold, processNetSum, hz, NetSumLe] using not_lt_of_ge he
        have ha : ¬ K.alive k p := by
          intro h
          exact hg (h.resolve_left hz).2.2.2
        simp [hd, ha, phaseOnlyFailure, hv, he, hg, (show 1 ≤ k by omega)]
      · have hd : netSumThreshold t < processNetSum nets k p := by
          simpa [netSumThreshold, processNetSum, hz, NetSumLe] using lt_of_not_ge he
        have ha : ¬ K.alive k p := by
          intro h
          exact he (h.resolve_left hz).2.2.1
        simp [hd, ha, phaseOnlyFailure, he]
      · have hd : netSumThreshold t < processNetSum nets k p := by
          simpa [netSumThreshold, processNetSum, hz, NetSumLe] using lt_of_not_ge he
        have ha : ¬ K.alive k p := by
          intro h
          exact he (h.resolve_left hz).2.2.1
        simp [hd, ha, phaseOnlyFailure, he]
    · have hm : mass K k p = 0 := le_antisymm (le_of_not_gt hp) (mass_nonneg K hK k p)
      simp [hm, restrict]

/-- Steps 2 and 3 of the proof of Lemma 4.3: at each height `k ≤ t`, the mass of the matrices
that satisfy (I1) but fail (I2) is at most `1/n³`. -/
theorem phaseFailureMass_le {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (ext : ProcessExtensionHypotheses nets L) (h : ProcessSurvivalEstimates nets L ext)
    (hn : 3 ≤ n) (k : ℕ) (hk : k ≤ t) :
    phaseFailureMass nets (rowProcess nets).stopped k ≤ 1 / (n : ℝ)^3 := by
  let K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  by_cases h2 : 2 ≤ k
  · have hc : (∑ p, restrict (phaseOnlyFailure nets k p) (mass K k p)) ≤
        ∑ θ ∈ gridCenters n k,
          ∑ p, restrict (phaseSum (matrixOfWords p) θ < 6 * kappa * (n : ℝ) *
            min (squaredNorm θ) 1) (mass K k p) := by
      apply finite_union_bound K hK
      intro p hp'
      obtain ⟨_, hv, he, hbad⟩ := hp'
      unfold PhaseSumGe at hbad
      push Not at hbad
      obtain ⟨θ, hvθ, hbad⟩ := hbad
      have hrad : logRadiusSq n k ≤ squaredNorm θ :=
        le_of_not_gt (fun hc => hbad.not_ge (h.near k h2 hk p hv he θ hvθ hc))
      exact failure_has_gridCenter (by omega) (h.radius k h2 hk) hv.1.1 ⟨hvθ, hrad⟩ hbad
    let B : ℝ := ((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp
      (-(7 / 100000 : ℝ) * (n : ℝ) * logRadiusSq n k)
    calc
      phaseFailureMass nets K k ≤ _ := hc
      _ ≤ ∑ _ ∈ gridCenters n k, B := by
        apply Finset.sum_le_sum
        intro θ hθ
        have hθ' := gridCenters_sub hθ
        apply (h.pointwise k h2 hk θ hθ').trans
        unfold B
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hh := le_min hθ'.2 (h.radius k h2 hk)
        nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]
      _ = ((gridCenters n k).card : ℝ) * B := by simp [nsmul_eq_mul]
      _ ≤ _ := gridCenters_card_times_failure hn (by omega) _ le_rfl
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp [phaseFailureMass, phaseOnlyFailure]
    · have ha (p : Path (Row n) 1) : ¬ phaseOnlyFailure nets 1 p := by
        intro hs
        exact hs.2.2.2 (phaseSumGe_firstRow (matrixOfWords p) (hs.2.1.2 (by decide)))
      simp [phaseFailureMass, ha]

/-- Lemma 4.3 from the estimates of its three steps: for `n ≥ 3` and `t ≤ n`, the probability
`1 - surviving` that the row process stops by height `t` is at most `1/2`. -/
theorem stopped_process_survival_of_estimates {n t : ℕ}
    (nets : SupportedNets n t) (L : ℕ → ℝ) (ext : ProcessExtensionHypotheses nets L)
    (h : ProcessSurvivalEstimates nets L ext) (hn : 3 ≤ n) (ht : t ≤ n) :
    1 - surviving (rowProcess nets).stopped t ≤ 1 / 2 := by
  let K := (rowProcess nets).stopped
  have hK : K.Valid := rowProcess_valid nets L ext
  have hg : (1 : ℝ) ≤ netSumGrowth := by norm_num [netSumGrowth]
  have h0 : expectation K 0 (processNetSum nets 0) = 1 := by
    simpa [processNetSum, expectation, incoming] using incoming_zero K
  have hcut := netSum_threshold_bound K hK (processNetSum nets) (netSumThreshold t) netSumGrowth
    (Real.exp_pos _) hg t
    (fun k p => by
      by_cases hk : k = 0 <;> simp [processNetSum, hk, netSum_nonneg])
    (by
      intro k p hp
      by_cases he : k = 0
      · subst k
        simp only [processNetSum, ite_true, netSumThreshold]
        exact Real.one_le_exp (by
          have hl : 0 ≤ Real.log netSumGrowth := Real.log_nonneg hg
          positivity)
      · have hc : processContinues nets k p := hp
        simpa [processNetSum, he, netSumThreshold, NetSumLe] using (hc.resolve_left he).2.2.1)
    h.netSum_step
  have hcut' : (∑ k ∈ Finset.range (t+1),
    thresholdMass K (processNetSum nets) (netSumThreshold t) k) ≤
      Real.exp (-10) := by
    rw [h0, mul_one] at hcut
    exact hcut.trans (netSum_growth_over_threshold netSumGrowth hg t)
  have hphase : (∑ k ∈ Finset.range (t+1), phaseFailureMass nets K k) ≤ 1 / 4 := by
    calc
      (∑ k ∈ Finset.range (t+1), phaseFailureMass nets K k) ≤
          ∑ _ ∈ Finset.range (t+1), (1 : ℝ) / (n : ℝ)^3 :=
        Finset.sum_le_sum (fun k hk => phaseFailureMass_le nets L ext h hn k (by
          have hh := Finset.mem_range.mp hk
          omega))
      _ = ((t : ℝ) + 1) * ((1 : ℝ) / (n : ℝ)^3) := by
        simp [nsmul_eq_mul]
      _ ≤ 1 / 4 := by
        have htn : (t : ℝ) ≤ n := by exact_mod_cast ht
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < (n : ℝ)^3 := by positivity
        rw [mul_one_div]
        apply (div_le_iff₀ hn0).2
        have hp := mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn3)
        have hq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn3)
        nlinarith
  have he : Real.exp (-10) < (1 / 4 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4)
    linarith [Real.add_one_le_exp (10 : ℝ)]
  have hf := surviving_add_total_loss K hK t
  rw [show (∑ k ∈ Finset.range (t+1), lost K k) =
      (∑ k ∈ Finset.range (t+1), thresholdMass K (processNetSum nets) (netSumThreshold t) k) +
        (∑ k ∈ Finset.range (t+1), phaseFailureMass nets K k) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k hk => rowProcess_loss_partition nets L ext k (by
      have hh := Finset.mem_range.mp hk
      omega))] at hf
  linarith

end HadamardCount.PartialHadamard

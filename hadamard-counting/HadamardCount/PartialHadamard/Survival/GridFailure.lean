/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.PhaseGrid

/-!
# Step 3 of the proof of Lemma 4.3: failures of (I2) outside `B_{r_log,k}`

For a sign matrix with `n ≥ 2` and `logRadiusSq n k ≤ 1`, suppose (I2) fails
at a point of the region of Step 3. Some chosen grid point `η` then has
`Ψ_k(η) < 6κ n min(‖η‖², 1)`. For `n ≥ 3`, `k ≥ 1` and `logRadiusSq n k ≤ r`,
`gridCenters_card_times_failure` bounds the number of grid points times
`(k + 1) 3^k e^(-7nr/100000)` by `1/n³`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

private theorem radius_lower {n k : ℕ} (hn : 2 ≤ n) :
    (720000 : ℝ) * (k : ℝ) / (n : ℝ) ≤ logRadiusSq n k := by
  have h := mul_le_mul_of_nonneg_left (log_nat_ge_half_of_two_le hn)
    (by positivity : 0 ≤ (1440000 : ℝ) * k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  norm_num
  linarith

/-- If a sign matrix fails (I2) at a point `θ` of the region, `Ψ_k(θ) < κ n min(‖θ‖², 1)`, then
some chosen grid point `η` has `Ψ_k(η) < 6κ n min(‖η‖², 1)`. -/
theorem failure_has_gridCenter {n k : ℕ} (hn : 2 ≤ n) (hr : logRadiusSq n k ≤ 1)
    {A : Matrix (Fin k) (Fin n) ℤ} (hsign : IsSignMatrix k n A)
    {θ : Fin k → ℝ} (hθ : OutsideLogRadius n θ)
    (hfail : phaseSum A θ < kappa * (n : ℝ) * min (squaredNorm θ) 1) :
    ∃ η ∈ gridCenters n k,
      phaseSum A η < 6 * kappa * (n : ℝ) * min (squaredNorm η) 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let d : ℝ := 1 / (n : ℝ)^2
  obtain ⟨η, hη, hd⟩ := gridCenters_cover (show 0 < n by omega) hθ
  have hηouter := gridCenters_sub hη
  let m := min (squaredNorm η) 1
  have hm : logRadiusSq n k ≤ m := le_min hηouter.2 hr
  have hR := radius_lower (k := k) hn
  have hsq : 4 * (k : ℝ) * d ≤ logRadiusSq n k := by
    apply le_trans _ hR
    dsimp [d]
    have hbase : (4 : ℝ) ≤ 720000 * (n:ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) k)
    field_simp [hn0.ne']
    nlinarith
  have hzd : (n : ℝ) * ((k : ℝ) * d) ≤ kappa * (n : ℝ) * logRadiusSq n k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hR (by unfold kappa; positivity))
    dsimp [d, kappa]
    have hbase : (1 : ℝ) ≤ 720 * (n : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) k)
    field_simp [hn0.ne']
    nlinarith
  have hN := squaredNorm_grid_difference hθ hηouter d (by positivity) hd
  have hM : min (squaredNorm θ) 1 ≤ 2*m := by
    by_cases hh : squaredNorm η ≤ 1
    · rw [show m = squaredNorm η by simp [m, min_eq_left hh]]
      have hη' : logRadiusSq n k ≤ squaredNorm η := hηouter.2
      linarith [min_le_left (squaredNorm θ) (1 : ℝ)]
    · rw [show m = 1 by simp [m, min_eq_right (le_of_not_ge hh)]]
      linarith [min_le_right (squaredNorm θ) (1 : ℝ)]
  have hz := (abs_le.mp (phaseSum_difference_le hsign η θ d
    (fun i => by rw [abs_sub_comm]; exact hd i))).2
  have hcoef : 0 ≤ kappa * (n : ℝ) := by unfold kappa; positivity
  have hm0 : 0 ≤ m := le_min (squaredNorm_nonneg _) (by norm_num)
  have hA := mul_le_mul_of_nonneg_left hM hcoef
  have hB := mul_le_mul_of_nonneg_left hm hcoef
  have hC : 0 ≤ kappa * (n : ℝ) * m := mul_nonneg hcoef hm0
  refine ⟨η, hη, ?_⟩
  change phaseSum A η < 6 * kappa * (n : ℝ) * m
  linarith

/-- For `n ≥ 3`, `k ≥ 1` and `r ≥ 1200² k log n / n`, the number of chosen grid points times
`(k + 1) 3^k e^(-7nr/100000)` is at most `1/n³`. -/
theorem gridCenters_card_times_failure {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (r : ℝ) (hR : logRadiusSq n k ≤ r) :
    ((gridCenters n k).card : ℝ) *
        (((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp (-(7 / 100000 : ℝ) * (n : ℝ) * r))
      ≤ 1 / (n : ℝ)^3 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcast := (show ((gridCenters n k).card : ℝ) ≤ (n : ℝ)^(4*k) by
    exact_mod_cast gridCenters_card (k := k) hn)
  have hpow3 : (3 : ℝ)^k ≤ (n : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) hn' _
  have hplain (m : ℕ) : m + 1 ≤ 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  have hhead : (k : ℝ) + 1 ≤ (n : ℝ)^k := by
    have h : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by exact_mod_cast hplain k
    exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ n) _)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have he : Real.exp (-(7 / 100000 : ℝ) * (n : ℝ) * r) ≤
      Real.exp (-100 * (k : ℝ) * Real.log (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hmul' : (1200 : ℝ)^2 * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * r := by
      exact (mul_comm r (n : ℝ)) ▸ (div_le_iff₀ hn0).1 hR
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hlog]
  calc
    ((gridCenters n k).card : ℝ) *
        (((k : ℝ) + 1) * (3 : ℝ)^k * Real.exp (-(7 / 100000 : ℝ) * (n : ℝ) * r))
        ≤ (n : ℝ)^(4*k) *
          ((n : ℝ)^k * (n : ℝ)^k * Real.exp (-100 * (k : ℝ) * Real.log (n : ℝ))) := by
      gcongr
    _ = (n : ℝ)^(6*k) * Real.exp (-100 * (k : ℝ) * Real.log (n : ℝ)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    _ = Real.exp (-(94 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) := by
      have hpow : (n : ℝ)^(6*k) = Real.exp (((6*k : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn0]
      rw [hpow, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (-(3 : ℝ) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') hlog]
    _ = 1 / (n : ℝ)^3 := by
      have hh : Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ)^3 := by
        simpa only [Nat.cast_ofNat, Real.exp_log hn0] using Real.exp_nat_mul (Real.log (n : ℝ)) 3
      rw [neg_mul, Real.exp_neg, hh, one_div]

end HadamardCount.PartialHadamard

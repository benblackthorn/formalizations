/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
import HadamardCount.LatticePoints.TranslateBall

/-!
# The logarithmic bounds of Proposition 2.3 and Corollary 2.4

From the binomial bound at radius `A√N/D` and the bound `M ≤ 1` for radii below `1/2`,
`log_card_ball_le_of_binomial` derives (2.1), with factor `N/D²` and the constant
`ballCountConstant A = 1 + (8πe + 12)A²`. Then `log_card_ball_le_rate_of_log_card_ball_le`
weakens it to the factor `N/D` of Corollary 2.4.
-/

public section

noncomputable section

namespace HadamardCount.LatticePoints

/-- The scaling step of the proof of Proposition 2.3. Let `h ≥ 1`, `D ≥ 1`, `N ≥ 0` and
`n ≤ hN`. If `M ≤ 1` whenever `A√N/D < 1/2`, and `M ≤ 2 binom(n + d, d)` with
`d = ⌈4πe (A√N/D)²⌉`, then `log max(1, M)` is at most the right side of (2.1). -/
theorem log_card_ball_le_of_binomial (n M : ℕ) (A N D h : ℝ)
    (hN : 0 ≤ N) (hD : 1 ≤ D) (hh : 1 ≤ h)
    (hn : (n : ℝ) ≤ h*N)
    (hsmall : A * Real.sqrt N / D < 1/2 → M ≤ 1)
    (hbin : let d := ballCountDegree (A * Real.sqrt N / D)
      M ≤ 2 * (n+d).choose d) :
    Real.log (max 1 (M : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2) := by
  let C : ℝ := 4 * Real.pi * Real.exp 1
  let U : ℝ := N / D^2
  let T : ℝ := h * D^2
  let r : ℝ := A * Real.sqrt N / D
  let Z : ℝ := Real.log (3*T)
  let d : ℕ := ballCountDegree r
  have hD0 : 0 < D := by linarith
  have hDsq : 1 ≤ D^2 := by nlinarith [sq_nonneg (D-1)]
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hh hDsq
  have hU : 0 ≤ U := div_nonneg hN (sq_nonneg D)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hZ : 1 ≤ Z := one_le_log_three_mul hT
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ
  have hK : 0 ≤ ballCountConstant A := by
    unfold ballCountConstant
    positivity
  have h3T : 3*h*D^2 = 3*T := by dsimp only [T]; ring
  rw [h3T]
  change Real.log (max 1 (M : ℝ)) ≤ ballCountConstant A * U * Z
  by_cases hs : r < 1/2
  · have hs' : (M:ℝ) ≤ 1 := by exact_mod_cast hsmall hs
    rw [max_eq_left hs', Real.log_one]
    exact mul_nonneg (mul_nonneg hK hU) hZ0
  have hr2 : r^2 = A^2*U := by
    dsimp only [r,U]
    rw [div_pow,mul_pow,Real.sq_sqrt hN,mul_div_assoc]
  have hR : 1/4 ≤ r^2 := by nlinarith [not_lt.mp hs, sq_nonneg (r-1/2)]
  have hR0 : 0 < r^2 := lt_of_lt_of_le (by norm_num) hR
  have hCU : 0 ≤ C*r^2 := mul_nonneg hC.le hR0.le
  have hd_def : d = ⌈C*r^2⌉₊ := rfl
  have hd : 0 < d := by
    have hpos : (0 : ℝ) < (d:ℝ) := by
      rw [hd_def]
      exact (mul_pos hC hR0).trans_le (Nat.le_ceil _)
    exact_mod_cast hpos
  have hdhi : (d:ℝ) ≤ (C+4)*(A^2*U) := by
    have hc := Nat.ceil_lt_add_one hCU
    rw [←hr2, hd_def]
    nlinarith only [hc,hR]
  have hn' : (n:ℝ) ≤ T * U := by
    have heq : T*U = h*N := by
      dsimp only [T,U]
      field_simp [hD0.ne']
    rwa [heq]
  have hone : 1 ≤ 4 * (A ^ 2 * U) := by rw [← hr2]; linarith
  calc
    _ ≤ (4 * (A ^ 2 * U) + 2 * ((C + 4) * (A ^ 2 * U)) + U) * Z :=
      log_count_le_of_choose hd hT hU hn' hbin hone hdhi
    _ = ballCountConstant A * U * Z := by dsimp only [C, ballCountConstant]; ring

/-- Corollary 2.4 from (2.1): for `D ≥ 1`, `h ≥ 1` and `N ≥ 0`, the bound with factor
`N/D²` implies the bound with factor `N/D` and the same constant. -/
theorem log_card_ball_le_rate_of_log_card_ball_le (M : ℕ) (A N D h : ℝ)
    (hN : 0 ≤ N) (hD : 1 ≤ D) (hh : 1 ≤ h)
    (hbound : Real.log (max 1 (M : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2)) :
    Real.log (max 1 (M : ℝ)) ≤
      ballCountConstant A * (N / D) * Real.log (3*h*D^2) := by
  have hD0 : 0 < D := by linarith
  have hDsq : D ≤ D^2 := by nlinarith [sq_nonneg (D-1)]
  have hhD : 1 ≤ h*D^2 := one_le_mul_of_one_le_of_one_le hh (by linarith)
  have hlog : 0 ≤ Real.log (3*h*D^2) := by
    apply Real.log_nonneg
    linarith [show 3*h*D^2 = 3*(h*D^2) by ring]
  have hK : 0 ≤ ballCountConstant A := by unfold ballCountConstant; positivity
  have hratio : N / D^2 ≤ N / D := div_le_div_of_nonneg_left hN hD0 hDsq
  exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hK) hlog)

end HadamardCount.LatticePoints

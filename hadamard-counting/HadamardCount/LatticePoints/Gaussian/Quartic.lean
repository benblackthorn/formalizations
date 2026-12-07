/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian growth from fourth-power doubling

Suppose that `K ≥ 0` and that `1 + K‖x‖² ≤ m(x)` and `m(x)^4 ≤ m(2x)` for all `x`.
Then `log m(x) ≥ K‖x‖²`. The proof applies `log(1 + u) ≥ u/(1 + u)` at `2^{-j}x`,
doubles `j` times, and lets `j` tend to infinity. The same hypotheses give
`m(x/2)/m(x) ≤ e^{-(3K/8)‖x‖²}`.
-/

public section

noncomputable section
open Filter
open scoped Topology
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Suppose that `K ≥ 0` and that `1 + K‖x‖² ≤ m(x)` and `m(x)^4 ≤ m(2x)` for all `x`.
Then `K‖x‖² ≤ log m(x)`. The proof applies the first bound at `2^{-j}x`, the second
`j` times, and lets `j` tend to infinity. -/
theorem log_lower_of_quartic_doubling (m : E → ℝ) (K : ℝ) (hK : 0≤K)
    (hl : ∀x, 1+K*‖x‖^2 ≤ m x)
    (hd : ∀x, m x^4 ≤ m ((2:ℝ) • x)) (x : E) :
    K*‖x‖^2 ≤ Real.log (m x) := by
  have hm (w:E) : 0<m w := lt_of_lt_of_le (by positivity) (hl w)
  have hstep (w:E) : 4*Real.log (m w) ≤ Real.log (m ((2:ℝ) • w)) := by
    have h := Real.log_le_log (pow_pos (hm w) 4) (hd w)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hiter (j:ℕ) (w:E) : (4:ℝ)^j*Real.log (m w) ≤ Real.log (m (((2:ℝ)^j) • w)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' (2:ℝ),mul_smul,pow_succ' (4:ℝ),mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hstep _)
  let A := K*‖x‖^2
  have hsmall (j : ℕ) : A/(1+A*(1/4:ℝ)^j) ≤ Real.log (m x) := by
    let y := ((2:ℝ)^j)⁻¹ • x
    let u := K*‖y‖^2
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hpos : 0<1+u := by positivity
    have hlog : u/(1+u) ≤ Real.log (m y) := by
      apply le_trans _ ((Real.one_sub_inv_le_log_of_pos hpos).trans (Real.log_le_log hpos (hl y)))
      exact le_of_eq (by field_simp [hpos.ne']; ring)
    have h2 : (0:ℝ)<2^j := by positivity
    have h4 : (0:ℝ)<4^j := by positivity
    have hs : ((2:ℝ)^j)^2 = 4^j := by
      rw [←pow_mul, Nat.mul_comm j 2,pow_mul]; norm_num
    have hy : u = A / (4:ℝ)^j := by
      dsimp only [u,A,y]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h2.le),mul_pow,inv_pow,hs]
      ring
    have heq : ((2:ℝ)^j) • y = x := by
      dsimp only [y]; rw [smul_smul,mul_inv_cancel₀ h2.ne',one_smul]
    have h := (mul_le_mul_of_nonneg_left hlog h4.le).trans (hiter j y)
    rw [heq,hy] at h
    have hpow : (1/4:ℝ)^j = ((4:ℝ)^j)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow]
    refine le_trans (le_of_eq ?_) h
    -- Both forms are A over the same denominator.
    have hden : 0 < 1 + A / (4:ℝ)^j := by dsimp only [A]; positivity
    rw [← div_eq_mul_inv A]
    field_simp [h4.ne', hden.ne']
  have hpow : Tendsto (fun j:ℕ => (1/4:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun j:ℕ => A/(1+A*(1/4:ℝ)^j)) atTop (𝓝 A) := by
    have hcon := (tendsto_const_nhds (x:=A)).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=A)).mul hpow))
      (by simp : (1:ℝ)+A*0 ≠ 0)
    change Tendsto (fun j : ℕ => A/(1+A*(1/4:ℝ)^j)) atTop (𝓝 (A/(1+A*0))) at hcon
    simpa only [mul_zero, add_zero, div_one] using hcon
  exact le_of_tendsto' ht hsmall

/-- Under the same hypotheses, `m(x/2)/m(x) ≤ e^{-(3K/8)‖x‖²}`. -/
theorem ratio_half_of_quartic_doubling (m:E→ℝ) (K:ℝ) (hK:0≤K)
    (hl:∀x,1+K*‖x‖^2≤m x) (hd:∀x,m x^4≤m ((2:ℝ) • x)) (x:E) :
    m ((1/2:ℝ) • x) / m x ≤ Real.exp (-(3*K/8)*‖x‖^2) := by
  let y := (1/2:ℝ) • x
  have hm (w:E) : 0<m w := lt_of_lt_of_le (by positivity) (hl w)
  have heq : (2:ℝ) • y=x := by dsimp only [y]; rw [smul_smul]; norm_num
  have h := Real.log_le_log (pow_pos (hm y) 4) (hd y)
  rw [heq,Real.log_pow] at h
  have h2 : (K/2)*‖y‖^2 ≤ Real.log (m y) :=
    le_trans (by nlinarith [mul_nonneg hK (sq_nonneg ‖y‖)])
      (log_lower_of_quartic_doubling m K hK hl hd y)
  rw [show y=(1/2:ℝ) • x from rfl,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h2
  change m y / m x ≤ _
  apply (Real.log_le_log_iff (div_pos (hm _) (hm _)) (Real.exp_pos _)).mp
  rw [Real.log_div (hm _).ne' (hm _).ne',Real.log_exp]
  push_cast at h
  nlinarith

end HadamardCount.LatticePoints

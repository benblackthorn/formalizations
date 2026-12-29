module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Separation.Basic

public section

/-! Signed powers at the moving peak. There is no substitution of absolute
moments and no need to avoid indices with z n = 1. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

theorem scaled_power {z : ℕ → ℂ} {w : ℂ}
    (data : Tendsto (fun n : ℕ => (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => z n ^ n) atTop (𝓝 (Complex.exp w)) := by
  have inv : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have near : Tendsto z atTop (𝓝 1) := by
    have raw : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ((n : ℂ) * (z n - 1)) + 1)
        atTop (𝓝 (0 * w + 1)) := (inv.mul data).add tendsto_const_nhds
    rw [zero_mul, zero_add] at raw
    refine raw.congr' ((eventually_ge_atTop (1 : ℕ)).mono ?_)
    intro n hn
    have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [← mul_assoc, inv_mul_cancel₀ ne, one_mul, sub_add_cancel]
  obtain ⟨φ, small, eq⟩ := Asymptotics.isLittleO_iff_exists_eq_mul.mp
    (hasDerivAt_iff_isLittleO.mp (Complex.hasDerivAt_log Complex.one_mem_slitPlane))
  have logs : Tendsto (fun n : ℕ => (n : ℂ) * Complex.log (z n)) atTop (𝓝 w) := by
    have linear := data.add ((small.comp near).mul data)
    rw [zero_mul, add_zero] at linear
    refine linear.congr' ((near.eventually eq).mono ?_)
    intro n hn
    change Complex.log (z n) - Complex.log 1 - (z n - 1) • (1 : ℂ)⁻¹ =
      φ (z n) * (z n - 1) at hn
    rw [Complex.log_one, sub_zero, inv_one, smul_eq_mul, mul_one] at hn
    change (n : ℂ) * (z n - 1) + φ (z n) * ((n : ℂ) * (z n - 1)) =
      (n : ℂ) * Complex.log (z n)
    rw [sub_eq_iff_eq_add.mp hn]
    ring
  refine logs.cexp.congr' ((near.eventually_ne one_ne_zero).mono ?_)
  intro n hn
  change Complex.exp ((n : ℂ) * Complex.log (z n)) = z n ^ n
  rw [Complex.exp_natCast_mul, Complex.exp_log hn]

theorem signed_gaussian {z : ℕ → ℂ} {κ : ℝ}
    (data : Tendsto (fun n : ℕ => (n : ℂ) * (z n - 1)) atTop (𝓝 ((-κ : ℝ) : ℂ))) :
    Tendsto (fun n : ℕ => z n ^ n) atTop (𝓝 (Real.exp (-κ) : ℂ)) ∧
      0 < Real.exp (-κ) := by
  rw [Complex.ofReal_exp]
  exact ⟨scaled_power data, Real.exp_pos _⟩

/-- Pointwise domination on the part of the rescaled chart where this
quantitative norm gap holds. It is not inferred just from the limit. -/
private theorem power_gap {n : ℕ} (hn : 0 < n) (z : ℂ) (κ : ℝ)
    (room : κ / 2 ≤ (n : ℝ) * (1 - ‖z‖)) :
    ‖z ^ n‖ ≤ Real.exp (-κ / 2) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have le : ‖z‖ - 1 ≤ (-κ / 2) / (n : ℝ) := by
    apply (le_div_iff₀ pos).mpr
    linarith
  have nz : -1 ≤ (-κ / 2) / (n : ℝ) := by linarith [norm_nonneg z]
  have low : -(n : ℝ) ≤ -κ / 2 := by
    simpa only [neg_one_mul] using (le_div_iff₀ pos).mp nz
  rw [Complex.norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ 1 + (-κ / 2) / (n : ℝ)
    by linarith) n).trans (Real.one_add_div_pow_le_exp low)

/-- A half-curvature remainder bound supplies domination directly without
a real-valuedness constraint on the moving complex trace. -/
theorem power_envelope {n : ℕ} (hn : 0 < n) (z : ℂ) (κ : ℝ)
    (small : κ ≤ (n : ℝ)) (err : ‖(n : ℂ) * (z - 1) + (κ : ℂ)‖ ≤ κ / 2) :
    ‖z ^ n‖ ≤ Real.exp (-κ / 2) := by
  have decomp : (((n : ℝ) - κ : ℝ) : ℂ) + ((n : ℂ) * (z - 1) + (κ : ℂ)) =
      (n : ℂ) * z := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  have le := norm_add_le (((n : ℝ) - κ : ℝ) : ℂ) ((n : ℂ) * (z - 1) + (κ : ℂ))
  rw [decomp, Complex.norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (sub_nonneg.mpr small)] at le
  exact power_gap hn z κ (by linarith)

end Butson.SheetMeasure
end

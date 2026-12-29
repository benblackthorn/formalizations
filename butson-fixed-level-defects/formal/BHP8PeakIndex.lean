module

public import BHP8PeakWallis
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Topology.Order.Basic

public section

/- Floor reindexing covers every residue r=3n+j. -/
noncomputable section
namespace BHP8.Peak
open Filter
open scoped Real Topology

/-- Shifted index near a third of the power for comparing successive moment bounds. -/
@[expose] def idx (j r : ℕ) := r/3 + j
/-- Leading coefficient of the circle moment before the finite-sector weight. -/
@[expose] def alpha : ℝ := Real.sqrt 3 / Real.sqrt π
/-- Leading coefficient of a single rotation average, three times the circle coefficient. -/
def beta : ℝ := 3 * alpha

theorem beta_sq : beta ^ 2 = 27 / π := by
  unfold beta alpha
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt Real.pi_pos.le]
  ring

theorem large : ∀ᶠ r : ℕ in atTop, 3 ≤ r :=
  eventually_atTop.mpr ⟨3, fun _ h => h⟩

theorem growth (j : ℕ) : Tendsto (idx j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  refine eventually_atTop.mpr ⟨3*n, ?_⟩
  intro r hr
  unfold idx
  omega

theorem near (j : ℕ) :
    Tendsto (fun r : ℕ => (r : ℝ) / idx j r) atTop (𝓝 3) := by
  let d : ℝ := 3 * (j : ℝ) + 3
  have z := (tendsto_const_nhds (x := d)).mul (inv_nat.comp (growth j))
  have l := (tendsto_const_nhds (x := (3 : ℝ))).sub z
  have u := (tendsto_const_nhds (x := (3 : ℝ))).add z
  rw [mul_zero, sub_zero] at l
  rw [mul_zero, add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [large] with r hr
    have hp : (0 : ℝ) < idx j r :=
      Nat.cast_pos.mpr (by unfold idx; omega : 0 < idx j r)
    have a : 3*(idx j r : ℝ) ≤ r + d := by
      unfold d
      exact_mod_cast (show 3*idx j r ≤ r + (3*j+3) by unfold idx; omega)
    change 3 - d * (idx j r : ℝ)⁻¹ ≤ (r : ℝ) / idx j r
    rw [le_div_iff₀ hp, sub_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    linarith
  · filter_upwards [large] with r hr
    have hp : (0 : ℝ) < idx j r :=
      Nat.cast_pos.mpr (by unfold idx; omega : 0 < idx j r)
    have a : (r : ℝ) ≤ 3*(idx j r : ℝ) + d := by
      unfold d
      exact_mod_cast (show r ≤ 3*idx j r + (3*j+3) by unfold idx; omega)
    change (r : ℝ) / idx j r ≤ 3 + d * (idx j r : ℝ)⁻¹
    rw [div_le_iff₀ hp, add_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    exact a

theorem even_limit (j : ℕ) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * evenWt (idx j r)) atTop (𝓝 alpha) := by
  have h := (near j).sqrt.mul (wallis.comp (growth j))
  rw [one_div, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [large] with r hr
  have p : (0 : ℝ) < idx j r :=
    Nat.cast_pos.mpr (by unfold idx; omega : 0 < idx j r)
  change Real.sqrt ((r : ℝ) / idx j r) * (Real.sqrt (idx j r : ℝ) * _) = _
  rw [Real.sqrt_div (Nat.cast_nonneg r), ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr p).ne']

theorem rot_limit (j : ℕ) :
    Tendsto (fun r : ℕ => (r : ℝ) * Real.sqrt (r : ℝ) * rotWt (idx j r))
      atTop (𝓝 beta) := by
  refine ((near (j+1)).mul (even_limit j)).congr' (Eventually.of_forall ?_)
  intro r
  have e : idx (j+1) r = idx j r + 1 := by unfold idx; omega
  change ((r : ℝ) / idx (j+1) r) * (Real.sqrt (r : ℝ) * evenWt (idx j r)) = _
  rw [e, Nat.cast_add, Nat.cast_one]
  unfold rotWt
  ring

theorem error_one (c : ℝ) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * (c / idx 0 r)) atTop (𝓝 0) := by
  have h := (((near 0).mul (inv_nat.comp (growth 0))).sqrt).mul
    (tendsto_const_nhds (x := c))
  rw [mul_zero, Real.sqrt_zero, zero_mul] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro r
  change Real.sqrt (((r : ℝ) / idx 0 r) * (idx 0 r : ℝ)⁻¹) * c = _
  rw [div_eq_mul_inv, mul_assoc, ← pow_two, Real.sqrt_mul (Nat.cast_nonneg r),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (idx 0 r : ℝ)⁻¹)]
  ring

theorem error_two (c : ℝ) :
    Tendsto (fun r : ℕ => (r : ℝ) * Real.sqrt (r : ℝ) * (c / (idx 0 r : ℝ)^2))
      atTop (𝓝 0) := by
  have h := (near 0).mul (error_one c)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [large] with r hr
  have p : (0 : ℝ) < idx 0 r :=
    Nat.cast_pos.mpr (by unfold idx; omega : 0 < idx 0 r)
  field_simp

end BHP8.Peak
end

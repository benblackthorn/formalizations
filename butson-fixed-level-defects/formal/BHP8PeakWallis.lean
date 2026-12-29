module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

public section

/- Exact Wallis weights. No asymptotic estimate on either defect is used. -/
noncomputable section
namespace BHP8.Peak
open Filter Finset Real.Wallis
open scoped Real Topology

/-- Wallis product for the mean of a cosine raised to the power `2n`. -/
@[expose] def evenWt (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (2*(i : ℝ)+1)/(2*i+2)

/-- Rotation-weighted moment of the complementary coordinate, a Wallis product divided by `n+1`. -/
@[expose] def rotWt (n : ℕ) : ℝ := evenWt n / ((n : ℝ)+1)

theorem step (n : ℕ) :
    evenWt (n+1) = evenWt n * ((2*(n : ℝ)+1)/(2*n+2)) := by
  unfold evenWt
  rw [prod_range_succ]

theorem even_pos (n : ℕ) : 0 < evenWt n := by
  induction n with
  | zero => simp [evenWt]
  | succ n ih => rw [step]; positivity

theorem twice_diff (n : ℕ) :
    2 * (evenWt n - evenWt (n+1)) = rotWt n := by
  rw [step]
  unfold rotWt
  field_simp; ring

private theorem telescope (n : ℕ) :
    (2*(n : ℝ)+1) * W n * (evenWt n)^2 = 1 := by
  induction n with
  | zero => simp [W, evenWt]
  | succ n ih =>
    rw [Nat.cast_succ, W_succ, step]
    calc
      _ = (2*(n : ℝ)+1) * W n * (evenWt n)^2 := by
        field_simp; ring
      _ = 1 := ih

theorem inv_nat :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem wallis :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * evenWt n) atTop
      (𝓝 (1 / Real.sqrt π)) := by
  have p := Real.pi_pos
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (evenWt n)^2) atTop (𝓝 (1/π)) := by
    have den : Tendsto (fun n : ℕ => (2 + (n : ℝ)⁻¹) * W n)
        atTop (𝓝 π) := by
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).add inv_nat).mul
        tendsto_W_nhds_pi_div_two
      rw [show ((2 : ℝ)+0)*(π/2) = π by ring] at h
      exact h
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div den p.ne').congr' ?_
    have pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_atTop.mpr ⟨1, fun _ h => h⟩
    filter_upwards [pos] with n hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have wp := W_pos n
    apply (div_eq_iff (by positivity : (2+(n : ℝ)⁻¹) * W n ≠ 0)).mpr
    calc
      1 = (2*(n : ℝ)+1) * W n * (evenWt n)^2 := (telescope n).symm
      _ = _ := by field_simp
  have z : Real.sqrt (1/π) = 1 / Real.sqrt π := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have s := h.sqrt
  rw [z] at s
  refine s.congr' (Eventually.of_forall ?_)
  intro n
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (even_pos n).le]

end BHP8.Peak
end

module

public import BHP9GridProjection
public import BHP9GridKernel
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- A real or imaginary sample uses the indicated original row and column.
   A neighbourhood in fifteen *fixed* readouts is enough. -/
noncomputable section
namespace BHP9.Packing
open Butson.TensorScale.Index (cells)

/-- Fifteen real parameters for the local image of the group action. -/
abbrev Chart := Fin 15 → ℝ

variable {J : Type} [Fintype J]

/-- Extract the designated real or imaginary component of each selected matrix entry. -/
@[expose] def probes (p : Fin 15 → J × J) (im : Fin 15 → Bool) (X : Matrix J J ℂ) : Chart :=
  fun k => if im k then (X (p k).1 (p k).2).im else (X (p k).1 (p k).2).re

theorem probe_le (p : Fin 15 → J × J) (im : Fin 15 → Bool) (X Y : Matrix J J ℂ)
    (k : Fin 15) :
    (probes p im X k - probes p im Y k)^2 ≤ cost (cells X) (cells Y) := by
  let a := ((p k).2,(p k).1)
  have h : |probes p im X k - probes p im Y k| ≤ ‖cells X a - cells Y a‖ := by
    by_cases e : im k = true
    · simp only [probes, ite_eq_left e, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    · simp only [probes, ite_eq_right e, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
  calc
    _ = |probes p im X k - probes p im Y k|^2 := (sq_abs _).symm
    _ ≤ ‖cells X a - cells Y a‖^2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ ≤ _ := Finset.single_le_sum (f := fun i => ‖cells X i - cells Y i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

variable {n : ℕ}

/-- Place a grid point in the coordinate box of side `δ` based at `c`. -/
def tile (c : Chart) (δ : ℝ) (i : Grid n) : Chart :=
  fun k => c k + δ * ((i k).val : ℝ) / n

theorem tile_lt (c : Chart) {δ : ℝ} (hd : 0 < δ) (hn : 0 < n) (i : Grid n) :
    tile c δ i ∈ Metric.ball c δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Metric.mem_ball.mpr
  apply (dist_pi_lt_iff hd).mpr
  intro k
  rw [Real.dist_eq, tile, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hn').mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast (i k).isLt) hd)

private theorem gap_sq (i j : Fin n) :
    (gap i j : ℝ) ≤ ((i.val : ℝ) - j.val)^2 := by
  have eq : (gap i j : ℝ)^2 = ((i.val : ℝ) - j.val)^2 := by
    unfold gap
    rcases le_total i.val j.val with he | he
    · rw [Nat.sub_eq_zero_of_le he, Nat.zero_add, Nat.cast_sub he]
      ring
    · rw [Nat.sub_eq_zero_of_le he, Nat.add_zero, Nat.cast_sub he]
  rw [← eq]
  by_cases h : gap i j = 0
  · simp [h]
  have h1 : (1 : ℝ) ≤ (gap i j : ℝ) := by
    exact_mod_cast (show 1 ≤ gap i j from Nat.pos_of_ne_zero h)
  simpa only [mul_one, pow_two] using
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (gap i j) : (0 : ℝ) ≤ (gap i j : ℝ)))

theorem tiled_gap (c : Chart) {δ : ℝ} (hd : 0 < δ) (hn : 0 < n) (i j : Grid n)
    (k : Fin 15) :
    (gap (i k) (j k) : ℝ) ≤ 1 / δ^2 * (n : ℝ)^2 *
      (tile c δ i k - tile c δ j k)^2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (gap_sq (i k) (j k)).trans (le_of_eq ?_)
  unfold tile
  field_simp
  ring

end BHP9.Packing
end

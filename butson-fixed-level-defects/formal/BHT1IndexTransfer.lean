module

public import BHT1ScaleTransfer

import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.OrderClosed

public section

/- An unweighted index limit transports even for zero gap or zero
   limiting ratio. No cancellation of the index limit is valid here. -/
namespace Butson.TensorScale

open Filter
open scoped Topology

theorem transfer_index {d b L : ℝ} {f g : ℕ → ℝ} (hb : 0 < b)
    (hf : Law d f b) (hg : Law d g ((2 : ℝ)^d * b))
    (lim : Tendsto f atTop (𝓝 L)) : Tendsto g atTop (𝓝 L) := by
  have twice : Tendsto (fun r : ℕ => 2*r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with r hr
    simpa only [two_mul] using (Nat.le_trans hr (Nat.le_add_right r r))
  unfold Law at hf hg
  have same : (2 : ℝ)^d * b * L = L * b := by
    refine tendsto_nhds_unique ?_ (lim.mul (hf.comp twice))
    refine ((hf.const_mul ((2 : ℝ)^d)).mul (lim.comp twice)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    change (2 : ℝ)^d * ((r : ℝ)^d * f r) * f (2*r) =
      f r * ((((2*r : ℕ) : ℝ)^d) * f (2*r))
    have rp : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) rp.le]
    ring
  have t := (hg.mul lim).div hf hb.ne'
  rw [same,show L * b / b = L from (div_eq_iff hb.ne').mpr rfl] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),hf.eventually_const_lt hb] with r hr live
  change ((r : ℝ)^d * g r * f r) / ((r : ℝ)^d * f r) = g r
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  change 0 < (r : ℝ)^d * f r at live
  have fp := pos_of_mul_pos_right live (Real.rpow_pos_of_pos rp d).le
  apply (div_eq_iff (mul_pos (Real.rpow_pos_of_pos rp d) fp).ne').mpr
  ring

end Butson.TensorScale

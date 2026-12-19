module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Two applications of convexity give a moment on a grid of independent inputs -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem weighted_mean_pow_le {ι : Type} [Fintype ι] {p : ℕ} (hev : Even p)
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) :
    (∑ i, w i * f i) ^ p ≤ ∑ i, w i * f i ^ p := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ p) := hev.convexOn_pow
  simpa only [smul_eq_mul] using
    hc.map_sum_le (p := f) (fun i _ => hw i) hs (fun _ _ => Set.mem_univ _)

private theorem weighted_sum_pow {ι : Type} [Fintype ι] (p : ℕ) (w f : ι → ℝ) :
    (∑ i, w i * f i) ^ p = ∑ X : Fin p → ι, (∏ i, w (X i)) * ∏ i, f (X i) := by
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

/-- Two applications of finite Jensen bound a power of the mean by a signed grid moment. -/
theorem grid_power {U V : Type} [Fintype U] [Fintype V] {p : ℕ}
    (hp : 1 ≤ p) (hev : Even p) (μ : U → ℝ) (ν : V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (hν : ∀ y, 0 ≤ ν y) (hn : (∑ y, ν y) = 1) (F : U → V → ℝ) :
    |∑ x, ∑ y, μ x * ν y * F x y| ^ (p^2) ≤
    ∑ X : Fin p → U, ∑ Y : Fin p → V,
      (∏ i, μ (X i)) * (∏ j, ν (Y j)) * ∏ i, ∏ j, F (X i) (Y j) := by
  let rowMean (x : U) : ℝ := ∑ y, ν y * F x y
  let mean : ℝ := ∑ x, μ x * rowMean x
  let weight (Y : Fin p → V) : ℝ := ∏ j, ν (Y j)
  let rowProduct (Y : Fin p → V) (x : U) : ℝ := ∏ j, F x (Y j)
  have hmean : (∑ x, ∑ y, μ x * ν y * F x y) = mean := by
    simp only [mean, rowMean, Finset.mul_sum, mul_assoc]
  have hweight (Y : Fin p → V) : 0 ≤ weight Y :=
    Finset.prod_nonneg fun j _ => hν (Y j)
  have htotal : (∑ Y, weight Y) = 1 := by
    change (∑ Y : Fin p → V, ∏ j, ν (Y j)) = 1
    rw [← Fintype.sum_pow, hn, one_pow]
  have hfirst : mean ^ p ≤ ∑ Y, weight Y * ∑ x, μ x * rowProduct Y x := by
    calc
      _ ≤ ∑ x, μ x * rowMean x ^ p := weighted_mean_pow_le hev μ rowMean hμ hm
      _ = _ := by
        simp only [rowMean, weight, rowProduct, weighted_sum_pow, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
  have hnonneg : 0 ≤ mean ^ p := hev.pow_nonneg _
  rw [hmean, pow_two p, pow_mul, hev.pow_abs]
  calc
    (mean ^ p) ^ p ≤ (∑ Y, weight Y * ∑ x, μ x * rowProduct Y x) ^ p :=
      (pow_left_strictMonoOn₀ (Nat.ne_of_gt hp)).monotoneOn
        hnonneg (hnonneg.trans hfirst) hfirst
    _ ≤ ∑ Y, weight Y * (∑ x, μ x * rowProduct Y x) ^ p :=
      weighted_mean_pow_le hev weight _ hweight htotal
    _ = _ := by
      simp only [weighted_sum_pow, weight, rowProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
      rw [mul_left_comm, ← mul_assoc]

end WalshRank.Product

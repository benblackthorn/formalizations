module

public import ConductorDescent.Applications.BandProduct
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The polynomial identity for the two rows

Every pooled displacement count is constant in the lag
modulo five. At displacement zero this follows by subtracting
all the other counts from the total.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}
variable [CharP K 5]

private theorem constant (hc : Counts 0 U V) (f : ℤ → ZMod 5) (t : CyclicTime 29) :
    (∑ i, f (difference U t i)) + (∑ i, f (difference V t i)) =
      (∑ _ : CyclicTime 29, f 0) + ∑ _ : CyclicTime 29, f 0 := by
  have he := lag_sum hc t (fun d => f d - f 0) (sub_self _)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_add_sub_comm] at he
  exact sub_eq_zero.mp he

theorem identity (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0)
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V) :
    rowPoly ω j U a * dualPoly ω j U a w +
    rowPoly ω j V b * dualPoly ω j V b w = 0 := by
  ext n
  rw [coeff_add, h.product_coeff hω, g.product_coeff hω, coeff_zero,
    ← Finset.sum_add_distrib]
  let f (d : ℤ) : ZMod 5 := if n = (w + d).toNat then 1 else 0
  have he (t) := constant hc f t
  unfold f at he
  simp only [← add_mul, ← map_add, he, ← Finset.mul_sum, char_sum hω (neg_ne_zero.mpr hj),
    mul_zero]

end ConductorDescent.HeightFactors

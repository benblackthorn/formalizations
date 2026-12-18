module

public import ConductorDescent.Applications.TwinEnergy

/-!
# The trace identity from the carries

Suppose the reflection matching the masks at one also
matches those at two. Doubling the carry equation then
separates the sums and differences of the masks.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

/-- Directed cross-correlation of two words on additive time. -/
@[expose]
def corr (x y : Coeffs) (t : ZMod 29) : ZMod 5 := ∑ i, x i * y (i + t)

theorem opposite (x y : Coeffs) (t : ZMod 29) : corr x y (-t) = corr y x t := by
  rw [corr, corr, ← Equiv.sum_comp (Equiv.addRight t) (fun i => x i * y (i + -t))]
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem trace_eq (x y : Coeffs) (t : ZMod 29) : trace x y t = corr x y t + corr y x t := by
  rw [← opposite x y t, trace, corr, corr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, ← mul_add, mul_comm]

private theorem double (a x d w : Coeffs) (t : ZMod 29) :
    trace (a - x) (d - w) t +
      (norm (a + x + (d + w)) t + norm (a + x) t + norm (d - w) t) =
    2 * (norm (x + w) t + norm (d + a) t + corr a x t + corr x a t) := by
  simp only [trace_eq, norm, corr, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem from_carry {a x d w : Coeffs} {t : ZMod 29}
    (h : norm (x + w) t = 9 - norm (d + a) t - corr a x t - corr x a t) :
    trace (a - x) (d - w) t + ((norm (a + x + (d + w)) t + norm (a + x) t + 2) +
      norm (d - w) t) = 0 := by
  rw [add_right_comm _ (2 : ZMod 5), ← add_assoc, double, h]
  calc
    _ = 2 * (9 : ZMod 5) + 2 := by ring
    _ = 0 := by decide

end ConductorDescent.Twin

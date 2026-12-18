module

public import ConductorDescent.Interval.MotionBase
import ConductorDescent.Interval.Normalization

/-!
# Vanishing after a common change of each power class

Each cycle contributes zero even when its own factor changes.
For a prescribed product of that cycle the pth power fixes which
factor to use.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {p j : ℕ} {I : Type u}

theorem all_roots (hp : 1 < p) [Fintype (Phase p)] :
    ∑ z : Phase p, z.val = 0 := by
  have prim := root_primitive _ hp.ne_zero
  let r : Phase p := ⟨_, prim.pow_eq_one⟩
  have eq := Equiv.sum_comp (times hp.ne_zero r) (fun z : Phase p => z.val)
  simp only [times_value, ← sum_mul] at eq
  exact (mul_eq_zero.mp (show (∑ z : Phase p, z.val) * (r.val - 1) = 0 by
    rw [mul_sub, eq, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr (prim.ne_one hp))

/-- Factors constant on equal powers can be pulled out of each cycle. -/
theorem vanish [Fintype I] {F : I → ℂ} (hp : 1 < p) (cyc : SplitsIntoCycles j p F)
    (g : I → ℂ) (same : ∀ i j, F i ^ p = F j ^ p → g i = g j) :
    ∑ i, F i * g i = 0 := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp.pos)).fintype
  obtain ⟨c, _, e, h⟩ := cyc
  let z : Phase p := ⟨1, one_pow _⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  have eq (w : Phase p) : g (e (i, w)) = g (e (i, z)) := by
    apply same
    rw [h, h, mul_pow, mul_pow, w.2, z.2]
  simp only [h, eq, ← sum_mul, ← mul_sum, all_roots hp, mul_zero, zero_mul]

end ConductorDescent.Interval.Motion

module

public import ConductorDescent.Interval.DoubleSpec

/-!
# Normalization in grade five

A shift in grade five by i shifts grade two by minus
i and grade one by three times i. The two marked
coordinates stay fixed.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

theorem rotate {a b u v t : Data} {x : K} (h : Laws a b u v t x) (i : Fin 7) :
    Laws a b (shift i u) (shift i v) (shift (-i) t) (chi (i+i+i) * x) := by
  refine ⟨h.marks,?_,?_,?_,?_⟩
  · simp only [shift, ← mul_add, reflect_shift, h.linear]
  · have eq := h.second
    rw [cost] at eq
    simp only [cost, shift, ← mul_add, reflect_shift]
    rw [mul_assoc, mul_assoc, ← mul_add, eq]
  · simp only [shift, ← mul_sub, reflect_shift, map_mul, chi_bar, neg_neg]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (chi i), ← chi_add, ← chi_add,
      add_neg_cancel_right, ← mul_add, h.third, mul_zero]
  simp only [shift, norm_unit, h.zero]

end ConductorDescent.Interval.Double

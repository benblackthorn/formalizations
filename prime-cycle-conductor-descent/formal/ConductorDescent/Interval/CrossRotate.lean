module

public import ConductorDescent.Interval.CrossSpec

/-!
# Normalizing the common grade-one data

The shift by i in grade one acts on the other grades
by the corresponding multiples of i.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

theorem edge (i j : Fin 7) (x y : K) :
    (chi i * x) * bar (chi j * y) = chi (i-j) * (x * bar y) := by
  rw [map_mul, mul_mul_mul_comm, chi_sub]

private theorem move (i : Fin 7) (x y : Data) :
    sumPair (shift i x) (shift (-i) y) = chi i * sumPair x y := by
  simp only [sumPair, shift, reflect_shift, neg_neg, mul_add]

theorem rotate {a b : K} {x r u t v : Data} (h : Laws a b x r u t v) (i : Fin 7) :
    Laws a b (shift i x) (shift (i+i) r) (shift (-(i+i)) u)
      (shift (i+i+i) t) (shift (-(i+i+i)) v) := by
  have d₁ : -(i+i+i) - (i+i+i) = i :=
    (by decide : ∀ k : Fin 7, -(k+k+k) - (k+k+k) = k) i
  have d₂ : -(i+i) - (i+i) = i+i+i :=
    (by decide : ∀ k : Fin 7, -(k+k) - (k+k) = k+k+k) i
  have d₃ : -(i+i+i) - i = i+i+i :=
    (by decide : ∀ k : Fin 7, -(k+k+k) - k = k+k+k) i
  refine ⟨h.marks,?_,?_,?_,?_,?_⟩
  · simp only [shift, reflect_shift, h.left]
  · simp only [shift, reflect_shift, h.right]
  · simp only [shift, edge, add_sub_cancel_right, d₁, h.first]
    ring
  · rw [move, h.second]
    simp only [shift, edge, add_sub_cancel_right]
    ring
  rw [move, h.third]
  simp only [shift, edge, d₂, d₃]
  rw [mul_mul_mul_comm (chi (i+i)) r.1, ← chi_add]
  ring

end ConductorDescent.Interval.Cross

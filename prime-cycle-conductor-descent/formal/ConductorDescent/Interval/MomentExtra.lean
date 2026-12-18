module

public import ConductorDescent.Interval.MomentLaws

/-!
# Convolutions at differences zero and three

These two entries supplement the grade differences one,
two and four used in the cyclic equations.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

theorem lag3 (f : Fin 7 → K) :
    product f 3 =
      chi (-1) * (f 0 * bar (f 4)) +
      (chi (-1) * (f 1 * bar (f 5)) +
      (chi (-1) * (f 2 * bar (f 6)) +
      (chi 0 * (f 3 * bar (f 0)) +
      (chi 0 * (f 4 * bar (f 1)) +
      (chi 0 * (f 5 * bar (f 2)) +
      (chi 0 * (f 6 * bar (f 3)))))))) := by
  have aux (g : Fin 7 → Fin 7 → Fin 7 → K) :
      (∑ i, g (borrow i 3) i (i-3)) =
        g (-1) 0 4 + (g (-1) 1 5 + (g (-1) 2 6 + (
        g 0 3 0 + (g 0 4 1 + (g 0 5 2 + (g 0 6 3)))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  exact aux fun e i j => chi e * (f i * bar (f j))

theorem lag0 (f : Fin 7 → K) :
    product f 0 =
      chi 0 * (f 0 * bar (f 0)) +
      (chi 0 * (f 1 * bar (f 1)) +
      (chi 0 * (f 2 * bar (f 2)) +
      (chi 0 * (f 3 * bar (f 3)) +
      (chi 0 * (f 4 * bar (f 4)) +
      (chi 0 * (f 5 * bar (f 5)) +
      (chi 0 * (f 6 * bar (f 6)))))))) := by
  have aux (g : Fin 7 → Fin 7 → Fin 7 → K) :
      (∑ i, g (borrow i 0) i (i-0)) =
        g 0 0 0 + (g 0 1 1 + (g 0 2 2 + (
        g 0 3 3 + (g 0 4 4 + (g 0 5 5 + (g 0 6 6)))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  exact aux fun e i j => chi e * (f i * bar (f j))

end ConductorDescent.Interval.Moment

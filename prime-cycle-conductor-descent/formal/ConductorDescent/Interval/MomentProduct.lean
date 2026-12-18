module

public import ConductorDescent.Interval.MomentLaws

/-!
# Expanding the seven-term convolutions

The borrow depends on the displacement. The explicit
forms are used to restrict the two rows to their common
and exceptional grades.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

theorem lag1 (f : Fin 7 → K) :
    product f 1 =
      chi (-1) * (f 0 * bar (f 6)) +
      (chi 0 * (f 1 * bar (f 0)) +
      (chi 0 * (f 2 * bar (f 1)) +
      (chi 0 * (f 3 * bar (f 2)) +
      (chi 0 * (f 4 * bar (f 3)) +
      (chi 0 * (f 5 * bar (f 4)) +
      (chi 0 * (f 6 * bar (f 5)))))))) := by
  have aux (g : Fin 7 → Fin 7 → Fin 7 → K) :
      (∑ i, g (borrow i 1) i (i-1)) =
        g (-1) 0 6 + (g 0 1 0 + (g 0 2 1 + (
        g 0 3 2 + (g 0 4 3 + (g 0 5 4 + (g 0 6 5)))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  exact aux fun e i j => chi e * (f i * bar (f j))

theorem lag2 (f : Fin 7 → K) :
    product f 2 =
      chi (-1) * (f 0 * bar (f 5)) +
      (chi (-1) * (f 1 * bar (f 6)) +
      (chi 0 * (f 2 * bar (f 0)) +
      (chi 0 * (f 3 * bar (f 1)) +
      (chi 0 * (f 4 * bar (f 2)) +
      (chi 0 * (f 5 * bar (f 3)) +
      (chi 0 * (f 6 * bar (f 4)))))))) := by
  have aux (g : Fin 7 → Fin 7 → Fin 7 → K) :
      (∑ i, g (borrow i 2) i (i-2)) =
        g (-1) 0 5 + (g (-1) 1 6 + (g 0 2 0 + (
        g 0 3 1 + (g 0 4 2 + (g 0 5 3 + (g 0 6 4)))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  exact aux fun e i j => chi e * (f i * bar (f j))

theorem lag4 (f : Fin 7 → K) :
    product f 4 =
      chi (-1) * (f 0 * bar (f 3)) +
      (chi (-1) * (f 1 * bar (f 4)) +
      (chi (-1) * (f 2 * bar (f 5)) +
      (chi (-1) * (f 3 * bar (f 6)) +
      (chi 0 * (f 4 * bar (f 0)) +
      (chi 0 * (f 5 * bar (f 1)) +
      (chi 0 * (f 6 * bar (f 2)))))))) := by
  have aux (g : Fin 7 → Fin 7 → Fin 7 → K) :
      (∑ i, g (borrow i 4) i (i-4)) =
        g (-1) 0 3 + (g (-1) 1 4 + (g (-1) 2 5 + (
        g (-1) 3 6 + (g 0 4 0 + (g 0 5 1 + (g 0 6 2)))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  exact aux fun e i j => chi e * (f i * bar (f j))

end ConductorDescent.Interval.Moment

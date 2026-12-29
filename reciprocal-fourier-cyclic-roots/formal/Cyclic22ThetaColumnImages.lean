module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Pointwise coordinate/Fourier column images for Θ(v) = F(bar v)/22. The one matrix product
identity is a hypothesis, not a Fourier orthogonality proof. -/

public section

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A coordinate column, with row label first in the equality test. -/
@[expose] def coordinateColumn (a : I) (x : I) : K := if x = a then 1 else 0

/-- The entrywise form of the product F times its entrywise conjugate. -/
@[expose] def conjugateProduct22 (bar : K →+* K) (F : I → I → K) : Prop :=
  ∀ x j, (∑ y : I, F x y * bar (F y j)) = if x = j then 22 else 0

/-- The explicit formula for the column map, with the division by 22 retained. -/
@[expose] def theta22 (bar : K →+* K) (F : I → I → K) (v : I → K) (x : I) : K :=
  (∑ y : I, F x y * bar (v y)) / 22

theorem theta22_coordinate (bar : K →+* K) (F : I → I → K) (a x : I) :
    theta22 bar F (coordinateColumn (K := K) a) x = F x a / 22 := by
  have hs : (∑ y : I, F x y * bar (coordinateColumn (K := K) a y)) = F x a := by
    calc
      _ = F x a * bar (coordinateColumn (K := K) a a) := by
        apply Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
        intro y _ hy
        simp only [coordinateColumn, ite_eq_right hy, map_zero, mul_zero]
      _ = _ := by simp [coordinateColumn]
  rw [theta22, hs]

theorem theta22_fourier (bar : K →+* K) (F : I → I → K)
    (hOrth : conjugateProduct22 bar F) (h22 : (22 : K) ≠ 0) (j x : I) :
    theta22 bar F (fun y => F y j) x = coordinateColumn (K := K) j x := by
  rw [theta22, hOrth x j]
  by_cases hx : x = j
  · simp only [coordinateColumn, ite_eq_left hx, div_self h22]
  · simp only [coordinateColumn, ite_eq_right hx, zero_div]

end Legendre.Kary.Signed.Cyclic22Shore

module

public import ConductorDescent.Interval.WheelCheck
public import ConductorDescent.Interval.MomentSingleton
import ConductorDescent.Interval.MomentProduct

/-!
# Reading the three cyclic equations

The differences one, two and four each have a marked
edge and one further edge. The first moments in a
positive grade are opposite on the two rows.
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

private theorem absent {i : Fin 7} (h : Diagram A B D E shape)
    (m : counts shape.1 1 i = 0) :
    first A i = 0 ∧ first B i = 0 ∧ second A i = 0 ∧ second B i = 0 :=
  ⟨(Moment.none h.left m).1, (Moment.none h.right m).1,
    (Moment.none h.left m).2, (Moment.none h.right m).2⟩

theorem opposite (h : Diagram A B D E shape) (i : Fin 7)
    (m : counts shape.1 1 (-i) = 0) : first B i = -first A i := by
  obtain ⟨l,r,_⟩ := absent h m
  have eq := linear_law h i
  rw [l,r,add_zero,map_zero,mul_zero] at eq
  exact eq_neg_of_add_eq_zero_right eq

private theorem terms (f : Fin 7 → K) (a : f 3 = 0) (b : f 5 = 0) (c : f 6 = 0) :
    product f 1 = f 1 * bar (f 0) + f 2 * bar (f 1) ∧
    product f 2 = f 2 * bar (f 0) + f 4 * bar (f 2) ∧
    product f 4 = f 4 * bar (f 0) + chi (-1) * (f 1 * bar (f 4)) := by
  simp only [lag1, lag2, lag4, a, b, c, chi_zero, map_zero, zero_mul, mul_zero, zero_add,
    add_zero, one_mul, true_and]
  rw [add_comm]

private theorem algebra (p q a b d t : K)
    (h : d = p * bar a + t * (q * bar p) + (-p * bar b + t * (-q * bar (-p)))) :
    p * (bar a - bar b) = d + t * (q * bar p) := by
  rw [h, map_neg]
  have z : (3 : K) = 0 := by decide +kernel
  linear_combination -(t * (q * bar p)) * z

theorem cyclic (h : Diagram A B D E shape) :
    Laws (first A 1, second A 1 + second B 1) (first A 2, second A 2 + second B 2)
      (first A 4, second A 4 + second B 4) (bar (first A 0) - bar (first B 0)) := by
  obtain ⟨a,b,c,d⟩ := absent (i := 3) h (by decide)
  obtain ⟨e,f,g,j⟩ := absent (i := 5) h (by decide)
  obtain ⟨l,m,u,v⟩ := absent (i := 6) h (by decide)
  obtain ⟨i₁,i₂,i₄⟩ := terms (first A) a e l
  obtain ⟨k₁,k₂,k₄⟩ := terms (first B) b f m
  have x := opposite h 1 (by decide)
  have y := opposite h 2 (by decide)
  have z := opposite h 4 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have eq := square_law h 1
    rw [show -(1:Fin 7) = 6 by decide, u,v,add_zero,map_zero,mul_zero,add_zero,
      i₁,k₁,x,y] at eq
    simpa only [one_mul] using algebra (first A 1) (first A 2) _ _ _ 1
      (by simpa only [one_mul] using eq)
  · have eq := square_law h 2
    rw [show -(2:Fin 7) = 5 by decide, g,j,add_zero,map_zero,mul_zero,add_zero,
      i₂,k₂,y,z] at eq
    simpa only [one_mul] using algebra (first A 2) (first A 4) _ _ _ 1
      (by simpa only [one_mul] using eq)
  have eq := square_law h 4
  rw [show -(4:Fin 7) = 3 by decide, c,d,add_zero,map_zero,mul_zero,add_zero,
    i₄,k₄,x,z] at eq
  exact algebra _ _ _ _ _ _ eq

end ConductorDescent.Interval.Wheel

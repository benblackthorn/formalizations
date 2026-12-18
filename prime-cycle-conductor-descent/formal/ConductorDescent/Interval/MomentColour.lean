module

public import ConductorDescent.Interval.TriadCharacter
public import ConductorDescent.Interval.DigitsDiagram

/-!
# The colour transform

At each quotient point weight the seven colours of a
grade by the nontrivial character. Subtracting the
two grade representatives can borrow one colour.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- Borrow in a directed difference with source grade i and difference d. -/
@[expose]
def borrow (i d : Fin 7) : Fin 7 := if i < d then -1 else 0

/-- The colour transform of each grade in a single fibre. -/
@[expose]
noncomputable def colour (A : Grid) (i : Fin 7) (y : Nine.Three) : K :=
  ∑ c, chi c * (A y (join i c) : K)

/-- Colour transform of one projected column. -/
@[expose]
noncomputable def column (A : Grid) (h : Nine.Three) (d : Fin 7) : K :=
  ∑ c, chi c * (mass A h (join d c) : K)

theorem subtract (i d u c : Fin 7) :
    join i u - join d c = join (i-d) (u + borrow i d - c) := by
  exact (by decide +kernel : ∀ i d u c, join i u - join d c =
    join (i-d) (u + borrow i d - c)) i d u c

private theorem rectangle (f g : Fin 7 → ℕ) (t : Fin 7) :
    (∑ c, chi c * (∑ u, (f u : K) * (g (u+t-c) : K))) =
      chi t * ((∑ u, chi u * (f u : K)) * bar (∑ v, chi v * (g v : K))) := by
  simp only [mul_sum, map_sum, map_mul, map_natCast, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft (u+t))]
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, chi_sub, chi_add]
  ring

theorem expand (A : Grid) (h : Nine.Three) (d : Fin 7) :
    column A h d = ∑ i, chi (borrow i d) *
      ∑ y, colour A i y * bar (colour A (i-d) (y*h)) := by
  have entries (c : Fin 7) :
      (mass A h (join d c) : K) =
        ∑ i, ∑ y, ∑ u, (A y (join i u) : K) *
          (A (y*h) (join (i-d) (u + borrow i d - c)) : K) := by
    rw [mass, ← Equiv.sum_comp digits, Fintype.sum_prod_type]
    simp only [digits, Equiv.coe_fn_mk, subtract, Nat.cast_sum, Nat.cast_mul]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [column, entries, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simpa only [mul_sum, colour] using rectangle
    (fun u => A y (join i u)) (fun v => A (y*h) (join (i-d) v)) (borrow i d)

end ConductorDescent.Interval.Moment

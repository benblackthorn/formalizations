module

public import ConductorDescent.Interval.DyadicTest
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Coverage of a bisection

The rank only fixes the orientation of the two parts. Ties may be
retained in either order.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Finset

namespace Row

/-- Regard the seven coordinates as a function of the label. -/
@[expose]
def get (x : Row) : Fin 7 → ℕ := ![x.a,x.b,x.c,x.d,x.e,x.f,x.g]

/-- Collect a population function. -/
@[expose]
def ofFn (f : Fin 7 → ℕ) : Row := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

theorem get_ofFn (f : Fin 7 → ℕ) (i : Fin 7) : (ofFn f).get i = f i := by
  fin_cases i <;> rfl

theorem get_injective : Function.Injective get := by
  intro x y h
  exact congrArg ofFn h

theorem get_plus (x y : Row) (i : Fin 7) :
    (x.plus y).get i = x.get i + y.get i := by
  fin_cases i <;> rfl

theorem get_block (i j : Fin 7) : (block i.val).get j = if j = i then 5 else 0 := by
  exact (by decide : ∀ i j : Fin 7,
    (block i.val).get j = if j = i then 5 else 0) i j

theorem get_inventory (a b c i : Fin 7) :
    (inventory a.val b.val c.val).get i =
      (if i = 0 then 1 else 0) + (if i = a then 5 else 0) +
        (if i = b then 5 else 0) + (if i = c then 5 else 0) := by
  simp only [inventory,get_plus,get_block]
  fin_cases i <;> rfl

theorem total (x : Row) : ∑ i, x.get i = x.a+x.b+x.c+x.d+x.e+x.f+x.g := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
  change x.a+(x.b+(x.c+(x.d+(x.e+(x.f+x.g))))) = _
  omega

theorem plus_comm (x y : Row) : x.plus y = y.plus x := by
  apply get_injective
  funext i
  rw [get_plus,get_plus,add_comm]

theorem rest_plus (x y : Row) : (x.plus y).rest x = y := by
  cases x; cases y
  simp [plus,rest]

theorem part (x y : Row) {n : ℕ} (size : ∑ i, x.get i = n) (le : x.rank ≤ y.rank) :
    (x,y) ∈ (x.plus y).split n := by
  rw [total] at size
  simp only [split,List.mem_flatMap,List.mem_range]
  refine ⟨x.a,?_,x.b,?_,x.c,?_,x.d,?_,x.e,?_,x.f,?_,?_⟩
  all_goals try exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have e : n - (x.a+x.b+x.c+x.d+x.e+x.f) = x.g := by omega
  rw [e,show Row.mk x.a x.b x.c x.d x.e x.f x.g = x from rfl,rest_plus]
  have h : x.g ≤ (x.plus y).g := Nat.le_add_right _ _
  rw [ite_eq_left ⟨by omega,h,le⟩]
  simp

theorem either (x y : Row) {n : ℕ} (size : ∑ i, x.get i = n)
    (size' : ∑ i, y.get i = n) :
    (x,y) ∈ (x.plus y).split n ∨ (y,x) ∈ (x.plus y).split n := by
  rcases le_total x.rank y.rank with le | le
  · exact Or.inl (part _ _ size le)
  rw [plus_comm]
  exact Or.inr (part _ _ size' le)

end Row

end ConductorDescent.Interval.Dyadic

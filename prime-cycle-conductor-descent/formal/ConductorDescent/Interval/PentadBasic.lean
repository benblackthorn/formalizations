module

public import ConductorDescent.Interval.PentadBudget
import ConductorDescent.Interval.EvenLifts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Comparing the five coordinates

Read the fixed-length vectors as functions. Every pair of halves
of size nine is retained in one of its two possible orders.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset

theorem sum_five (f : Fin 5 → ℕ) : ∑ i, f i = five f := by
  simp only [five,Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,← add_assoc]
  rfl

namespace Row

theorem get_ofFn (f : Fin 5 → ℕ) (i : Fin 5) : (ofFn f).get i = f i := by
  fin_cases i <;> rfl

theorem get_injective : Function.Injective get := by
  intro x y h
  exact congrArg ofFn h

theorem get_plus (x y : Row) (i : Fin 5) :
    (x.plus y).get i = x.get i + y.get i := by
  fin_cases i <;> rfl

theorem get_block (i j : Fin 5) : (block i).get j = if j = i then 7 else 0 := by
  exact (by decide : ∀ i j : Fin 5, (block i).get j = if j = i then 7 else 0) i j

theorem sum_get (x : Row) : ∑ i, x.get i = x.a+x.b+x.c+x.d+x.e := sum_five x.get

theorem plus_comm (x y : Row) : x.plus y = y.plus x := by
  apply get_injective
  funext i
  rw [get_plus,get_plus,add_comm]

theorem part (x y : Row) (size : (∑ i, x.get i) = 9) (le : x.rank ≤ y.rank) :
    (x,y) ∈ (x.plus y).split := by
  rw [sum_get] at size
  simp only [split,List.mem_flatMap,List.mem_range]
  refine ⟨x.a,?_,x.b,?_,x.c,?_,x.d,?_,?_⟩
  all_goals try exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have e : 9 - (x.a+x.b+x.c+x.d) = x.e := by omega
  have h : x.a+x.b+x.c+x.d ≤ 9 := by omega
  simp only [e,plus,Nat.add_sub_cancel_left]
  rw [ite_eq_left ⟨h,Nat.le_add_right _ _,le⟩]
  simp

theorem dot_sum (x y : Row) : x.dot y = ∑ i, x.get i * y.get i := by
  rw [sum_five]
  rfl

theorem below_of_le {x y : Row} (h : ∀ i, x.get i ≤ y.get i) : x.below y = true := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

private theorem shift (f g : Fin 5 → ℕ) (d : Fin 5) (k : ℕ → ℕ → ℕ) :
    ∑ i, k (f i) (g (i-d)) = ∑ i, k (f (i+d)) (g i) := by
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => k (f i) (g (i-d)))]
  simp

theorem all_dot (x y : Row) (d : Fin 5) :
    (x.all y dot).get d = ∑ i, x.get i * y.get (i-d) := by
  rw [shift x.get y.get d (· * ·),sum_five]
  fin_cases d <;> rfl

theorem all_meet (x y : Row) (d : Fin 5) :
    (x.all y meet).get d = ∑ i, min (x.get i) (y.get (i-d)) := by
  rw [shift x.get y.get d min,sum_five]
  fin_cases d <;> rfl

/-- Decidable equality of all five coordinates in a list. -/
@[expose]
def listed (r : Row) (xs : List Row) : Bool :=
  xs.any fun q => r.a == q.a && r.b == q.b && r.c == q.c && r.d == q.d && r.e == q.e

theorem mem {r : Row} {xs : List Row} (h : listed r xs = true) : r ∈ xs := by
  simp only [listed,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨q,m,⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  have eq : r = q := by cases r; cases q; simp_all
  rwa [eq]

end Row

end ConductorDescent.Interval.Pentad

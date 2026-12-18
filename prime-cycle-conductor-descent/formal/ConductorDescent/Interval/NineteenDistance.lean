module

public import ConductorDescent.Interval.NineteenShapes
import Mathlib.Data.Fin.VecNotation

/-!
# Distance tests for two and three consecutive differences

The first two tables are pentagon distances from one and two.
The third adds a charge of two at digit two. Two successive
differences summing to one contribute the compensating charge.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}
  {n : Fin 5 → ℕ}

/-- Distance to one around the pentagon. -/
@[expose]
def first : Fin 5 → ℕ := ![1,0,1,2,2]

/-- Distance to two around the pentagon. -/
@[expose]
def second : Fin 5 → ℕ := ![2,1,0,1,2]

/-- Distance to three with two extra units at two. -/
@[expose]
def third : Fin 5 → ℕ := ![2,2,3,0,1]

/-- Allow two units when an adjacent pair sums to one. -/
@[expose]
def charge (x : Fin 5) : ℕ := if x = 1 then 2 else 0

theorem two_steps : ∀ x y, second (x + y) ≤ first x + first y := by decide

theorem three_steps : ∀ x y z, third (x + y + z) ≤
    first x + first y + first z + charge (x + y) + charge (y + z) := by decide

/-- The total cost of a difference profile. -/
@[expose]
def cost (w : Fin 5 → ℕ) (n : Fin 5 → ℕ) := ∑ d, n d * w d

theorem first_cost (n : Fin 5 → ℕ) :
    cost first n = n 0 + n 2 + 2 * n 3 + 2 * n 4 := by
  simp [cost,Fin.sum_univ_five,first,mul_comm]

theorem second_cost (n : Fin 5 → ℕ) :
    cost second n = 2 * n 0 + n 1 + n 3 + 2 * n 4 := by
  simp [cost,Fin.sum_univ_five,second,mul_comm]

theorem third_cost (n : Fin 5 → ℕ) :
    cost third n = 2 * n 0 + 2 * n 1 + 3 * n 2 + n 4 := by
  simp [cost,Fin.sum_univ_five,third,mul_comm]

theorem charge_cost (n : Fin 5 → ℕ) : cost charge n = 2 * n 1 := by
  simp [cost,charge,mul_comm]

end ConductorDescent.Interval.Nineteen

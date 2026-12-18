module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Comparing the inventory with a translate

Subtract the original multiplicities from those translated by a fixed digit.
The squared differences sum to twice the excess of the number of ordered site
pairs with equal digits over the number with the specified difference.
-/

public section

namespace ConductorDescent

variable {G T : Type*} [Fintype G] [AddCommGroup T] [DecidableEq T]

/-- Change in the multiplicity of each digit after a uniform translation. -/
@[expose]
def inventoryChange (e : G → T) (d z : T) : ℤ :=
  ∑ x, ((if z = e x + d then 1 else 0) - (if z = e x then 1 else 0))

/-- At one right lag count equal entries and subtract the count of the
indicated directed difference. -/
@[expose]
def lagExcess [Group G] (e : G → T) (d : T) (t : G) : ℤ :=
  ∑ x, ((if e x = e (x * t) then 1 else 0) -
    (if e x = e (x * t) + d then 1 else 0))

variable [Fintype T]

/-- Pairing the inventory change with a function amounts to summing the
function's directed differences over the original sites. -/
theorem inventory_pairing {R : Type*} [Ring R] (e : G → T) (d : T) (f : T → R) :
    (∑ z, (inventoryChange e d z : R) * f z) = ∑ x, (f (e x + d) - f (e x)) := by
  simp only [inventoryChange, Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']

/-- Translating an inventory preserves its total size. -/
theorem inventory_sum_zero (e : G → T) (d : T) : ∑ z, inventoryChange e d z = 0 := by
  simpa using inventory_pairing e d (fun _ => (1 : ℤ))

/-- The energy of a change of inventory is determined by the pooled lag counts
for difference zero and the translating digit. -/
theorem inventory_energy [Group G] (e : G → T) (d : T) :
    ∑ z, inventoryChange e d z ^ 2 = 2 * ∑ t, lagExcess e d t := by
  have hlag : ∑ t, lagExcess e d t =
      ∑ x, ∑ y, ((if e x = e y then (1 : ℤ) else 0) -
        (if e x = e y + d then 1 else 0)) := by
    unfold lagExcess
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun x => Equiv.sum_comp (Equiv.mulLeft x)
      (fun y => (if e x = e y then (1 : ℤ) else 0) - (if e x = e y + d then 1 else 0))
  have hs : (∑ x, ∑ y, if e x + d = e y then (1 : ℤ) else 0) =
      ∑ x, ∑ y, if e x = e y + d then 1 else 0 := by
    rw [Finset.sum_comm]
    simp only [eq_comm (a := _ + d)]
  have hh := inventory_pairing e d (inventoryChange e d)
  simp only [Int.cast_id, ← sq] at hh
  rw [hh, hlag]
  simp only [inventoryChange, add_left_inj, Finset.sum_sub_distrib]
  rw [hs]
  ring

end ConductorDescent

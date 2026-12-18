module

public import ConductorDescent.Interval.HighTest
public import ConductorDescent.Interval.DigitsColumns
public import ConductorDescent.Interval.DyadicGroup

/-!
# A common table for fifth and seventh powers

A row of fifth labels uses the first five entries of the table.
The other two entries are zero. This lets the split operation
and its coverage proof serve both primes.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

open Digits Finset

universe u

variable {p : ℕ} [NeZero p] {G : Type u} [Fintype G]

/-- The three block labels and the singleton at zero. -/
@[expose]
def Inventory (A : G → Fin p) (i j k : Fin p) : Prop :=
  ∀ s, (sites A s).card = (if s = 0 then 1 else 0) + (if s = i then 5 else 0) +
    (if s = j then 5 else 0) + (if s = k then 5 else 0)

/-- Pad the population by zeros up to seven entries. -/
@[expose]
def wide (f : Fin p → ℕ) : Row :=
  Row.ofFn (fun i => if h : i.val < p then f ⟨i.val,h⟩ else 0)

theorem get_sum (allowed : p = 5 ∨ p = 7) (f : Fin p → ℕ) :
    ∑ i, (wide f).get i = ∑ i, f i := by
  rcases allowed with rfl | rfl <;>
    simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
  · change f 0+(f 1+(f 2+(f 3+(f 4+(0+0))))) = _
    rw [zero_add,add_zero]
    rfl
  rfl

omit [NeZero p] in
theorem get_wide (f : Fin p → ℕ) (i : Fin 7) :
    (wide f).get i = if h : i.val < p then f ⟨i.val,h⟩ else 0 := Row.get_ofFn _ _

theorem inventory_read (allowed : p = 5 ∨ p = 7) (i j k : Fin p) (s : Fin 7) :
    (Row.inventory i.val j.val k.val).get s =
      if v : s.val < p then
        (if (⟨s.val,v⟩ : Fin p) = 0 then 1 else 0) +
        (if (⟨s.val,v⟩ : Fin p) = i then 5 else 0) +
        (if (⟨s.val,v⟩ : Fin p) = j then 5 else 0) +
        (if (⟨s.val,v⟩ : Fin p) = k then 5 else 0)
      else 0 := by
  let widen := fun i : Fin p => (⟨i.val,by omega⟩ : Fin 7)
  rw [Row.get_inventory (widen i) (widen j) (widen k) s]
  by_cases h : s.val < p
  · simp only [h,dite_true,widen,Fin.ext_iff,Fin.val_zero]
  have a : s ≠ 0 := by omega
  have b (t : Fin p) : s ≠ widen t := by
    intro e
    have : s.val = t.val := congrArg Fin.val e
    omega
  simp [h,a,b]

end ConductorDescent.Interval.High

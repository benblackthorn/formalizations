module

public import ConductorDescent.Further.Range.Alternatives
import ConductorDescent.Interval.Realization

/-!
# The three cycles and the singleton of a positive row

Keep separate indices for blocks with equal labels. The label
at a site is the rth power of the entry, so one label per block
suffices.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

/-- A block is either a singleton or a cycle of length r. -/
@[expose]
def sizeOfBlock (r : ℕ) (i : Option (Fin 3)) : ℕ := i.elim 1 (fun _ => r)

/-- Site partition and its labels after taking rth powers. -/
structure Blocks (r : ℕ) (A : G → ℂ) where
  /-- Block of each site, with none for the singleton. -/
  index : G → Option (Fin 3)
  /-- Common rth power of the entries in each block. -/
  label : Option (Fin 3) → ℂ
  letters : ∀ x, A x ^ r = label (index x)
  nz : ∀ i, label i ≠ 0
  sizes : ∀ i, (univ.filter fun x => index x = i).card = sizeOfBlock r i

private def which (x : Option (Fin 3 × Fin r)) : Option (Fin 3) := x.map Prod.fst

private theorem which_card (r : ℕ) (i : Option (Fin 3)) :
    (univ.filter fun x : Option (Fin 3 × Fin r) => which x = i).card = sizeOfBlock r i := by
  rw [card_filter, Fintype.sum_option, Fintype.sum_prod_type]
  cases i <;> simp [which, sizeOfBlock]

theorem blocks (hk : 1 < k) (rp : r.Prime) (pos : Plus k r A)
    (len : Fintype.card G = 3 * r + 1) : Nonempty (Blocks r A) := by
  obtain ⟨_, X, eq, cyc⟩ := pos
  obtain ⟨m, card, a, ha, cut⟩ := multipliers cyc
  have count := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton, card] at count
  have same : m = 3 := Nat.eq_of_mul_eq_mul_right rp.pos (by omega)
  subst m
  let W : Option (Fin 3 × Fin r) → ℂ := fun i =>
    i.elim 1 (fun x => a x.1 * root r ^ x.2.val)
  have bag : rowBag W = rowBag A := by
    rw [eq, cut, ← cycle_product]
    ext z
    simp only [count_rowBag, Multiset.count_add, Multiset.count_singleton,
      occurrences, card_filter, Fintype.sum_option]
    simp [W, eq_comm]
  obtain ⟨e, he⟩ := match_bags bag
  let lab : Option (Fin 3) → ℂ := fun i => i.elim 1 (fun j => a j ^ r)
  refine ⟨fun x => which (e.symm x), lab, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [he, e.symm_apply_apply]
    cases i with
    | none => exact one_pow r
    | some v => exact cycle_entry_power _ _ _ rp.pos
  · rintro (_ | i)
    · exact one_ne_zero
    exact pow_ne_zero _ (letter_ne_zero hk.ne_zero (ha i))
  intro i
  rw [← which_card, card_filter, card_filter, ← Equiv.sum_comp e]
  simp only [e.symm_apply_apply]

end ConductorDescent.Interval.Upper

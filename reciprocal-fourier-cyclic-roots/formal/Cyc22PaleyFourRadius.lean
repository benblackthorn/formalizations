module

public import Cyc22PaleyFourLink
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- One representative from each nonzero opposite pair in F11. -/
@[expose] def fourRay (i : Fin 5) : F := (i.val : F) + 1

theorem four_ray_ne : ∀ i, fourRay i ≠ 0 := by decide

theorem four_ray_avoid : ∀ i j, fourRay i ≠ -fourRay j := by decide

theorem four_ray_inj : ∀ i j, fourRay i = fourRay j → i = j := by decide

theorem four_ray_cover : ∀ t : F, t ≠ 0 → ∃ i, fourRay i = t ∨ fourRay i = -t := by
  decide

/-- Pair of residues symmetric about the specified centre. -/
@[expose] def fourWings (z : F) (i : Fin 5) : Keys := {z+fourRay i,z-fourRay i}

/-- Centre together with the associated opposite pair. -/
@[expose] def fourTriple (z : F) (i : Fin 5) : Keys := insert z (fourWings z i)

theorem four_separate (z : F) (i : Fin 5) : z+fourRay i ≠ z-fourRay i := by
  rw [sub_eq_add_neg]
  exact fun e => four_ray_avoid i i (add_left_cancel e)

theorem four_outside (z : F) (i : Fin 5) : z ∉ fourWings z i := by
  rw [fourWings,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg]
  rintro (h|h)
  · exact four_ray_ne i (add_left_cancel (h.symm.trans (add_zero z).symm))
  · exact neg_ne_zero.mpr (four_ray_ne i) (add_left_cancel (h.symm.trans (add_zero z).symm))

theorem four_wings_size (z : F) (i : Fin 5) : (fourWings z i).card = 2 :=
  Finset.card_eq_two.mpr ⟨_,_,four_separate z i,rfl⟩

theorem four_triple_size (z : F) (i : Fin 5) : (fourTriple z i).card = 3 := by
  rw [fourTriple,Finset.card_insert_of_notMem (four_outside z i),four_wings_size]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

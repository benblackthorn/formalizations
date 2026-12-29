module

public import Cyc22TwelvePairIndex
public import Cyc22TwelveCharacter
public import Cyc22TwelveColumnFrame
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex

/-- The doubled residue carries both parities. Away from it, the sign is read
    in the unscaled original coordinate, excluding exactly the two relative holes. -/
@[expose] def cols (z : Col) : Shore := by
  classical
  exact material fun e => Finset.univ.filter fun x =>
    x = z.1 ∨ (x-z.1 ∉ z.2.1.val ∧ bit e = bit z.2.2 * chi (x-z.1))

theorem in_cols (z : Col) (e : Fin 2) (x : K) :
    x ∈ keys (cols z) e ↔ x = z.1 ∨
      (x-z.1 ∉ z.2.1.val ∧ bit e = bit z.2.2 * chi (x-z.1)) := by
  classical
  rw [cols,slices,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]

theorem col_pair (z : Col) : keys (cols z) 0 ∩ keys (cols z) 1 = {z.1} := by
  ext x
  rw [Finset.mem_inter,Finset.mem_singleton,in_cols,in_cols]
  constructor
  · rintro ⟨h,k⟩
    by_contra hn
    have h0 := (h.resolve_left hn).2
    have h1 := (k.resolve_left hn).2
    exact (by decide : (0 : Fin 2) ≠ 1) (bit_unique (h0.trans h1.symm))
  · exact fun h => ⟨Or.inl h,Or.inl h⟩

theorem col_full (z : Col) (x : K) :
    x ∈ keys (cols z) 0 ∪ keys (cols z) 1 ↔ x-z.1 ∉ z.2.1.val := by
  by_cases hx : x = z.1
  · subst x
    rw [sub_self]
    exact ⟨fun _ => hole_zero _,fun _ => Finset.mem_union.mpr
      (Or.inl ((in_cols z 0 _).mpr (Or.inl rfl)))⟩
  rw [Finset.mem_union,in_cols,in_cols]
  constructor
  · exact fun h => h.elim (fun k => (k.resolve_left hx).1) (fun k => (k.resolve_left hx).1)
  · intro h
    rcases product_sign (signed_bit z.2.2) (chi_sign (sub_ne_zero.mpr hx)) with he | he
    · exact Or.inl (Or.inr ⟨h,bit_zero.trans he.symm⟩)
    · exact Or.inr (Or.inr ⟨h,bit_one.trans he.symm⟩)

theorem col_missing (z : Col) :
    (keys (cols z) 0 ∪ keys (cols z) 1)ᶜ = z.2.1.val.image (fun i => i+z.1) := by
  ext x
  rw [Finset.mem_compl,col_full,not_not,Finset.mem_image]
  constructor
  · exact fun h => ⟨x-z.1,h,sub_add_cancel _ _⟩
  · rintro ⟨i,hi,rfl⟩
    simpa only [add_sub_cancel_right] using hi

theorem build_cols (z : Col) : Nonempty (ColumnFrame (cols z)) := by
  have hm := col_missing z
  have hs := congrArg Finset.card hm
  have hinj : Function.Injective (fun i : K => i + z.1) := fun _ _ h => add_right_cancel h
  rw [Finset.card_image_of_injective _ hinj,hole_size] at hs
  obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp hs
  exact ⟨⟨z.1,a,b,hab,col_pair z,h⟩⟩

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

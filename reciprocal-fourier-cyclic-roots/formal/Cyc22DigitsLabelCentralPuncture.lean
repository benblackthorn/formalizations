module

public import Cyc22DigitsLabelCentralPaint
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {u v : F}

theorem paint_hole (p : Pencil C D 8 3) (hc : D.card = 5)
    (hu : u ∈ C ∩ D) (hh : (C ∪ D)ᶜ = {v}) :
    ∃ a, Paint C D u a ∨ Paint C D v a := by
  obtain ⟨huC,huD⟩ := Finset.mem_inter.mp hu
  have hv : v ∉ C ∪ D := by
    apply Finset.mem_compl.mp
    rw [hh]
    exact Finset.mem_singleton_self _
  have hne : v ≠ u := fun h => hv (h.symm ▸ Finset.mem_union_left D huC)
  have hvD : v ∉ D := fun hm => hv (Finset.mem_union_right _ hm)
  obtain ⟨m,hm⟩ := hole_four p hh hu hne
  rcases punctured hc hm huD hvD with ha|hb
  · let E := insert v (D.erase u)
    have he : E.card = 5 := by
      have ht : v ∉ D.erase u := fun hx => hvD (Finset.mem_of_mem_erase hx)
      rw [show E = insert v (D.erase u) from rfl,Finset.card_insert_of_notMem ht,
        Finset.card_erase_of_mem huD,hc]
    have hE (x : F) (hx : x ∈ E) : (x-u)^5 = (v-u)^5 := by
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact rfl
      · obtain ⟨hn,hd⟩ := Finset.mem_erase.mp h
        exact ha x hd hn
    refine ⟨v-u,.inl ⟨sub_ne_zero.mpr hne,?_,?_⟩⟩
    · intro x hx hd
      apply no_sixth he hE
      intro hm
      rcases Finset.mem_insert.mp hm with h|h
      · exact hv (h ▸ Finset.mem_union_left D hx)
      · exact hd (Finset.mem_of_mem_erase h)
    · intro x hx hn
      exact ha x hx (fun h => hn (h.symm ▸ huC))
  · exact ⟨u-v,.inr ⟨sub_ne_zero.mpr hne.symm,fun _ _ hd => no_sixth hc hb hd,
      fun x hx _ => hb x hx⟩⟩

/-- In the punctured case the centre is the actual double or the actual hole. -/
abbrev Pattern (C D : Keys) : Prop :=
  (C ∪ D = Finset.univ ∧ C ∩ D = ∅ ∧
    ∃ h a, Paint C D h a ∧ h ∈ C ∧ h ∉ D) ∨
  ∃ u v, C ∩ D = {u} ∧ (C ∪ D)ᶜ = {v} ∧
    ∃ a, Paint C D u a ∨ Paint C D v a

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

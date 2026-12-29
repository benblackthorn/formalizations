module

public import Cyc22PaleyBandSixGates
public import Cyc22PaleyBandSixChildren
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Pairs of crown and shelf masks. -/
@[expose] def evenPairs : Finset Masks :=
  (Finset.univ.image crown) ×ˢ (Finset.univ.image shelf)

/-- Pairs of brace and heart masks. -/
@[expose] def oddPairs : Finset Masks :=
  (Finset.univ.image brace) ×ˢ (Finset.univ.image heart)

theorem even_count : evenPairs.card = 145200 := by
  rw [evenPairs,Finset.card_product,Finset.card_image_of_injective _ crown_inj,
    Finset.card_image_of_injective _ shelf_inj,Finset.card_univ,Finset.card_univ,
    crown_count,shelf_count]

theorem odd_count : oddPairs.card = 242000 := by
  rw [oddPairs,Finset.card_product,Finset.card_image_of_injective _ brace_inj,
    Finset.card_image_of_injective _ heart_inj,Finset.card_univ,Finset.card_univ,
    brace_count,heart_count]

attribute [local irreducible] evenPairs oddPairs

theorem even_read (q : C22ProjectiveRoot) {U V : Shore} (h : (U,V) ∈ evenPairs) :
    (U,V) ∈ live q ∧ majority V = 4 ∧ doubles V = 0 := by
  rw [evenPairs,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := h
  exact ⟨crown_positive q u v,(shelf_data v).2⟩

theorem odd_read (q : C22ProjectiveRoot) {U V : Shore} (h : (U,V) ∈ oddPairs) :
    (U,V) ∈ live q ∧ majority V = 3 ∧ doubles V = 1 := by
  rw [oddPairs,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := h
  exact ⟨brace_positive q u v,(heart_data v).2⟩

/-- Child masks together with the even and odd paired families. -/
@[expose] def accounted : Finset Masks := children ∪ (evenPairs ∪ oddPairs)

theorem account_sub (q : C22ProjectiveRoot) : accounted ⊆ live q := by
  rintro ⟨U,V⟩ h
  rw [accounted,Finset.mem_union,Finset.mem_union] at h
  rcases h with hc|he|ho
  · exact child_sub q hc
  · exact (even_read q he).1
  · exact (odd_read q ho).1

theorem even_shape {U V : Shore} (h : (U,V) ∈ evenPairs) :
    majority V = 4 ∧ doubles V = 0 := by
  rw [evenPairs,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨_,v,_,rfl⟩ := h
  exact (shelf_data v).2

theorem odd_shape {U V : Shore} (h : (U,V) ∈ oddPairs) :
    majority V = 3 ∧ doubles V = 1 := by
  rw [oddPairs,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨_,v,_,rfl⟩ := h
  exact (heart_data v).2

theorem account_count : accounted.card = 471900 := by
  have he : Disjoint evenPairs oddPairs := by
    apply Finset.disjoint_left.mpr
    rintro ⟨U,V⟩ h g
    have a := (even_shape h).1
    have b := (odd_shape g).1
    omega
  have hc : Disjoint children (evenPairs ∪ oddPairs) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨U,V⟩ h g
    obtain ⟨_,_,a,b,_⟩ := child_gate h
    rcases Finset.mem_union.mp g with he|ho
    · have t := (even_shape he).1
      omega
    · have t := (odd_shape ho).2
      omega
  rw [accounted,Finset.card_union_of_disjoint hc,Finset.card_union_of_disjoint he,
    child_count,even_count,odd_count]

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

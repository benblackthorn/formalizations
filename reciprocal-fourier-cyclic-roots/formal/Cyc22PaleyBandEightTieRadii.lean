module

public import Cyc22PaleyBandEightTieEvenReturn
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Subsets of the five radius indices. -/
abbrev Radii := Finset (Fin 5)

/-- Union of the chosen radius representatives and their negatives. -/
@[expose] def spread (I : Radii) : Keys :=
  I.image fourRay ∪ I.image (fun i => -fourRay i)

variable {I J : Radii} {i j : Fin 5} {x : F}

theorem spread_mem : x ∈ spread I ↔ ∃ j ∈ I, x = fourRay j ∨ x = -fourRay j := by
  rw [spread,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (⟨l,hl,rfl⟩|⟨l,hl,rfl⟩)
    · exact ⟨l,hl,.inl rfl⟩
    · exact ⟨l,hl,.inr rfl⟩
  · rintro ⟨l,hl,rfl|rfl⟩
    · exact .inl ⟨l,hl,rfl⟩
    · exact .inr ⟨l,hl,rfl⟩

theorem spread_even (I : Radii) : EvenKeys (spread I) := by
  intro t ht
  obtain ⟨k,hk,rfl|rfl⟩ := spread_mem.mp ht
  · exact spread_mem.mpr ⟨k,hk,.inr rfl⟩
  · exact spread_mem.mpr ⟨k,hk,.inl (neg_neg _)⟩

theorem spread_live (I : Radii) : 0 ∉ spread I := by
  intro h
  obtain ⟨k,_,he|he⟩ := spread_mem.mp h
  · exact four_ray_ne k he.symm
  · exact neg_ne_zero.mpr (four_ray_ne k) he.symm

theorem spread_card (I : Radii) : (spread I).card = I.card + I.card := by
  have hp : Function.Injective fourRay := fun a b => four_ray_inj a b
  have hm : Function.Injective (fun i => -fourRay i) :=
    fun _ _ h => hp (neg_injective h)
  have hd : Disjoint (I.image fourRay) (I.image fun i => -fourRay i) := by
    refine Finset.disjoint_left.mpr fun t he hf => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hf
    exact four_ray_avoid a b hb.symm
  rw [spread,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hp,Finset.card_image_of_injective _ hm]

theorem spread_at : fourRay i ∈ spread I ↔ i ∈ I := by
  constructor
  · intro h
    obtain ⟨j,hj,he|he⟩ := spread_mem.mp h
    · exact (four_ray_inj i j he).symm ▸ hj
    · exact (four_ray_avoid i j he).elim
  · exact fun h => spread_mem.mpr ⟨i,h,.inl rfl⟩

theorem spread_inj (h : spread I = spread J) : I = J := by
  ext k
  rw [← spread_at,h,spread_at]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

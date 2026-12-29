module

public import Cyc22PaleyBandEightHighKinds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

/-- The old five rays are representatives up to sign only. -/
@[expose] def signedRay (a : Bool × Fin 5) : F :=
  if a.1 then fourRay a.2 else -fourRay a.2

theorem ray_inj : Function.Injective signedRay := by
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c
  · change -fourRay i = -fourRay j at he
    rw [four_ray_inj i j (neg_injective he)]
  · exact (four_ray_avoid j i he.symm).elim
  · exact (four_ray_avoid i j he).elim
  · rw [four_ray_inj i j he]

theorem ray_cover : Finset.univ.image signedRay = (Finset.univ : Keys).erase 0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
    cases b <;> simp [signedRay,four_ray_ne]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_image_of_injective _ ray_inj,Finset.card_univ,Finset.card_univ,
      ZMod.card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

theorem ray {x : F} (hx : x ≠ 0) : ∃ i, x = fourRay i ∨ x = -fourRay i := by
  have h : x ∈ (Finset.univ : Keys).erase 0 :=
    Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩
  rw [← ray_cover] at h
  obtain ⟨⟨b,i⟩,_,he⟩ := Finset.mem_image.mp h
  refine ⟨i,?_⟩
  cases b
  · exact .inr he.symm
  · exact .inl he.symm

theorem dyad_inj {i j : Fin 5} (h : dyad (fourRay i) = dyad (fourRay j)) : i = j := by
  have hm : fourRay i ∈ dyad (fourRay j) := by rw [← h]; simp [dyad]
  simp only [dyad,Finset.mem_insert,Finset.mem_singleton] at hm
  exact four_ray_inj i j (hm.resolve_right (four_ray_avoid i j))

theorem dyad_rep {d : F} (hd : d ≠ 0) : ∃ i, dyad d = dyad (fourRay i) := by
  obtain ⟨i,h|h⟩ := ray hd
  · exact ⟨i,by rw [h]⟩
  · exact ⟨i,by rw [h,dyad_neg]⟩

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

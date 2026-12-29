module

public import Cyc22DigitsLabelCentralFlatJetPlainBank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Multiplication by three fixes either sign colour. Its
square is not one, so the second moment must vanish. -/
theorem palette_pivot (d : Bool) : powerKey (colour d) 2 = 0 := by
  have ha : (3 : F) ≠ 0 := by decide
  have he : changeKeys 0 3 (colour d) = colour d := by
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_image_of_injective (colour d) (change_inj 0 ha)).symm.le
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [colour_mem,changeKey,zero_add,mul_pow,show (3 : F)^5 = 1 by decide,one_mul]
    exact colour_mem.mp hy
  have hk := scale_power (colour d) 2 ha
  rw [he] at hk
  apply mul_left_cancel₀ (by decide : (3 : F)^2-1 ≠ 0)
  rw [sub_mul,one_mul,← hk,sub_self,mul_zero]

theorem palettes_apart : Disjoint plainBank paletteBank := by
  refine Finset.disjoint_left.mpr ?_
  intro N hN hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hN
  obtain ⟨h,a,ha,ea⟩ := class_mem.mp hi
  obtain ⟨⟨k,d⟩,_,eb⟩ := Finset.mem_image.mp hp
  have e : changeKeys h a (plainSeed i) = palette k d := ea.trans eb.symm
  have hh := congrArg centreKey e
  rw [seed_center h (slope_unit ha),palette_mean] at hh
  subst k
  rw [split_move,palette] at e
  have hh' := congrArg (fun M => powerKey M 2) (Finset.image_injective (offset_inj h) e)
  change powerKey (changeKeys 0 a (plainSeed i)) 2 = powerKey (colour d) 2 at hh'
  rw [palette_pivot,scale_power _ _ (slope_unit ha)] at hh'
  exact mul_ne_zero (pow_ne_zero 2 (slope_unit ha)) (pivot_seed i) hh'

/-- All four-element and five-element residue sets. -/
abbrev colorSpace : Finset Keys :=
  Finset.powersetCard 4 Finset.univ ∪ Finset.powersetCard 5 Finset.univ

theorem space_mem {N : Keys} : N ∈ colorSpace ↔ N.card = 4 ∨ N.card = 5 := by
  simp only [colorSpace,Finset.mem_union,Finset.mem_powersetCard,Finset.subset_univ,true_and]

theorem space_size : colorSpace.card = 792 := by
  have hd : Disjoint (Finset.powersetCard 4 (Finset.univ : Keys))
      (Finset.powersetCard 5 (Finset.univ : Keys)) := by
    refine Finset.disjoint_left.mpr (fun N h g => ?_)
    exact (by decide : (4 : ℕ) ≠ 5)
      ((Finset.mem_powersetCard.mp h).2.symm.trans (Finset.mem_powersetCard.mp g).2)
  rw [colorSpace,Finset.card_union_of_disjoint hd,Finset.card_powersetCard,
    Finset.card_powersetCard,Finset.card_univ,ZMod.card]
  decide

theorem exact_cover : plainBank ∪ paletteBank = colorSpace := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro N hN
    apply space_mem.mpr
    rcases Finset.mem_union.mp hN with h|h
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨k,a,ha,rfl⟩ := class_mem.mp hi
      rw [changeKeys,Finset.card_image_of_injective _ (change_inj k (slope_unit ha))]
      exact size_seed i
    · obtain ⟨⟨k,d⟩,_,rfl⟩ := Finset.mem_image.mp h
      exact .inr (palette_size k d)
  · rw [space_size,Finset.card_union_of_disjoint palettes_apart,count_plain,paletteBank,
      palette_card]

theorem necessary_colour {N : Keys} {y t : Labels} (hy : Clean y) (ht : Clean t)
    (hl : 4 ≤ N.card) (hu : N.card ≤ 5) (he : Tests y t (wholeRate N)) :
    ∃ h d, N = palette h d := by
  have hc : N ∈ plainBank ∪ paletteBank := by rw [exact_cover,space_mem]; omega
  rcases Finset.mem_union.mp hc with h|h
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,a,ha,rfl⟩ := class_mem.mp hi
    exact False.elim (blocked_ne hy ht he (seed_family i (slope_unit ha)))
  · obtain ⟨⟨k,d⟩,_,e⟩ := Finset.mem_image.mp h
    exact ⟨k,d,e.symm⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

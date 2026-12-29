module

public import Cyc22PaleyBandSixCubicOverlap
public import Cyc22PaleyBandSixResidueCost
import Mathlib.Data.Fintype.Prod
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

namespace Cubic

/-- Cubic columns after the previously listed columns are removed. -/
@[expose] def newColumns := columns \ oldColumns

/-- Pairs of cubic row masks and newly selected columns. -/
@[expose] def family : Finset Masks := Finset.univ.image row ×ˢ newColumns

attribute [local irreducible] family evenPairs oddPairs Skew.family Residues.family

theorem old_size : oldColumns.card = 330 := by
  have he : Disjoint (Finset.univ.image rowMask) (Finset.univ.image heart) := by
    apply Finset.disjoint_left.mpr
    intro V h e
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp e
    have a := (heart_data s).2.2
    have b := (SixField.row_data r).2.2
    rw [hs] at a
    omega
  rw [oldColumns,Finset.card_union_of_disjoint he,rows_count,
    Finset.card_image_of_injective _ heart_inj,Finset.card_univ,heart_count]

theorem columns_size : newColumns.card = 1980 := by
  rw [newColumns,Finset.card_sdiff_of_subset old_in,column_count,old_size]

theorem size : family.card = 217800 := by
  rw [family,Finset.card_product,columns_size,Finset.card_image_of_injective _ row_inj,
    Finset.card_univ]
  simp only [ColLabel,Fintype.card_prod,Fintype.card_fin,ZMod.card,
    Fintype.card_bool]

theorem fresh (q : C22ProjectiveRoot) : family ⊆ Residues.remaining q := by
  rintro ⟨U,V⟩ h
  rw [family,Finset.mem_product,Finset.mem_image,newColumns,Finset.mem_sdiff] at h
  obtain ⟨⟨r,_,rfl⟩,hv,ho⟩ := h
  rw [oldColumns,Finset.mem_union] at ho
  have a := (row_stats r).2
  have b := (column_stats hv).2.1
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨all_positive q r hv,?_⟩,?_⟩,?_⟩
  · intro h
    rw [accounted,Finset.mem_union,Finset.mem_union] at h
    rcases h with hc|he|ht
    · rw [children,mem_shadowProduct] at hc
      exact ho (.inl hc.2)
    · have he' := (even_shape he).1
      exact (by decide : (4 : ℕ) ≠ 3) (he'.symm.trans b)
    · rw [oddPairs,Finset.mem_product] at ht
      exact ho (.inr ht.2)
  · intro h
    rw [Skew.family,Finset.mem_product,Finset.mem_image] at h
    obtain ⟨⟨u,_,hu⟩,_⟩ := h
    have d := (Skew.tilt_data u).2
    rw [hu] at d
    exact (by decide : (5 : ℕ) ≠ 4) (d.symm.trans a)
  · intro h
    rw [Residues.family,Finset.mem_product,Finset.mem_image] at h
    obtain ⟨⟨u,_,hu⟩,_⟩ := h
    have d := (Residues.row_data u).2.1
    rw [hu] at d
    exact (by decide : (5 : ℕ) ≠ 4) (d.symm.trans a)

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

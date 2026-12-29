module

public import Cyc22PaleyBandSixBalancedPlacement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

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

namespace Balanced

/-- Products of residue rows and balanced column choices. -/
@[expose] def family : Finset Masks :=
  Finset.univ.image Residues.row ×ˢ Finset.univ.image rowMask

attribute [local irreducible] family evenPairs oddPairs Skew.family Residues.family Cubic.family

theorem size : family.card = 4840 := by
  rw [family,Finset.card_product,rows_count,Finset.card_image_of_injective _ Residues.row_inj,
    Finset.card_univ]
  simp only [Residues.Pool,Fintype.card_prod,ZMod.card,Fintype.card_bool]

theorem child_overlap {U V : Shore} (h : (U,V) ∈ children) : 1 ≤ doubles U := by
  rw [children,mem_shadowProduct,Finset.mem_biUnion] at h
  obtain ⟨⟨s,_,hu⟩,_⟩ := h
  rw [cut,Finset.mem_powersetCard] at hu
  have ht := (doubles_bounds hu.1).2
  obtain ⟨hs,_,hd⟩ := SixField.col_data s
  rw [hs,hd,hu.2] at ht
  omega

/-- The same column carriers as the deletion class, but genuinely
new rows: every child retains a repeated residue while these have none. -/
theorem fresh (q : C22ProjectiveRoot) : family ⊆ Cubic.remaining q := by
  rintro ⟨U,V⟩ h
  rw [family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨⟨r,_,rfl⟩,t,_,rfl⟩ := h
  obtain ⟨_,hu,ha⟩ := Residues.row_data r
  have hv := (SixField.row_data t).2.1
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨positive q r t,?_⟩,?_⟩,?_⟩,?_⟩
  · intro h
    rw [accounted,Finset.mem_union,Finset.mem_union] at h
    rcases h with a|b|c
    · have e := child_overlap a
      omega
    · have e := (even_shape b).1
      omega
    · have e := (odd_shape c).2
      have f := (SixField.row_data t).2.2
      omega
  · intro h
    rw [Skew.family,Finset.mem_product] at h
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp h.2
    have d := (Skew.paired_data v).2.1
    rw [he] at d
    exact (by decide : (4 : ℕ) ≠ 3) (d.symm.trans hv)
  · intro h
    rw [Residues.family,Finset.mem_product] at h
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp h.2
    have d := (Residues.col_data v).2.1
    rw [he] at d
    exact (by decide : (4 : ℕ) ≠ 3) (d.symm.trans hv)
  · intro h
    rw [Cubic.family,Finset.mem_product] at h
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp h.1
    have d := (Cubic.row_stats v).2
    rw [he] at d
    exact (by decide : (4 : ℕ) ≠ 5) (d.symm.trans hu)

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

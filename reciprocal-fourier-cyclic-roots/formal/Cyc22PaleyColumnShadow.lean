module

public import Cyc22PaleyColumnFibre
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Product of the encoded row masks and the one-deletion column masks. -/
def columnShadow : Finset Masks :=
  shadowProduct (Finset.univ.image rowCode) (Finset.univ.biUnion dropCol)

theorem column_shadow_count : columnShadow.card = 9680 := by
  exact card_shadowProduct row_count down_cols_count

theorem mem_columnShadow (q : C22ProjectiveRoot) {U V : Shore} :
    (U,V) ∈ columnShadow ↔ V.card = 9 ∧
      ∃ W, V ⊆ W ∧ (U,W) ∈ positiveSites q 7 10 := by
  rw [columnShadow,mem_shadowProduct,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨r,_,e⟩,v,_,hv⟩
    subst U
    obtain ⟨hc,hs⟩ := mem_dropCol.mp hv
    exact ⟨hc,colCode v,hs,codes_positive q r v⟩
  · rintro ⟨hv,W,hs,hp⟩
    obtain ⟨r,v,rfl,rfl⟩ := positive_has_codes hp
    exact ⟨⟨r,Finset.mem_univ _,rfl⟩,v,Finset.mem_univ _,mem_dropCol.mpr ⟨hv,hs⟩⟩

theorem column_shadow_sub (q : C22ProjectiveRoot) :
    columnShadow ⊆ positiveSites q 7 9 := by
  rintro ⟨U,V⟩ hp
  obtain ⟨hv,W,hw,ha⟩ := (mem_columnShadow q).mp hp
  obtain ⟨hu,h₁,h₂,h₀,h₃,h₄⟩ := parent_stats ha
  have hj := (doubles_bounds hw).1
  have hk := (majority_bounds hw).1
  have hl := (Finset.mem_filter.mp ha).2.2
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,
    extend_positive q (Finset.Subset.refl U) hw hl⟩
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

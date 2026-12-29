module

public import Cyc22PaleyRowFibre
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

/-- Product of the one-label row extensions with all encoded columns. -/
@[expose] def rowShadow : Finset Masks :=
  shadowProduct (Finset.univ.biUnion addRow) (Finset.univ.image colCode)

theorem row_shadow_count : rowShadow.card = 14520 := by
  exact card_shadowProduct up_rows_count col_count

/-- An existential test on the *unmoved* original pair. -/
theorem mem_rowShadow (q : C22ProjectiveRoot) {U V : Shore} :
    (U,V) ∈ rowShadow ↔ U.card = 8 ∧
      ∃ W ⊆ U, (W,V) ∈ positiveSites q 7 10 := by
  rw [rowShadow,mem_shadowProduct,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨r,_,hr⟩,v,_,e⟩
    subst V
    obtain ⟨hu,hs⟩ := mem_addRow.mp hr
    exact ⟨hu,rowCode r,hs,codes_positive q r v⟩
  · rintro ⟨hu,W,hs,hp⟩
    obtain ⟨r,v,rfl,rfl⟩ := positive_has_codes hp
    exact ⟨⟨r,Finset.mem_univ _,mem_addRow.mpr ⟨hu,hs⟩⟩,v,Finset.mem_univ _,rfl⟩

theorem row_shadow_sub (q : C22ProjectiveRoot) : rowShadow ⊆ positiveSites q 8 10 := by
  rintro ⟨U,V⟩ hp
  obtain ⟨hu,W,hw,ha⟩ := (mem_rowShadow q).mp hp
  obtain ⟨h₀,h₁,h₂,hv,h₃,h₄⟩ := parent_stats ha
  have hj := (doubles_bounds hw).2
  have hk := (majority_bounds hw).2
  have hl := (Finset.mem_filter.mp ha).2.2
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,
    extend_positive q hw (Finset.Subset.refl V) hl⟩
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

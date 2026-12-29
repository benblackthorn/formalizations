module

public import Cyc22PaleyOppositeParent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Product of the two full cells in the opposite configuration. -/
@[expose] def oppositeCell : Finset Masks := fullCell oppositeU ×ˢ fullCell tenV

theorem opposite_col_size : (fullCell tenV).card = 22 := by
  rw [show tenV = colCode (0,false) by decide,col_cell,col_count]

theorem opposite_count : oppositeCell.card = 2420 := by
  rw [oppositeCell,Finset.card_product,opposite_cell_size,opposite_col_size]

theorem opposite_sub (q : C22ProjectiveRoot) : oppositeCell ⊆ positiveSites q 8 10 := by
  rintro ⟨U,V⟩ hp
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  exact full_positive_image (opposite_positive q) hu hv

theorem separate_from_shadow : Disjoint rowShadow oppositeCell := by
  apply Finset.disjoint_left.mpr
  rintro ⟨U,V⟩ h k
  have hu := (mem_shadowProduct.mp h).1
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hu
  exact no_cell_parent (Finset.mem_product.mp k).1 r (mem_addRow.mp hr).2

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22PaleyAffineSize
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem row_layers_apart (r : RowParam) :
    Disjoint (c22OrbitLayer (rowCode r) 0) (c22OrbitLayer (rowCode r) 1) := by
  rcases r with ⟨y,b,o⟩
  apply Finset.disjoint_left.mpr
  intro U h₀ h₁
  obtain ⟨g,hg⟩ := (c22OrbitLayer_mem _ _ _).mp h₀
  obtain ⟨t,ht⟩ := (c22OrbitLayer_mem _ _ _).mp h₁
  obtain ⟨k,hk⟩ := colour_cover _ (c22OrbitMotion_ne_zero g)
  obtain ⟨j,hj⟩ := colour_cover _ (c22OrbitMotion_ne_zero t)
  rw [affine_row_zero g hk] at hg
  rw [affine_row_one t hj] at ht
  have e := row_injective (ht.trans hg.symm)
  exact (by decide : ∀ x : Bool, (!x) ≠ x) o (Prod.mk.inj (Prod.mk.inj e).2).2

theorem row_cell (r : RowParam) :
    fullCell (rowCode r) = Finset.univ.image rowCode := by
  apply Finset.eq_of_subset_of_card_le
  · rcases r with ⟨y,b,o⟩
    intro U h
    obtain ⟨g,p,e⟩ := full_move h
    obtain ⟨k,hk⟩ := colour_cover _ (c22OrbitMotion_ne_zero g)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) p with rfl|rfl
    · rw [affine_row_zero g hk] at e
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩
    · rw [affine_row_one g hk] at e
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩
  · rw [row_count,fullCell_eq,Finset.card_union_of_disjoint (row_layers_apart r),
      row_layer_size,row_layer_size]

theorem col_layer (v : ColParam) (p : ZMod 2) :
    c22OrbitLayer (colCode v) p = Finset.univ.image colCode := by
  apply Finset.eq_of_subset_of_card_le
  · rcases v with ⟨h,c⟩
    intro V hv
    obtain ⟨g,e⟩ := (c22OrbitLayer_mem _ _ _).mp hv
    obtain ⟨k,hk⟩ := colour_cover _ (c22OrbitMotion_ne_zero g)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) p with rfl|rfl
    · rw [affine_col_zero g hk] at e
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩
    · rw [affine_col_one g hk] at e
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩
  · rw [col_count,col_layer_size]

theorem col_cell (v : ColParam) :
    fullCell (colCode v) = Finset.univ.image colCode := by
  rw [fullCell_eq,col_layer,col_layer,Finset.union_self]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22PaleyLineCover
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- A motion of the row shore. Zero goes to y and one to w. -/
@[expose] def pairMotion (y w : F) (hw : y ≠ w) : C22OrbitMotion :=
  (⟨w-y,(w-y)⁻¹,mul_inv_cancel₀ (sub_ne_zero.mpr hw.symm),
    inv_mul_cancel₀ (sub_ne_zero.mpr hw.symm)⟩,y)

theorem pair_affine {y w : F} (hw : y ≠ w) (z : F) :
    siteAffine (pairMotion y w hw) z = (w-y)*z + y := rfl

theorem pair_image {y w : F} (hw : y ≠ w) :
    ({0,1} : Keys).image (siteAffine (pairMotion y w hw)) = {y,w} := by
  rw [Finset.image_insert,Finset.image_singleton,pair_affine,pair_affine,
    mul_zero,zero_add,mul_one,sub_add_cancel]

/-- Residues whose affine images miss the chosen set. -/
@[expose] def missingKeys (g : C22OrbitMotion) (X : Keys) : Keys :=
  Finset.univ.filter fun z => siteAffine g z ∉ X

theorem mem_missing {g : C22OrbitMotion} {X : Keys} {z : F} :
    z ∈ missingKeys g X ↔ siteAffine g z ∉ X :=
  ⟨fun e => (Finset.mem_filter.mp e).2,fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩

theorem missing_key_image (g : C22OrbitMotion) (X : Keys) :
    (missingKeys g X).image (siteAffine g) = Xᶜ := by
  apply Finset.ext
  intro i
  rw [Finset.mem_compl,Finset.mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mem_missing.mp hz
  · obtain ⟨z,rfl⟩ := siteAffine_onto g i
    exact fun h => ⟨z,mem_missing.mpr h,rfl⟩

theorem missing_five (g : C22OrbitMotion) {X : Keys} (hx : X.card = 6) :
    (missingKeys g X).card = 5 := by
  rw [← Finset.card_image_of_injective _ (siteAffine_inj g),missing_key_image,key_compl,hx]

theorem recover_motion {g : C22OrbitMotion} {X : Keys} (h : missingKeys g X = oppositeXᶜ) :
    X = oppositeX.image (siteAffine g) := by
  apply Finset.ext
  intro i
  obtain ⟨z,rfl⟩ := siteAffine_onto g i
  have he : siteAffine g z ∉ X ↔ z ∉ oppositeX := by
    rw [← mem_missing,h,Finset.mem_compl]
  have hk := not_congr he
  rw [not_not,not_not] at hk
  rw [hk]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro e
    obtain ⟨u,hu,huz⟩ := Finset.mem_image.mp e
    exact siteAffine_inj g huz ▸ hu

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22PaleyAffineKeys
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

theorem affine_push (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (b : Bool) (i : F) :
    (g.1 : F)*i ∈ colour (b != k) ↔ i ∈ colour b := by
  rw [← colour_push b k _ hk,mul_comm (g.1 : F) i]
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp h
    exact mul_right_cancel₀ (c22OrbitMotion_ne_zero g) h ▸ hj
  · exact Finset.mem_image_of_mem _

theorem affine_major (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (y : F) (b : Bool) :
    (majorKeys y b).image (siteAffine g) = majorKeys (siteAffine g y) (b != k) := by
  apply Finset.ext
  intro i
  obtain ⟨r,rfl⟩ := siteAffine_onto g i
  have he : siteAffine g y - siteAffine g r = (g.1 : F)*(y-r) := by
    unfold siteAffine
    ring
  rw [major_mem,he,affine_push g hk b,← major_mem]
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := Finset.mem_image.mp h
    exact siteAffine_inj g h ▸ hv
  · exact Finset.mem_image_of_mem _

theorem affine_unshift (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (h : F) (c : Bool) :
    (unshift h (colour c)).image (siteAffine g) =
      unshift (siteAffine g h) (colour (c != k)) := by
  rw [← colour_push c k _ hk,unshift,unshift,pushed,Finset.image_image,Finset.image_image]
  apply congrArg (fun f : F → F => (colour c).image f)
  funext i
  simp only [Function.comp_apply,siteAffine]
  ring

theorem pack_move_zero (g : C22OrbitMotion) (X Y : Keys) :
    c22OrbitMove g 0 (pack X Y) =
      pack (X.image (siteAffine g)) (Y.image (siteAffine g)) := by
  rw [← pack_keys (c22OrbitMove g 0 _),move_key g 0 0 0 (by decide),
    move_key g 0 1 1 (by decide),pack_even,pack_odd]

theorem pack_move_one (g : C22OrbitMotion) (X Y : Keys) :
    c22OrbitMove g 1 (pack X Y) =
      pack (Y.image (siteAffine g)) (X.image (siteAffine g)) := by
  rw [← pack_keys (c22OrbitMove g 1 _),move_key g 1 1 0 (by decide),
    move_key g 1 0 1 (by decide),pack_even,pack_odd]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

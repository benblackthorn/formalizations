module

public import Cyc22PaleyAffineWords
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

theorem affine_row_zero (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (y : F) (b o : Bool) :
    c22OrbitMove g 0 (rowCode (y,b,o)) = rowCode (siteAffine g y,b != k,o) := by
  cases o <;> simp only [rowCode,pack_move_zero,affine_major g hk,Finset.image_singleton]

theorem affine_row_one (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (y : F) (b o : Bool) :
    c22OrbitMove g 1 (rowCode (y,b,o)) = rowCode (siteAffine g y,b != k,!o) := by
  cases o <;> simp only [Bool.not_true,Bool.not_false,rowCode,pack_move_one,
    affine_major g hk,Finset.image_singleton]

theorem affine_col_zero (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (h : F) (c : Bool) :
    c22OrbitMove g 0 (colCode (h,c)) = colCode (siteAffine g h,c != k) := by
  have he : ((!c) != k) = (!(c != k)) := by cases c <;> cases k <;> rfl
  simp only [colCode,pack_move_zero,affine_unshift g hk,he]

theorem affine_col_one (g : C22OrbitMotion) {k : Bool} (hk : (g.1 : F) ∈ colour k)
    (h : F) (c : Bool) :
    c22OrbitMove g 1 (colCode (h,c)) = colCode (siteAffine g h,!(c != k)) := by
  have he : ((!c) != k) = (!(c != k)) := by cases c <;> cases k <;> rfl
  have ht : (!(!(c != k))) = (c != k) := by cases c <;> cases k <;> rfl
  simp only [colCode,pack_move_one,affine_unshift g hk,he,ht]

/-- The colour bit refers to the residue slope, not the parity bit. -/
theorem slope_unique {a : F} {k j : Bool} (hk : a ∈ colour k) (hj : a ∈ colour j) :
    k = j := by
  by_contra h
  have t : ∀ b c : Bool, b ≠ c → c = (!b) := by decide
  rw [t k j h] at hj
  exact Finset.disjoint_left.mp (colour_apart k) hk hj

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

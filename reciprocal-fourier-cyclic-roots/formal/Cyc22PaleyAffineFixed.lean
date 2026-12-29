module

public import Cyc22PaleyAffineCodes

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- The parity-zero fibre is documented by the original
c22OrbitStabilizer. The parity-one fibre must be counted separately. -/
@[expose] def fixedSlope (x : F) (k : Bool) : Finset C22OrbitMotion :=
  Finset.univ.filter fun g => (g.1 : F) ∈ colour k ∧ siteAffine g x = x

theorem mem_fixedSlope {x : F} {g : C22OrbitMotion} {k : Bool} :
    g ∈ fixedSlope x k ↔ (g.1 : F) ∈ colour k ∧ siteAffine g x = x := by
  simp only [fixedSlope,Finset.mem_filter,Finset.mem_univ,true_and]

theorem row_fixed_zero (y : F) (b o : Bool) :
    c22OrbitStabilizer (rowCode (y,b,o)) = fixedSlope y false := by
  apply Finset.ext
  intro g
  simp only [c22OrbitStabilizer,c22OrbitFibre,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_fixedSlope]
  obtain ⟨k,hk⟩ := colour_cover _ (c22OrbitMotion_ne_zero g)
  rw [affine_row_zero g hk,row_injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq]
  have ht : ∀ b k : Bool, (b != k) = b ↔ k = false := by decide
  rw [ht]
  constructor
  · rintro ⟨e,rfl,_⟩
    exact ⟨hk,e⟩
  · rintro ⟨hd,e⟩
    exact ⟨e,slope_unique hk hd,rfl⟩

theorem col_fixed_zero (h : F) (c : Bool) :
    c22OrbitStabilizer (colCode (h,c)) = fixedSlope h false := by
  apply Finset.ext
  intro g
  simp only [c22OrbitStabilizer,c22OrbitFibre,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_fixedSlope]
  obtain ⟨k,hk⟩ := colour_cover _ (c22OrbitMotion_ne_zero g)
  rw [affine_col_zero g hk,col_injective.eq_iff,Prod.mk.injEq]
  have ht : ∀ c k : Bool, (c != k) = c ↔ k = false := by decide
  rw [ht]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨hk,e⟩
  · rintro ⟨hd,e⟩
    exact ⟨e,slope_unique hk hd⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22PaleyAffineFixed
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem fixedSlope_card (x : F) (k : Bool) : (fixedSlope x k).card = 5 := by
  rw [← colour_card k]
  refine Finset.card_bij (fun g _ => (g.1 : F)) (fun g hg => (mem_fixedSlope.mp hg).1)
    ?_ ?_
  · intro g hg t ht e
    have h₁ := (mem_fixedSlope.mp hg).2
    have h₂ := (mem_fixedSlope.mp ht).2
    change (g.1 : F) = (t.1 : F) at e
    apply Prod.ext (Units.ext e)
    rw [siteAffine] at h₁ h₂
    rw [e] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)
  · intro a ha
    have hn : a ≠ 0 := fun e => colour_nz k (e ▸ ha)
    refine ⟨(Units.mk0 a hn,x-a*x),mem_fixedSlope.mpr ⟨ha,?_⟩,rfl⟩
    change a*x + (x-a*x) = x
    rw [add_comm,sub_add_cancel]

theorem row_layer_size (r : RowParam) (p : ZMod 2) :
    (c22OrbitLayer (rowCode r) p).card = 22 := by
  rcases r with ⟨y,b,o⟩
  rw [c22OrbitLayer_card,row_fixed_zero,fixedSlope_card]

theorem col_layer_size (v : ColParam) (p : ZMod 2) :
    (c22OrbitLayer (colCode v) p).card = 22 := by
  rcases v with ⟨h,c⟩
  rw [c22OrbitLayer_card,col_fixed_zero,fixedSlope_card]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

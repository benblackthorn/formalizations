module

public import Cyc22PaleyTripleSlope
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Factor in the root product with a coincident root replaced by one. -/
@[expose] def puncturedFactor (x i : F) : F := if i = x then 1 else x-i

/-- Eleven scalar products over the field; no words are inputs. -/
theorem whole_product : ∀ x : F, (∏ i : F, puncturedFactor x i) = -1 := by decide

/-- Monic product of the linear factors at the chosen roots. -/
@[expose] def rootProduct (S : Keys) (x : F) : F := ∏ i ∈ S, (x-i)

private theorem product_away {S : Keys} {x : F} (hx : x ∉ S) :
    (∏ i ∈ S, puncturedFactor x i) = rootProduct S x := by
  refine Finset.prod_congr rfl fun i hi => ?_
  exact ite_eq_right (fun e : i = x => hx (e ▸ hi))

private theorem product_inside {S : Keys} {x : F} (hx : x ∈ S) :
    (∏ i ∈ S, puncturedFactor x i) = siteSlope S x := by
  have he : puncturedFactor x x = 1 := ite_eq_left rfl
  rw [← Finset.mul_prod_erase _ _ hx,he,one_mul,product_away (Finset.notMem_erase _ _)]; rfl

variable {P N : Keys} {h k r x : F}

theorem split_product (g : TripleGap P N h k r) (hx : x ∈ P) :
    gapKernel h k r x * siteSlope P x * rootProduct N x = -1 := by
  have hn := Finset.disjoint_left.mp g.apart hx
  have hu := Finset.disjoint_left.mp g.separate (Finset.mem_union.mpr (.inl hx))
  have hh : h ∉ ({k,r} : Keys) := by simp [g.hk,g.hr]
  have hk : k ∉ ({r} : Keys) := by simp [g.kr]
  have he := whole_product x
  rw [← g.cover,Finset.prod_union g.separate,Finset.prod_union g.apart,
    product_inside hx,product_away hn,product_away hu] at he
  have ht : rootProduct {h,k,r} x = gapKernel h k r x := by
    rw [rootProduct,Finset.prod_insert hh,Finset.prod_insert hk,
      Finset.prod_singleton,gapKernel,mul_assoc]
  rw [ht] at he
  rw [← he]
  ring

theorem other_constant (g : TripleGap P N h k r) (s : TripleMoments P N h k r)
    {y : F} (hx : x ∈ P) (hy : y ∈ P) : rootProduct N x = rootProduct N y := by
  have h₁ := split_product g hx
  have h₂ := split_product g hy
  rw [shared_slope g s hx hy] at h₁
  have hn : gapKernel h k r y * siteSlope P y ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h₂
    exact (by decide : (0 : F) ≠ -1) h₂
  exact mul_left_cancel₀ hn (h₁.trans h₂.symm)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

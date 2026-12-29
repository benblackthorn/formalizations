module

public import Cyc22PaleyTripleSums
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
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

/-- Product of differences from all roots except the selected position. -/
@[expose] def siteSlope (P : Keys) (x : F) : F := ∏ i ∈ P.erase x, (x-i)

variable {P N : Keys} {h k r : F}

theorem shared_slope (g : TripleGap P N h k r) (s : TripleMoments P N h k r)
    {x y : F} (hx : x ∈ P) (hy : y ∈ P) :
    gapKernel h k r x * siteSlope P x = gapKernel h k r y * siteSlope P y := by
  by_cases hn : x = y
  · rw [hn]
  have hy' : y ∈ P.erase x := Finset.mem_erase.mpr ⟨Ne.symm hn,hy⟩
  have hc : ((P.erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx,g.pos]
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ (P.erase x).erase y := by rw [he]; simp
  have hv : v ∈ (P.erase x).erase y := by rw [he]; simp
  have hxu := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1.symm
  have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1.symm
  have hyu := (Finset.mem_erase.mp hu).1.symm
  have hyv := (Finset.mem_erase.mp hv).1.symm
  have hx' : x ∉ ({y,u,v} : Keys) := by simp [hn,hxu,hxv]
  have hyx : y ∉ ({x,u,v} : Keys) := by simp [Ne.symm hn,hyu,hyv]
  have hx₂ : x ∉ ({u,v} : Keys) := by simp [hxu,hxv]
  have hy₂ : y ∉ ({u,v} : Keys) := by simp [hyu,hyv]
  have hu₂ : u ∉ ({v} : Keys) := by simp [huv]
  have hx₃ : P.erase x = {y,u,v} := by
    rw [← he,Finset.insert_erase hy']
  have hf : P = {x,y,u,v} := by rw [← hx₃,Finset.insert_erase hx]
  have hg : P.erase y = {x,u,v} := by
    rw [hf,Finset.insert_comm x y,Finset.erase_insert hyx]
  have hs := gap_quadratic g s u v
  rw [hf,Finset.sum_insert hx',Finset.sum_insert hy₂,Finset.sum_insert hu₂,
    Finset.sum_singleton] at hs
  simp only [sub_self,mul_zero,zero_mul,add_zero] at hs
  simp only [siteSlope,hx₃,hg,Finset.prod_insert hy₂,Finset.prod_insert hx₂,
    Finset.prod_insert hu₂,Finset.prod_singleton]
  calc
    _ = (gapKernel h k r x * (x-u)*(x-v))*(x-y) := by ring
    _ = _ := by rw [eq_neg_of_add_eq_zero_left hs]; ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

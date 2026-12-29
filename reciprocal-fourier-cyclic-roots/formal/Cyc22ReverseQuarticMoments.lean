module

public import Cyc22ReverseQuarticThree
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Pick the third moment at each actual short-only key and reduce the fourth by the row cubic. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {H Y D : Keys} {p : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → quarticProduct

theorem pick_third (h : Forcing H Y D p) (hy : Y.card = 3) {x : F} (hx : x ∈ Y) :
    moment H Y 3 = x * quarticProduct H x * quarticProduct (Y.erase x) x := by
  have ht : (Y.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hy]
  obtain ⟨y,z,hyz,he⟩ := Finset.card_eq_two.mp ht
  have hn : x ∉ ({y,z} : Keys) := by rw [← he]; exact Finset.notMem_erase _ _
  have hk : y ∉ ({z} : Keys) := by simpa only [Finset.mem_singleton] using hyz
  have hs : Y = insert x {y,z} := by rw [← he,Finset.insert_erase hx]
  have h₁ := h.first
  have h₂ := h.second
  rw [he, quarticProduct, quarticProduct, Finset.prod_insert hk, Finset.prod_singleton]
  simp only [moment, hs, Finset.sum_insert hn, Finset.sum_insert hk,
    Finset.sum_singleton] at h₁ h₂ ⊢
  linear_combination (y+z)*h₂ - (y*z)*h₁

theorem reduce_fourth (h : Forcing H Y D p) (hy : Y.card = 3) :
    moment H Y 4 = (∑ x ∈ Y, x) * moment H Y 3 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := Finset.card_eq_three.mp hy
  have hn : x ∉ ({y,z} : Keys) := by simp [hxy,hxz]
  have hk : y ∉ ({z} : Keys) := by simpa only [Finset.mem_singleton] using hyz
  have h₁ := h.first
  have h₂ := h.second
  simp only [moment, hs, Finset.sum_insert hn, Finset.sum_insert hk,
    Finset.sum_singleton] at h₁ h₂ ⊢
  linear_combination (x*y*z)*h₁ - (x*y+x*z+y*z)*h₂

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end

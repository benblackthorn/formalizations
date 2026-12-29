module

public import Cyc22ReverseQuarticRootProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Expand the centred monic factors directly on three and four arbitrary distinct keys. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem three_form {S : Keys} (hs : S.card = 3) {m : F} (hm : (∑ x ∈ S, x) = 3*m) :
    ∃ u v : F, ∀ t : F, rootProduct S (t+m) = t^3 + u*t + v := by
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hs
  have hx : x ∉ ({y,z} : Keys) := by simp [hxy,hxz]
  have hy : y ∉ ({z} : Keys) := by simpa only [Finset.mem_singleton] using hyz
  rw [he,Finset.sum_insert hx,Finset.sum_insert hy,Finset.sum_singleton] at hm
  let a := m-x
  let b := m-y
  let d := m-z
  refine ⟨a*b+a*d+b*d,a*b*d,?_⟩
  intro t
  rw [rootProduct, he, Finset.prod_insert hx, Finset.prod_insert hy, Finset.prod_singleton]
  dsimp only [a,b,d]
  linear_combination -(t^2)*hm

theorem four_form {S : Keys} (hs : S.card = 4) {m : F} (hm : (∑ x ∈ S, x) = 4*m) :
    ∃ a b d : F, ∀ t : F, rootProduct S (t+m) = t^4 + a*t^2 + b*t + d := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide)
  have h3 : (S.erase r).card = 3 := by rw [Finset.card_erase_of_mem hr,hs]
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp h3
  have hx : x ∉ ({y,z} : Keys) := by simp [hxy,hxz]
  have hy : y ∉ ({z} : Keys) := by simpa only [Finset.mem_singleton] using hyz
  rw [← Finset.add_sum_erase S (fun x : F => x) hr, he, Finset.sum_insert hx,
    Finset.sum_insert hy, Finset.sum_singleton] at hm
  let a := m-x
  let b := m-y
  let d := m-z
  let e := m-r
  refine ⟨a*b+a*d+a*e+b*d+b*e+d*e,a*b*d+a*b*e+a*d*e+b*d*e,a*b*d*e,?_⟩
  intro t
  rw [rootProduct, ← Finset.mul_prod_erase S (fun x => t+m-x) hr, he,
    Finset.prod_insert hx, Finset.prod_insert hy, Finset.prod_singleton]
  dsimp only [a,b,d,e]
  linear_combination -(t^3)*hm

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end

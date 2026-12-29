module

import Cyc22SixColumnSign
public import Cyc22ReverseTests

/-! Read back the symmetric set and the two reflected Paley sets as actual four-element sets. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → sq_cases

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Coordinates are centered at the unordered holes −1,1. -/
abbrev Pattern (N : Finset F) : Prop :=
  N = {2,-2,3,-3} ∨ N = {5,-5,2,4} ∨ N = {5,-5,-2,-4}

private theorem pair_signed {x y : F} (hs : x^2 = y^2) :
    ({x,-x} : Finset F) = {y,-y} := by
  rcases sq_cases hs with h | h
  · rw [h]
  rw [h,neg_neg]
  ext z; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]

private theorem pair_sum {r s u v : F} (ht : r+s = u+v) (hp : r*s=u*v) :
    ({r,s} : Finset F) = {u,v} := by
  have he : (r-u)*(r-v) = 0 := by
    calc
      _ = r^2 - r*(u+v) + u*v := by ring
      _ = 0 := by rw [← ht,← hp]; ring
  rcases mul_eq_zero.mp he with h | h
  · have h₀ := sub_eq_zero.mp h
    rw [h₀] at ht
    rw [h₀,add_left_cancel ht]
  have h₀ := sub_eq_zero.mp h
  rw [h₀,add_comm u v] at ht
  rw [h₀,add_left_cancel ht]
  ext z; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]

private theorem repack (a r s : F) :
    ({a,-a,r,s} : Finset F) = {a,-a} ∪ {r,s} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,or_assoc]

theorem classify {M N : Finset F} (l : Layout M N)
    (hp : SignedPencil M N 7 2) (hq : SignedPencil M N 6 3 ∨ SignedPencil M N 8 1) :
    Pattern N := by
  obtain ⟨hs,ht⟩ := moments l (constant_pencil l hp hq)
  obtain ⟨a,r,s,he,_,ha,h₂,h₃⟩ := four l hs ht
  rw [he,repack]
  by_cases h : r+s=0
  · left
    obtain ⟨h₀,h₁⟩ := symmetric_case ha h₂ h
    rw [h₀,repack]
    rcases h₁ with ⟨x,y⟩ | ⟨x,y⟩
    · rw [pair_signed (x:=a) (y:=2) (by rw [x]; decide),
        pair_signed (x:=r) (y:=3) (by rw [y]; decide)]
    rw [pair_signed (x:=a) (y:=3) (by rw [x]; decide),pair_signed (x:=r) (y:=2) (by rw [y]; decide),
      Finset.union_comm]
  right
  obtain ⟨x,y,h₀⟩ := asymmetric_case ha h₂ h ((mul_eq_zero.mp h₃).resolve_left h)
  rw [pair_signed (x:=a) (y:=5) (by rw [x]; decide)]
  rcases h₀ with he₀ | he₀
  · left
    rw [pair_sum (r:=r) (s:=s) (u:=2) (v:=4) (by rw [he₀]; decide)
      (by rw [y]; decide),repack]
  right
  rw [pair_sum (r:=r) (s:=s) (u:=-2) (v:=-4) (by rw [he₀]; decide)
    (by rw [y]; decide),repack]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end

module

public import Cyc22ReverseSquares

/-! The four positions consist of an opposite pair and two distinct residual coordinates. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {M N : Finset F}

theorem four (l : Layout M N) (hs : (∑ x ∈ N, x^2) = (4 : F))
    (ht : (∑ x ∈ N, (x^3-x)) = 0) :
    ∃ a r s : F, N = {a,-a,r,s} ∧ r ≠ s ∧
      (a^2=3 ∨ a^2=4 ∨ a^2=5 ∨ a^2=9) ∧
      2*a^2+r^2+s^2=4 ∧ (r+s)*(r^2-r*s+s^2-1)=0 := by
  obtain ⟨a,ha,hb,hab⟩ := opposite_pair l hs
  have hn : a ≠ 0 := by intro h; exact hab (by rw [h,neg_zero])
  let T := (N.erase a).erase (-a)
  have hb' : -a ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hc : T.card = 2 := by
    unfold T
    rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha,l.small]
  obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hc
  have ne (f : F → F) : (∑ x ∈ N, f x) = f a + (f (-a) + (f r + f s)) := by
    rw [← Finset.add_sum_erase N f ha,← Finset.add_sum_erase (N.erase a) f hb']
    change _ + (_ + ∑ x ∈ T, f x) = _
    rw [he,Finset.sum_insert (by simpa using hrs),Finset.sum_singleton]
  have hN : N = {a,-a,r,s} := by
    rw [← he]
    unfold T
    rw [Finset.insert_erase hb',Finset.insert_erase ha]
  refine ⟨a,r,s,hN,hrs,small_square l ha hn,?_,?_⟩
  · rw [ne] at hs
    calc
      _ = a^2 + ((-a)^2 + (r^2+s^2)) := by ring
      _ = 4 := hs
  rw [ne] at ht
  calc
    _ = (a^3-a) + (((-a)^3-(-a)) + ((r^3-r)+(s^3-s))) := by ring
    _ = 0 := ht

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end

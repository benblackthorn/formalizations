module

public import Cyc22SquareKeelInverse

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem marked_pair {S : Finset Key} {h : Key} (s : S.card=3) (k : h∈S) :
    ∃ a b : Key,a≠h ∧ b≠h ∧ a≠b ∧ S={h,a,b} := by
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp
    (show (S.erase h).card=2 by rw [Finset.card_erase_of_mem k,s])
  have an : a≠h := (Finset.mem_erase.mp (show a∈S.erase h by rw [e]; simp)).1
  have bn : b≠h := (Finset.mem_erase.mp (show b∈S.erase h by rw [e]; simp)).1
  exact ⟨a,b,an,bn,ne,by rw [←e,Finset.insert_erase k]⟩

theorem full_preimage (b : Bool) {S : Finset Key} {h : Key}
    (s : S.card=3) (m : h∈S) :
    ∃ (x : FullFrame) (i : Fin 5),x.1=b ∧ x.2.1=h ∧ travel (fullMap x) (prongs i)=S := by
  obtain ⟨u,v,un,vn,ne,t⟩ := marked_pair s m
  have e : u-h≠v-h := fun k => ne (by linear_combination k)
  obtain ⟨i,r,z⟩ := cross_pair (sub_ne_zero.mpr un) (sub_ne_zero.mpr vn) e
  refine ⟨(b,h,r),i,rfl,rfl,?_⟩
  rw [full_image,t]
  change ({h,fullSpan r+h,fullSpan r*ratioWord i+h}:Finset Key)={h,u,v}
  rcases z with ⟨l,p⟩|⟨l,p⟩
  · rw [p,l,sub_add_cancel,sub_add_cancel]
  · rw [p,l,sub_add_cancel,sub_add_cancel]
    ext y
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_congr Iff.rfl or_comm

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect

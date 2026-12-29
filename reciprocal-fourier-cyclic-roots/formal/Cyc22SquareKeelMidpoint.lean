module

public import Cyc22SquareKeelAntipodes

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

theorem mid_form (u v : Key) :
    (6*(u-v)+6*(u+v)=u) ∧ (-(6*(u-v))+6*(u+v)=v) := by
  have k : (2:Key)*6=1 := by decide
  constructor
  · linear_combination u*k
  · linear_combination v*k

theorem half_preimage (b : Bool) {S : Finset Key} (s : S.card=2) :
    ∃ x : HalfFrame, x.1=b ∧ travel (halfMap x) Y=S := by
  obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.mp s
  have n := mul_ne_zero (by decide : (6:Key)≠0) (sub_ne_zero.mpr ne)
  obtain ⟨i,p⟩ := half_cover _ n
  refine ⟨(b,6*(u+v),i),rfl,?_⟩
  rw [half_image]
  change ({halfSpan i+6*(u+v),-halfSpan i+6*(u+v)} : Finset Key) = {u,v}
  obtain ⟨a,c⟩ := mid_form u v
  rcases p with h|h
  · rw [h,a,c]
  · rw [h,neg_neg,a,c]
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_comm

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect

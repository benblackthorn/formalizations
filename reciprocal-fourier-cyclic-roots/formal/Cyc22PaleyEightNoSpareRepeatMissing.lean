module

public import Cyc22PaleyEightNoSpareRepeatSkew

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.moments (f : Fixed q X C D A B) :
    moment Xᶜ 1 = 0 ∧ moment Xᶜ 2 = 8 ∧ moment Xᶜ 3 = 0 := by
  obtain ⟨e,m,h,u,k⟩ := f.edges
  obtain ⟨z,w,t,v,d,i,j⟩ := omit_twice f.vacant
  have ne := i.diff j d
  have l := f.prices k i.clean i.sub
  have r := f.prices k j.clean j.sub
  rw [← u] at l r
  have second : powerAt (Sites e) m 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [sub_mul,l.second,r.second,sub_zero,mul_zero]
  obtain ⟨n,s⟩ := h.pivot l.first second
  obtain ⟨a,p⟩ := front i j ne (l.third_law second n) (r.third_law second n)
  exact ⟨a,p,third_moment h l.first second ne
    (i.skew a p (l.fourth_law second n s)) (j.skew a p (r.fourth_law second n s))⟩

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

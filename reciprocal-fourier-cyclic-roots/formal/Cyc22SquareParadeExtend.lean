module

public import Cyc22SquareParadePullback

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

theorem original_nz {l : Bool} {U : Shore} {X Y : Finset Key}
    (lo : presents U l X Y) (f : Bool) {w : ↥U → ℂ} (nz : w≠0) :
    (∃ x∈X,recoverLong U w l x≠0) ∨ (∃ y∈Y,recoverShort U w l f y≠0) := by
  by_contra none
  apply nz
  funext i
  have k := original_row lo w f i
  rw [←k]
  rcases Over.display lo i.property with ⟨x,h,e⟩|⟨y,h,e⟩
  · have empty : recoverLong U w l x=0 := by
      by_contra z
      exact none (.inl ⟨x,h,z⟩)
    change _ = (0:ℂ)
    rw [←e,bundle,draw_here _ h,draw_reverse,empty,mul_zero,add_zero]
  · have empty : recoverShort U w l f y=0 := by
      by_contra z
      exact none (.inr ⟨y,h,z⟩)
    change _ = (0:ℂ)
    rw [←e,bundle,draw_away,draw_here _ h,empty,mul_zero,zero_add]

theorem line_wave {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (X : Finset Key) (u : Key → ℂ) (l k : Bool) (t : Key) :
    (∑ x∈X,u x*addr q (label k t) (label l x)) =
    factorBit k l*packet q X u t := by
  rw [packet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [addr,signed_entry hq,mul_comm t x]
  change _=factorBit k l*(u x*tone q (x*t))
  ring

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect

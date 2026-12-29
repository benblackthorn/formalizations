module

public import Cyc22SquareKeelRay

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

local instance primeKeelTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem ray_zero {s : Key} (nz : s≠0) : (∑ x : Key, ray s x)=0 := by
  let E : Key ≃ Key :=
    { toFun := fun t => t+1
      invFun := fun t => t-1
      left_inv := by intro t; simp
      right_inv := by intro t; simp }
  have h : (∑ x : Key,ray s x) * ray s 1=(∑ x : Key,ray s x) := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (E.sum_comp (ray s))
    apply Finset.sum_congr rfl
    intro i _
    exact ((ray_wave s).add i 1).symm
  have ne : ray s 1≠1 := by simpa only [ray,mul_one] using light_one s nz
  have e : (∑ x : Key,ray s x)*(ray s 1-1)=0 := by rw [mul_sub,h,mul_one,sub_self]
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)

theorem all_places {q : ℂ} (hq : IsPrimitiveRoot q 22) {P : Profile} {Z : FourSet}
    (h : evaluate (W q) P Z=0) (i : Key) (n : i≠0) :
    evaluate (ray i) P Z=0 := to_place (ray_wave i) (ray_zero n) hq h

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect

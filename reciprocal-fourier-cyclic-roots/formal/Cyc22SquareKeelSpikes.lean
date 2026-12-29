module

public import Cyc22SquareKeelPulse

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

theorem vacant_cost (q : ℂ) {P : Profile} (v : P.joint=false) (Z : FourSet) :
    evaluate (W q) P Z =
    test (another q P.i) (another q P.j)
      (spike q P.N 1) (spike q P.N 10) Z.a Z.b Z.c Z.d := by
  have h : limbs (W q) P = spike q P.N 1 := by
    funext z
    simp only [limbs,v,Bool.false_eq_true,ite_false,original_burst]
  have k : rest (W q) P = spike q P.N 10 := by
    funext z
    simp only [rest,v,Bool.false_eq_true,ite_false,original_burst]
  rw [evaluate,h,k]; rfl

theorem touched_cost (q : ℂ) {P : Profile} (v : P.joint=true) (Z : FourSet) :
    evaluate (W q) P Z =
    test (another q P.i) (another q P.j)
      (singleSpike q P.N 1 10 0) (another q P.w) Z.a Z.b Z.c Z.d := by
  have h : limbs (W q) P = singleSpike q P.N 1 10 0 := by
    funext z
    simp only [limbs,v,ite_true,singleSpike,ratio,mul_zero,W_zero,one_mul,original_burst]
  have k : rest (W q) P = another q P.w := by
    funext z
    simp only [rest,v,ite_true,another]
  rw [evaluate,h,k]; rfl

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect

module

public import Cyc22SquareParadeExtend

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

theorem bundle_at {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {l : Bool} {U : Shore} {X Y : Finset Key}
    (lo : presents U l X Y) (f k : Bool) (u v : Key → ℂ) (t : Key) :
    (∑ i : ↥U,bundle l f X Y u v i.val*addr q (label k t) i.val) =
      factorBit k l*(packet q X u t +
        factorBit true f*factorBit true k*packet q Y v t) := by
  rw [split_bundle lo f u v (fun i => addr q (label k t) i),
    line_wave hq,line_wave hq]
  cases l <;> cases f <;> cases k <;> simp [factorBit] <;> ring

theorem observed {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {l : Bool} {U V : Shore} {X Y : Finset Key}
    (lo : presents U l X Y) (f k : Bool) {w : ↥U → ℂ}
    (null : (block q V U).mulVec w=0) {t : Key} (seen : label k t∈V) :
    packet q X (recoverLong U w l) t +
      factorBit true f*factorBit true k*packet q Y (recoverShort U w l f) t=0 := by
  have c : factorBit k l≠0 := by cases k <;> cases l <;> simp [factorBit]
  refine (mul_eq_zero.mp ?_).resolve_left c
  rw [←bundle_at hq lo]
  have e := congrFun null (⟨_,seen⟩:↥V)
  rw [Matrix.mulVec,dotProduct] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  change bundle l f X Y _ _ i.val * addr q (label k t) i.val =
    addr q (label k t) i.val * w i
  rw [original_row lo,mul_comm]

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect

module

public import Cyc22SquareParadePairing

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

/-- Extension of a function on a shore by zero. -/
@[expose] noncomputable def extend (U : Shore) (w : ↥U → ℂ) (s : Site) :=
  if h : s∈U then w ⟨s,h⟩ else 0

/-- Values of the extended shore function on the longer layer. -/
@[expose] noncomputable def recoverLong (U : Shore) (w : ↥U → ℂ) (l : Bool) (x : Key) :=
  extend U w (label l x)

/-- Parity-adjusted values of the extended shore function on the shorter layer. -/
@[expose] noncomputable def recoverShort (U : Shore) (w : ↥U → ℂ) (l f : Bool) (y : Key) :=
  factorBit true f*extend U w (label (!l) y)

theorem square_bit (f : Bool) (c : ℂ) :
    factorBit true f * (factorBit true f*c)=c := by
  cases f <;> simp [factorBit]

theorem original_row {l : Bool} {U : Shore} {X Y : Finset Key}
    (lo : presents U l X Y) (w : ↥U → ℂ) (f : Bool) (i : ↥U) :
    bundle l f X Y (recoverLong U w l) (recoverShort U w l f) i.val=w i := by
  have k : extend U w i.val=w i := by simp [extend,i.property]
  refine Eq.trans ?_ k
  rcases Over.display lo i.property with ⟨x,h,e⟩|⟨y,h,e⟩
  · rw [←e,bundle,draw_here _ h,draw_reverse,mul_zero,add_zero]
    rfl
  · rw [←e,bundle,draw_away,draw_here _ h,zero_add,recoverShort,square_bit]

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect

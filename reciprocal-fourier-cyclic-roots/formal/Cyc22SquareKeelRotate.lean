module

public import Cyc22SquareKeelSignedRank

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

/-- Translation of an integer coefficient vector on the key field. -/
@[expose] def rotate (x : Key) (c : Coeff) : Coeff := fun t => c (t-x)

section
variable {R : Type} [CommRing R] {f : Key → R}

theorem mass_plus (c d : Coeff) (g : Key → R) :
    mass (c+d) g = mass c g + mass d g := by
  simp only [mass,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem mass_product (hf : Wave f) (c d : Coeff) :
    mass (times c d) f = mass c f * mass d f := by
  rw [mass_times]
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf.add]
  ring

theorem mass_rotate (hf : Wave f) (x : Key) (c : Coeff) :
    mass (rotate x c) f = f x * mass c f := by
  have e : rotate x c=times (pulse x) c := by
    funext z
    simp [rotate,times,pulse,ite_mul]
  rw [e,mass_product hf,mass_pulse]
end

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect

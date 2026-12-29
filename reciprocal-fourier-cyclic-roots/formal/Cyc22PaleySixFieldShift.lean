module

public import Cyc22PaleySixFieldJoint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

/-- The parameter s is the normalized site on the smaller parity.
The nonzero multiplier h is the same frequency scale λd at both sites. -/
@[expose] def shift (r : Five) (h s : F) := r.map (fun x => h*(x-s))

/-- Equality of wave readings on the shifted major and minor lists. -/
@[expose] def hit (r : Five) (q : C22ProjectiveRoot) (h s : F) : Prop :=
  readAt (capWave q) (r.shift h s).major = readAt (capWave q) (r.shift h s).minor

variable (r : Five) (h s : F)

theorem shift_one : (r.shift h s).power 1 = h*(r.power 1-5*s) := by
  simp only [shift,map,power]
  ring

theorem shift_two : (r.shift h s).power 2 = h^2*(r.power 2-2*s*r.power 1+5*s^2) := by
  simp only [shift,map,power]
  ring

theorem shift_three : (r.shift h s).power 3 =
    h^3*(r.power 3-3*s*r.power 2+3*s^2*r.power 1-5*s^3) := by
  simp only [shift,map,power]
  ring

theorem shift_four : (r.shift h s).power 4 =
    h^4*(r.power 4-4*s*r.power 3+6*s^2*r.power 2-4*s^3*r.power 1+5*s^4) := by
  simp only [shift,map,power]
  ring

theorem low_equation {q : C22ProjectiveRoot} (hh : h ≠ 0) (hz : r.hit q h s) :
    r.power 2-2*s*r.power 1+5*s^2 = (r.power 1-5*s)^2 := by
  have hf := ((r.shift h s).joint_force hz).1
  rw [shift_two,shift_one,mul_pow] at hf
  exact mul_left_cancel₀ (pow_ne_zero 2 hh) hf

theorem high_equation {q : C22ProjectiveRoot} (hh : h ≠ 0) (hz : r.hit q h s)
    (h₁ : r.power 1 = 0) (h₂ : r.power 2 = -2) :
    2*(-5*s)*(r.power 3+6*s-5*s^3) - (-5*s)^4 -
      (r.power 4-4*s*r.power 3-12*s^2+5*s^4) = 0 := by
  have hf := ((r.shift h s).joint_force hz).2
  rw [shift_four,shift_three,shift_one,h₁,h₂] at hf
  apply mul_left_cancel₀ (pow_ne_zero 4 hh)
  linear_combination hf

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

module

public import Cyc22DigitsLabelCentralFlatJetFocus

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Componentwise dilation. All cross products here are
bilinear, not conjugate-linear. -/
abbrev MovesBy (s : ℂ) (w v : Vec ℂ) := ∀ i, v i = s * w i

variable {p t : ℂ} {l k w u : Vec ℂ}

theorem MovesBy.ne (h : MovesBy p l k) (hp : p ≠ 0) : k ≠ 0 ↔ l ≠ 0 := by
  apply not_congr
  constructor
  · intro he
    funext i
    exact (mul_eq_zero.mp ((h i).symm.trans (congrFun he i))).resolve_left hp
  · intro he
    funext i
    rw [h i,he,Pi.zero_apply,mul_zero]

theorem MovesBy.prod (h : MovesBy p l k) (g : MovesBy t w u) :
    MovesBy (p*t) (axle l w) (axle k u) := by
  intro i
  unfold MovesBy at h g
  fin_cases i <;> simp [axle,h,g] <;> ring

theorem MovesBy.form (h : MovesBy p l k) (g : MovesBy t w u) :
    act k u = (p*t) * act l w := by
  unfold MovesBy at h g
  simp only [act,h,g]
  ring

theorem stationary (l : Vec ℂ) : MovesBy 1 l l := fun i => (one_mul (l i)).symm

theorem MovesBy.coords (h : MovesBy p l k) (hp : p ≠ 0) :
    activeSlots k = activeSlots l := by
  ext i
  rw [slot_mem,slot_mem,h i]
  exact not_congr (mul_eq_zero.trans (or_iff_right hp))

theorem MovesBy.axes (h : MovesBy p l k) (hp : p ≠ 0) : raySlots k = raySlots l := by
  classical
  ext i
  simp only [raySlots,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (h.prod (stationary _)).ne (mul_ne_zero hp one_ne_zero)

open C22Digits.Center (sign sign_mul)

variable (h a : F) (y : Labels) (r s : F)

theorem move_point :
    MovesBy (sign a) (point y r) (point (changeThree h a y) (changeKey h a r)) := by
  intro i
  change sign ((h+a*y i)-(h+a*r)) = sign a * sign (y i-r)
  rw [show h + a*y i - (h+a*r) = a*(y i-r) by ring,sign_mul]

theorem move_normal :
    MovesBy (sign a) (normal y r) (normal (changeThree h a y) (changeKey h a r)) := by
  simpa only [one_mul] using (stationary ones).prod (move_point h a y r)

theorem move_ray :
    MovesBy (sign a) (ray y r s)
      (ray (changeThree h a y) (changeKey h a r) (changeKey h a s)) := by
  intro i
  simp only [ray,Pi.sub_apply,move_point h a y r i,move_point h a y s i,mul_sub]

theorem move_cross :
    br (ray (changeThree h a y) (changeKey h a r) (changeKey h a s))
      (point (changeThree h a y) (changeKey h a r)) ones =
      (sign a*sign a)*br (ray y r s) (point y r) ones := by
  rw [ray_sign,ray_sign,← normal_read,← normal_read,
    (move_point h a y s).form (move_normal h a y r),mul_neg]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

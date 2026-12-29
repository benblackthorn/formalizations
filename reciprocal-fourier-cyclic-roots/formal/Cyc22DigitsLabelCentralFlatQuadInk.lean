module

public import Cyc22DigitsLabelCentralFlatQuadJoint
public import Cyc22DigitsLabelCentralFlatJetFrame

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

open C22Digits.Center (sign_mul scale_ne scale_conj sign_ne real_sign separate)
open scoped ComplexConjugate

/-- Common affine transformation of the four quartet coordinates. -/
abbrev shift4 (r a : F) (y : Quartet) : Quartet :=
  (changeKey r a y.1,changeThree r a y.2)

theorem shift_sites (r a : F) (y : Quartet) :
    positions (shift4 r a y) = changeKeys r a (positions y) := by
  simp only [positions,Sites,changeThree,changeKeys,Finset.image_insert,
    Finset.image_singleton]

theorem shift_clean (r : F) (ha : a ≠ 0) (hy : Separated y) : Separated (shift4 r a y) := by
  refine ⟨?_,move_clean r ha hy.2⟩
  have he : Sites (changeThree r a y.2) = changeKeys r a (Sites y.2) := by
    simp only [Sites,changeThree,changeKeys,Finset.image_insert,Finset.image_singleton]
  change changeKey r a y.1 ∉ Sites (changeThree r a y.2)
  rw [he,change_mem r ha]
  exact hy.1

/-- Character sign at the scale times the factor for the selected tone. -/
abbrev ink (q : C22ProjectiveRoot) (d : Bool) (a : F) := scale q (tone d) * sign a

theorem ink_ne (q : C22ProjectiveRoot) (d : Bool) (ha : a ≠ 0) : ink q d a ≠ 0 :=
  mul_ne_zero (scale_ne q (tone_ne d)) (sign_ne ha)

theorem ink_conj (q : C22ProjectiveRoot) (d : Bool) (a : F) :
    conj (ink q d a) = -ink q d a := by
  rw [ink,map_mul,scale_conj,real_sign,neg_mul]

/-- Complex combination of two integers using one free scalar. -/
abbrev mix (s : ℂ) (i j : ℤ) : ℂ := (i : ℂ) + s*(j : ℂ)

theorem ink_zero (q : C22ProjectiveRoot) (d : Bool) (ha : a ≠ 0) (i j : ℤ) :
    mix (ink q d a) i j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro hz
    have hh := separate (ink_ne q d ha) (ink_conj q d a)
      (show conj (j : ℂ) = (j : ℂ) by simp)
      (show conj (-(i : ℂ)) = -(i : ℂ) by simp) (eq_neg_of_add_eq_zero_right hz)
    exact ⟨Int.cast_eq_zero.mp (neg_eq_zero.mp hh.2),Int.cast_eq_zero.mp hh.1⟩
  rintro ⟨rfl,rfl⟩
  simp [mix]

theorem constant_steady (q : C22ProjectiveRoot) (i : ℤ) : Steady q (i : ℂ) := by
  refine ⟨multiple i (spot 0),fun k _ => ?_⟩
  rw [priceAt,multiple_at,pair_spot,mul_zero,capWave_zero,mul_one]

theorem ink_steady (q : C22ProjectiveRoot) (d : Bool) (a : F) (i j : ℤ) :
    Steady q (mix (ink q d a) i j) :=
  Steady.add (constant_steady _ _) (Steady.mul
    (Steady.mul (steady_scale _ _) (steady_sign _ _)) (constant_steady _ _))

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

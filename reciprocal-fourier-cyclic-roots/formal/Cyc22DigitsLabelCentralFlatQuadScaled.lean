module

public import Cyc22DigitsLabelCentralFlatQuadTint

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

variable {l m : Four ℤ} {j w : ℕ}

open C22Digits.Center (sign_mul)

theorem sign_shift (r a y x : F) :
    sign (changeKey r a y - changeKey r a x) = sign a * sign (y-x) := by
  rw [show changeKey r a y - changeKey r a x = a*(y-x) by unfold changeKey; ring,sign_mul]

theorem tint_row (r a : F) (y : Quartet) (s : ℂ) (l m : Four ℤ) (x : F) :
    row4 (shift4 r a y) (tint s l m) (changeKey r a x) =
      sign a * mix s (signedAt y l x) (signedAt y m x) := by
  simp only [row4,point,changeThree,act,mix,signedAt,Int.cast_add,
    Int.cast_mul,intTone_cast,sign_shift]
  ring

/-- At the translated original label x, after multiplication
by the nonzero phase, the residual is a single nonzero scale
times a mixed integer. There is no characteristic reduction. -/
theorem tint_residual (q : C22ProjectiveRoot) (d : Bool) (r a : F) (y : Quartet)
    (hl : mass4 l = 0) (m : Four ℤ) (x : F) :
    residual4 q (tone d) (shift4 r a y) (tint (ink q d a) l m) (changeKey r a x) =
      ink q d a * mix (ink q d a) (signedAt y l x - mass4 m) (signedAt y m x) := by
  rw [residual4,tint_row,tint_sum,hl]
  simp only [mix,ink,Int.cast_zero,Int.cast_sub]
  ring

/-- Sites at which the signed reading equals the prescribed level. -/
abbrev signedZeros (y : Quartet) (l m : Four ℤ) : Keys :=
  Finset.univ.filter fun x => signedAt y l x = mass4 m ∧ signedAt y m x = 0

theorem tint_iff (q : C22ProjectiveRoot) (d : Bool) (r : F) (ha : a ≠ 0) (y : Quartet)
    (hl : mass4 l = 0) (m : Four ℤ) (x : F) :
    residual4 q (tone d) (shift4 r a y) (tint (ink q d a) l m) x = 0 ↔
      x ∈ changeKeys r a (signedZeros y l m) := by
  obtain ⟨u,rfl⟩ : ∃ u, changeKey r a u = x := (changeEquiv r ha).surjective x
  rw [tint_residual q d r a y hl,mul_eq_zero,or_iff_right (ink_ne q d ha),ink_zero q d ha,
    sub_eq_zero,change_mem r ha,signedZeros,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

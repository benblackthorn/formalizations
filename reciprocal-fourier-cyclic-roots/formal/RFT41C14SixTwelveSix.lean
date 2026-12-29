module

public import RFT41C14SixTwelveNeed

public section

/- Sixth moment of the exact zero-augmentation word after centering omissions. The pair-sum
slope is always a unit. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {ψ : ℂ} {X Y M N : Finset I} {h a b c d x y l : I}

theorem alt_sym12 {R : Type*} [CommRing R] (f : I → R) (a b x l : I) :
    alt12 f a b x 0 l (-l) =
      (f (l*(a-b))-f (-(l*(a-b)))) + (f (l*(x-a))-f (-(l*(x-a)))) +
      (f (l*(b-x))-f (-(l*(b-x)))) := by
  rw [alt12,show a*l+b*(-l)+x*0=l*(a-b) by ring,
    show a*(-l)+b*l+x*0= -(l*(a-b)) by ring,
    show a*(-l)+b*0+x*l=l*(x-a) by ring,
    show a*0+b*(-l)+x*l= -(l*(b-x)) by ring,
    show a*0+b*l+x*(-l)=l*(b-x) by ring,
    show a*l+b*0+x*(-l)= -(l*(x-a)) by ring]
  ring

/-- Difference of the sixth-power expressions at opposite displacements. -/
def gapSix (t z : I) := shiftPower 6 t z - shiftPower 6 t (-z)

theorem closed_six (t z w v : I) (sum : z+w+v=0) :
    gapSix t z + gapSix t w + gapSix t v =
      60*t*z*w*v*(4*t^2+z^2+w^2+v^2) := by
  have e : v= -(z+w) := by linear_combination sum
  rw [e]
  unfold gapSix shiftPower
  ring

/-- Quadratic weight from the scaled displacement and three squared differences. -/
def weight12 (a b d l x : I) :=
  4*(d*x)^2+(l*(a-b))^2+(l*(x-a))^2+(l*(b-x))^2

theorem alt_six (a b x d l : I) :
    alt12 (shiftPower 6 (d*x)) a b x 0 l (-l) =
    60*d*l^3*(b-a)*rootPoly12 a b x*weight12 a b d l x := by
  rw [alt_sym12]
  change gapSix (d*x) (l*(a-b)) + gapSix (d*x) (l*(x-a)) +
      gapSix (d*x) (l*(b-x)) = _
  rw [closed_six (d*x) (l*(a-b)) (l*(x-a)) (l*(b-x)) (by ring)]
  unfold weight12 rootPoly12
  ring

theorem slope_unit12 (nd : d≠0) (nl : l≠0) : 2*d^2+l^2≠0 := by
  intro e
  have ed : d^6=1 := ZMod.pow_card_sub_one_eq_one nd
  have el : l^6=1 := ZMod.pow_card_sub_one_eq_one nl
  apply (show (9:I)≠0 by decide)
  linear_combination ((2*d^2)^2-(2*d^2)*l^2+l^4)*e - 8*ed - el

theorem row_slope12 (hp : IsPrimitiveRoot ψ 7) (w : Wing12 Y h x y)
    (r : Axis12 M N c d) (v : Void12 (X ∪ Y) h a b)
    (u : Omit12 M c 0 l (-l)) (nl : l≠0)
    (zero : response12 ψ a b x 0 l (-l) d + response12 ψ a b y 0 l (-l) d=0) :
    (2*d^2+l^2)*(x+y)=l^2*(a+b) := by
  have pair := pair_guard12 hp r.nd v.ab u.live zero
  have e := test12 hp zero 6
  rw [alt_six,alt_six] at e
  have nz := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (60:I)≠0 by decide) r.nd) (pow_ne_zero 3 nl))
    (sub_ne_zero.mpr v.ab.symm)
  have van : rootPoly12 a b x*weight12 a b d l x +
      rootPoly12 a b y*weight12 a b d l y=0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination e
  have eq : weight12 a b d l x = weight12 a b d l y := by
    apply mul_left_cancel₀ (w.root_ne v)
    linear_combination van - (weight12 a b d l y)*pair
  unfold weight12 at eq
  apply mul_left_cancel₀ (mul_ne_zero (show (2:I)≠0 by decide) (sub_ne_zero.mpr w.xy))
  linear_combination eq

end RF.T41.Fourteen.Rows.Six

module

public import Cyc22SquareNineUnitDegreeSix

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

namespace Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private def pairCoefficient (j : Fin 6) (a b c : Z) : Z :=
  match j.val with
  | 0 => a^6-b^6
  | 1 => 6*(a^5-b^5)*c
  | 2 => 15*(a^4-b^4)*c^2
  | 3 => 20*(a^3-b^3)*c^3
  | 4 => 15*(a^2-b^2)*c^4
  | _ => 6*(a-b)*c^5

private theorem pair_expansion (a b c t : Z) :
    (a+c*t)^6-(b+c*t)^6 =
      pairCoefficient 0 a b c + pairCoefficient 1 a b c*t +
      pairCoefficient 2 a b c*t^2 + pairCoefficient 3 a b c*t^3 +
      pairCoefficient 4 a b c*t^4 + pairCoefficient 5 a b c*t^5 := by
  simp only [pairCoefficient,show (0:Fin 6).val = 0 by decide,
    show (1:Fin 6).val = 1 by decide,show (2:Fin 6).val = 2 by decide,
    show (3:Fin 6).val = 3 by decide,show (4:Fin 6).val = 4 by decide,
    show (5:Fin 6).val = 5 by decide]
  ring

private def pairRead (j : Fin 6) (a b c d e y : Z) : Z :=
  pairCoefficient j (-a*d-b*e) (-a*e-b*d) (y-c)

/-- Alternating coefficient obtained from the three assignments of paired positions. -/
def unitCoeff (j : Fin 6) (a b c d e y : Z) : Z :=
  pairRead j a b c d e y - pairRead j a c b d e y + pairRead j b c a d e y

private theorem unit_expansion (a b c d e y t : Z) :
    unitSix a b c d e y t =
      unitCoeff 0 a b c d e y + unitCoeff 1 a b c d e y*t +
      unitCoeff 2 a b c d e y*t^2 + unitCoeff 3 a b c d e y*t^3 +
      unitCoeff 4 a b c d e y*t^4 + unitCoeff 5 a b c d e y*t^5 := by
  unfold unitSix unitPair6 unitExponent
  rw [pair_expansion,pair_expansion,pair_expansion]
  unfold unitCoeff pairRead
  ring

private theorem unit_at_first (a b c d e y : Z) : unitSix a b c d e y d = 0 := by
  unfold unitSix unitPair6
  have h1 : unitExponent a b c d e y d = unitExponent b c a e d y d := by
    unfold unitExponent; ring
  have h2 : unitExponent a b c e d y d = unitExponent a c b e d y d := by
    unfold unitExponent; ring
  have h3 : unitExponent a c b d e y d = unitExponent b c a d e y d := by
    unfold unitExponent; ring
  rw [h1,h2,h3]
  ring

private theorem unit_at_second (a b c d e y : Z) : unitSix a b c d e y e = 0 := by
  unfold unitSix unitPair6
  have h1 : unitExponent a b c d e y e = unitExponent a c b d e y e := by
    unfold unitExponent; ring
  have h2 : unitExponent a b c e d y e = unitExponent b c a d e y e := by
    unfold unitExponent; ring
  have h3 : unitExponent a c b e d y e = unitExponent b c a e d y e := by
    unfold unitExponent; ring
  rw [h1,h2,h3]
  ring

/-- Division by the two actual missing keys, with exact leading coefficient. -/
theorem unit_factor (a b c d e y : Z) (de : d ≠ e) :
    ∃ u v s : Z, ∀ t : Z,
      unitSix a b c d e y t =
        (t-d)*(t-e)*(u+v*t+s*t^2+unitCoeff 5 a b c d e y*t^3) := by
  let c0 := unitCoeff 0 a b c d e y
  let c1 := unitCoeff 1 a b c d e y
  let c2 := unitCoeff 2 a b c d e y
  let c3 := unitCoeff 3 a b c d e y
  let c4 := unitCoeff 4 a b c d e y
  let c5 := unitCoeff 5 a b c d e y
  let s := c4+(d+e)*c5
  let v := c3+(d+e)*s-d*e*c5
  let u := c2+(d+e)*v-d*e*s
  let r := c1+(d+e)*u-d*e*v
  let f := c0-d*e*u
  have division (t : Z) :
      unitSix a b c d e y t = (t-d)*(t-e)*(u+v*t+s*t^2+c5*t^3)+f+r*t := by
    rw [unit_expansion]
    change c0+c1*t+c2*t^2+c3*t^3+c4*t^4+c5*t^5 = _
    dsimp only [s,v,u,r,f]
    ring
  have h0 : 0 = f+r*d := by
    simpa only [unit_at_first,sub_self,zero_mul,zero_add] using division d
  have h1 : 0 = f+r*e := by
    simpa only [unit_at_second,sub_self,mul_zero,zero_mul,zero_add] using division e
  have z : r*(d-e)=0 := by
    calc
      _ = (f+r*d)-(f+r*e) := by ring
      _ = 0 := by rw [←h0,←h1,sub_self]
  have rz : r=0 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr de)
  have fz : f=0 := by simpa only [rz,zero_mul,add_zero] using h0.symm
  refine ⟨u,v,s,fun t => ?_⟩
  simpa only [fz,rz,zero_mul,add_zero] using division t

/-- Cubic in the test position with coefficients from three elementary symmetric functions. -/
@[expose] def tripleQ (a b c y : Z) : Z :=
  let e1 := a+b+c
  let e2 := a*b+a*c+b*c
  let e3 := a*b*c
  10*y^3-10*e1*y^2+5*(e1^2-e2)*y-(e1^3-2*e1*e2+e3)

private theorem divided_fifth (a b c y : Z) :
    (b-a)*(y-c)^5-(c-a)*(y-b)^5+(c-b)*(y-a)^5 =
      (b-a)*(c-a)*(c-b)*tripleQ a b c y := by
  unfold tripleQ
  ring

private theorem pair_top (a b c d e y : Z) :
    pairRead 5 a b c d e y = 6*(d-e)*(b-a)*(y-c)^5 := by
  simp only [pairRead,pairCoefficient,show (5:Fin 6).val = 5 by decide]
  ring

theorem unit_coeff_five (a b c d e y : Z) :
    unitCoeff 5 a b c d e y =
      6*(d-e)*(b-a)*(c-a)*(c-b)*tripleQ a b c y := by
  unfold unitCoeff
  rw [pair_top,pair_top,pair_top]
  calc
    _ = 6*(d-e)*((b-a)*(y-c)^5-(c-a)*(y-b)^5+(c-b)*(y-a)^5) := by ring
    _ = _ := by rw [divided_fifth]; ring

end Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

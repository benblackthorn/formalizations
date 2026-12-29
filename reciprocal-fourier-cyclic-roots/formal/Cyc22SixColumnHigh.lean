module

public import Cyc22SixColumnSquare

/-!
# Solve the four high coefficients without square-root choices
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem mod11 : (11:F) = 0 := by decide

private theorem cancel_two {x y : F} (h : 2*x = 2*y) : x = y :=
  mul_left_cancel₀ (show (2:F) ≠ 0 by decide) h

variable {P : Quintic} {m n : F} (g : Equations P m n)

include g

theorem Equations.b3 : P.b = 6*(1-P.t^2) := by
  apply cancel_two
  calc
    _ = 1-P.t^2 := eq_sub_of_add_eq g.eight
    _ = 2*(6*(1-P.t^2))-11*(1-P.t^2) := by ring
    _ = _ := by rw [mod11,zero_mul,sub_zero]

theorem Equations.c2 : P.c = 6*P.t*(1+P.t^2) := by
  apply cancel_two
  calc
    _ = 2*P.t-2*P.t*P.b := eq_sub_of_add_eq g.seven
    _ = 2*(6*P.t*(1+P.t^2))-11*(2*P.t) := by rw [g.b3]; ring
    _ = _ := by rw [mod11,zero_mul,sub_zero]

theorem Equations.d1 : P.d = 10-3*P.t^2-2*(P.t^2)^2 := by
  apply cancel_two
  calc
    _ = 1-P.b^2-2*P.t*P.c := eq_sub_of_add_eq (eq_sub_of_add_eq g.six)
    _ = 2*(10-3*P.t^2-2*(P.t^2)^2)-11*(5-6*P.t^2+4*(P.t^2)^2) := by
      rw [g.b3,g.c2]; ring
    _ = _ := by rw [mod11,zero_mul,sub_zero]

theorem Equations.e0 : P.e = P.t*(10+3*P.t^2+5*(P.t^2)^2) := by
  apply cancel_two
  calc
    _ = 2*P.t-2*P.b*P.c-2*P.t*P.d := eq_sub_of_add_eq (eq_sub_of_add_eq g.five)
    _ = 2*(P.t*(10+3*P.t^2+5*(P.t^2)^2))-11*(10*P.t-6*P.t*(P.t^2)^2) := by
      rw [g.b3,g.c2,g.d1]; ring
    _ = _ := by rw [mod11,zero_mul,sub_zero]

theorem Equations.first :
    4*(P.t^2)^3+2*(P.t^2)^2+10*P.t^2+9 = 0 := by
  calc
    _ = (2*P.t*P.e+2*P.b*P.d+P.c^2-1) -
        11*(10-10*P.t^2+8*(P.t^2)^2+6*(P.t^2)^3) := by
      rw [g.e0,g.b3,g.d1,g.c2]; ring
    _ = _ := by rw [g.four,mod11]; ring

theorem Equations.second :
    P.t*(4*(P.t^2)^3+8*(P.t^2)^2+7) = 0 := by
  calc
    _ = (2*P.b*P.e+2*P.c*P.d-2*P.t) -
        11*(P.t*(21-4*(P.t^2)^2-8*(P.t^2)^3)) := by
      rw [g.e0,g.b3,g.d1,g.c2]; ring
    _ = _ := by rw [g.three,mod11]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end

module

public import Cyc22SixColumnHigh

/-!
# The two remaining equations force the fifth power
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem force_square (t : F)
    (r : 4*(t^2)^3+2*(t^2)^2+10*t^2+9 = 0)
    (s : t*(4*(t^2)^3+8*(t^2)^2+7) = 0) : t^2 = 3 := by
  have hn : t ≠ 0 := by
    intro hz
    rw [hz] at r
    exact (by decide : 4*((0:F)^2)^3+2*((0:F)^2)^2+10*(0:F)^2+9 ≠ 0) r
  have ss := (mul_eq_zero.mp s).resolve_left hn
  have g : 6*(t^2)^2+t^2+9 = 0 := by
    calc
      _ = (4*(t^2)^3+8*(t^2)^2+7) - (4*(t^2)^3+2*(t^2)^2+10*t^2+9) +
          11*(1+t^2) := by ring
      _ = _ := by rw [ss,r,mod11]; ring
  have h : 5*(t^2-3) = 0 := by
    calc
      _ = (4*(t^2)^3+2*(t^2)^2+10*t^2+9) - (8*t^2+10)*(6*(t^2)^2+t^2+9) +
          11*(6+7*t^2+6*(t^2)^2+4*(t^2)^3) := by ring
      _ = _ := by rw [r,g,mod11]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide))

theorem fifth_unit {h : F} (hh : h^2 = 1) : h^5 = h := by
  calc
    _ = (h^2)^2*h := by ring
    _ = _ := by rw [hh,one_pow,one_mul]

theorem fifth_expand {h : F} (hh : h^2 = 1) (x : F) :
    (x-h)^5 = x^5-5*h*x^4+10*x^3-10*h*x^2+5*x-h := by
  calc
    _ = x^5-5*h*x^4+10*h^2*x^3-10*h*h^2*x^2+5*(h^2)^2*x-h^5 := by ring
    _ = _ := by rw [fifth_unit hh,hh]; ring

variable {P : Quintic} {m n : F}

theorem Equations.power (g : Equations P m n) :
    ∃ h : F, h^2 = 1 ∧ (∀ x : F, P.val x = (x-h)^5) ∧ m = 0 ∧ n^2 = h^2 := by
  have ht := force_square P.t g.first g.second
  let h := 2*P.t
  have hh : h^2 = 1 := by
    unfold h
    rw [mul_pow,ht]; decide
  have hb : P.b = -1 := by rw [g.b3,ht]; decide
  have hc : P.c = h := by
    rw [g.c2,ht]
    unfold h
    calc
      _ = (6*(1+3))*P.t := by ring
      _ = _ := by rw [show (6:F)*(1+3) = 2 by decide]
  have hd : P.d = 5 := by rw [g.d1,ht]; decide
  have he : P.e = -h := by
    rw [g.e0,ht,show (10:F)+3*3+5*3^2 = -2 by decide]
    unfold h
    ring
  refine ⟨h,hh,?_,?_,?_⟩
  · intro x
    rw [fifth_expand hh,Quintic.val,hb,hc,hd,he]
    calc
      _ = (x^5-5*h*x^4+10*x^3-10*h*x^2+5*x-h) +
          11*(P.t*x^4-x^3+h*x^2) := by unfold h; ring
      _ = _ := by rw [mod11,zero_mul,add_zero]
  · have hm : m^2 = 0 := by
      calc
        _ = 2*P.c*P.e+P.d^2-1 := g.two.symm
        _ = -2*h^2+24 := by rw [hc,he,hd]; ring
        _ = 0 := by rw [hh]; decide
    rw [pow_two,mul_eq_zero] at hm
    exact hm.elim id id
  · rw [← g.constant,he]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end

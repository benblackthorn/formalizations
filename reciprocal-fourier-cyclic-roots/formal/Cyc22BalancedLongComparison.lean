module

import Cyc22SixColumnHigh
public import Cyc22BalancedLocated

/-!
# Recover only the middle coefficients of the long prices, allowing any constant term
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The cubic coefficient in the quotient is zero for both required prices.
We never assert the remainder constant vanishes. -/
structure Middle (L : Long) (v : ℕ → F) (a b c d : F) : Prop where
  five : v 5 = 5*L.p*b+L.a*c+L.c*d
  four : v 4 = 5*L.p*a+L.a*b+L.b*c+L.f*d
  three : v 3 = L.a*a+L.b*b+L.c*c
  two : v 2 = L.b*a+L.c*b+L.f*c

theorem compare_ten {P : Panel} {h : Tab} (s : Lift P.cut h)
    (v : ℕ → F) (hv : ConstantOn P.C (poly v 10)) (a b c d : F)
    (t₆ : v 6 = a+5*(model h).p*c+(model h).b*d)
    (t₇ : v 7 = b+(model h).a*d)
    (t₈ : v 8 = c+5*(model h).p*d)
    (t₉ : v 9 = 0) (t₁₀ : v 10 = d) :
    Middle (model h) v a b c d := by
  let L := model h
  obtain ⟨k,hk⟩ := hv
  have eq (x : F) (hx : x ∈ P.C) :
      (v 0-k-L.f*a)+x*(v 1-(L.c*a+L.f*b))+
      x^2*(v 2-(L.b*a+L.c*b+L.f*c))+x^3*(v 3-(L.a*a+L.b*b+L.c*c))+
      x^4*(v 4-(5*L.p*a+L.a*b+L.b*c+L.f*d))+x^5*(v 5-(5*L.p*b+L.a*c+L.c*d)) = 0 := by
    have he : L.val x = 0 := model_root s x hx
    calc
      _ = poly v 10 x-k-L.val x*(a+b*x+c*x^2+d*x^4) := by
        rw [poly_10,t₆,t₇,t₈,t₉,t₁₀,Long.val]
        unfold L
        ring
      _ = 0 := by rw [hk x hx,he]; ring
  obtain ⟨he,hf,hg,hh,_⟩ := six_small P _ _ _ _ _ _ eq
  exact ⟨sub_eq_zero.mp he,sub_eq_zero.mp hf,sub_eq_zero.mp hg,sub_eq_zero.mp hh⟩

/-- Here v = H[6,2] is still free. -/
theorem Located.eight {P : Panel} {h : Tab} (g : Located P h) :
    Middle (model h) (Uc h 8) (2*(model h).p+9*H h 6 2) 0 4 0 := by
  let v : ℕ → F := fun j => if j ≤ 8 then Uc h 8 j else 0
  have hv : ConstantOn P.C (poly v 10) := by
    refine ⟨0,?_⟩
    intro x hx
    have ht := Ulow g.lift (by decide : 8 < 10) x hx
    rw [poly_8] at ht
    rw [poly_10]
    simpa [v] using ht
  have t₆ : v 6 = (2*(model h).p+9*H h 6 2)+5*(model h).p*4+(model h).b*0 := by
    change fi 6*H h 6 2 = _
    rw [fi_6]
    calc
      _ = ((2*(model h).p+9*H h 6 2)+5*(model h).p*4+(model h).b*0) -
          11*(2*(model h).p) := by ring
      _ = _ := by rw [eleven,zero_mul,sub_zero]
  have t₇ : v 7 = 0+(model h).a*0 := by
    change fi 7*H h 7 1 = _
    rw [g.H71]
    ring
  have t₈ : v 8 = 4+5*(model h).p*0 := by
    change fi 8*H h 8 0 = _
    rw [g.H80,fi_8,mul_zero,add_zero]; decide
  have m := compare_ten g.lift v hv (2*(model h).p+9*H h 6 2) 0 4 0 t₆ t₇ t₈ rfl rfl
  exact ⟨m.five,m.four,m.three,m.two⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end

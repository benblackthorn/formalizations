module

public import Cyc22ReverseIntegralScale

/-! The original annihilator kills the two hole columns and every edited column. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

theorem price_sub (w f g : Signal) :
    price w (fun e => f e - g e) = price w f - price w g := by
  simp only [price,mul_sub,Finset.sum_sub_distrib]

theorem price_scale (w f : Signal) (c : ℂ) :
    price w (fun e => c*f e) = c*price w f := by
  unfold price
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem price_echo {q : C22ProjectiveRoot} {k : F} {E Y D : Keys} {w : Signal}
    (h : Weight q k E Y D w) (t : F) :
    price w (fun e => echo q k (t-e)) = 0 := by
  have r (e : F) : echo q k (t-e) =
      phase q k t * phase q k (-e) + phase q k (-t) * phase q k e := by
    rw [phase_mul,phase_mul,echo,show -t+e=-(t-e) by ring,sub_eq_add_neg]
  simp_rw [r]
  have a (f g : Signal) :
      price w (fun e => f e + g e) = price w f + price w g := by
    simp only [price,mul_add,Finset.sum_add_distrib]
  rw [a,price_scale,price_scale,h.second,h.first,mul_zero,mul_zero,zero_add]

/-- Evaluate the polynomial family at the difference between the root and one. -/
noncomputable abbrev tagged (q : C22ProjectiveRoot) (v : F → ℤ[X]) : Signal :=
  fun e => atInt (gap q) (v e)

theorem Weight.axis_zero {q : C22ProjectiveRoot} {k : F} {E Y D : Keys}
    {w : Signal} (h : Weight q k E Y D w) :
    price w (tagged q (axis k)) = 0 := by
  rw [show tagged q (axis k) = phase q k from funext (axis_value q k)]
  exact h.first

theorem Weight.cross_zero {q : C22ProjectiveRoot} {k : F} {E Y D : Keys}
    {w : Signal} (h : Weight q k E Y D w) :
    price w (tagged q (cross k)) = 0 := by
  apply mul_left_cancel₀ (gap_live q)
  rw [mul_zero,← price_scale]
  simp only [tagged,cross_value]
  rw [price_sub,h.first,h.second,sub_zero]

theorem Weight.edit_zero {q : C22ProjectiveRoot} {k : F} {E D : Keys}
    {w : Signal} (h : Weight q k E rowFour D w) {t : F} (ht : t ∈ D) :
    price w (tagged q (edit k t)) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (gap_live q))
  rw [mul_zero,← price_scale]
  simp only [tagged,edit_value]
  rw [price_scale,price_sub,price_scale,price_scale,h.residual t ht,price_echo h,
    mul_zero,mul_zero,sub_zero,mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

module

public import Cyc22ReverseIntegralEdit

/-! The diagonal debit survives as an explicit degree-six term after clearing. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

private theorem regroup (p V L h G r : ℂ)
    (hv : 11*V = -p^10) (hl : p^2*L = h-2)
    (hg : G-2*h = (h-2)^2*(h+5)+11*(h-2)) :
    p^4 * (2*V*L^2*(h+5) - p^6*(2*(h-2) - r)) =
    V * (2*(G-11/2*r) - 4*h) := by
  calc
    _ = 2*V*(p^2*L)^2*(h+5) + (-p^10)*(2*(h-2)-r) := by ring
    _ = V * (2*((h-2)^2*(h+5)+11*(h-2)) - 11*r) := by rw [hl,← hv]; ring
    _ = _ := by rw [← hg]; ring

theorem edit_value (q : C22ProjectiveRoot) (k t e : F) :
    gap q ^ 4 * atInt (gap q) (edit k t e) =
      atInt (gap q) cycle * (2*restCol q k rowFour t e - 4*echo q k (t-e)) := by
  have he : atInt (gap q) (ticket (k*(t-e)) + ticket (-(k*(t-e)))) =
      echo q k (t-e) := by
    simp only [map_add,ticket_value,echo,phase,SevenField.FiveSide.chi,mul_neg]
  have hf : atInt (gap q) (ticket (k*(t-e)) + ticket (-(k*(t-e))) + 5) =
      echo q k (t-e) + 5 := by rw [map_add,he,map_ofNat]
  have hd : atInt (gap q) (if e=t then 1 else 0) =
      (if e=t then (1 : ℂ) else 0) := by by_cases h : e=t <;> simp [h]
  unfold edit
  simp only [map_mul,map_pow,map_sub,map_ofNat,variable_at,hd,he,hf]
  exact regroup _ _ _ _ _ _ (cycle_price q) (slack_value q k (t-e)) (echoes_edit q k (t-e))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

module

public import RFT31B30Original

import RFT31LiteralTap

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open RFT31.OriginalSix.LiteralTap renaming tap → tap34

/-- The original W[0],V[0] in row [4], time labels paired at offset 13.
In particular 7,11 and 8 have opposite colour order within F. -/
theorem raw_A34 (q z w : ℂ) :
    wave p34A q z w =
      (1+w^13)+(q^4+w^13*q^8)*(w^2+w^6)+(q^8+w^13*q^4)*w^5 +
      z⁻¹*((q^3+w^13*q^9)*dBlock w + (q+w^13*q^11)*eBlock w +
        (q^7+w^13*q^5)*(w^7+w^11) + (q^5+w^13*q^7)*w^8) := by
  unfold wave
  simp only [Label, Fin.sum_univ_succ, Fin.sum_univ_zero]
  let t := tap34 q z w
  change
    t 0 0 0 + (t 1 3 (-1) + (t 2 4 0 + (
    t 3 3 (-1) + (t 4 1 (-1) + (t 5 8 0 + (
    t 6 4 0 + (t 7 7 (-1) + (t 8 5 (-1) + (
    t 9 3 (-1) + (t 10 1 (-1) + (t 11 7 (-1) + (
    t 12 1 (-1) + (t 13 0 0 + (t 14 9 (-1) + (
    t 15 8 0 + (t 16 9 (-1) + (t 17 11 (-1) + (
    t 18 4 0 + (t 19 8 0 + (t 20 5 (-1) + (
    t 21 7 (-1) + (t 22 9 (-1) + (t 23 11 (-1) + (
    t 24 5 (-1) + (t 25 11 (-1) + (0)))))))))))))))))))))))))) = _
  simp only [t,tap34,dBlock,eBlock,zpow_zero,zpow_neg_one]
  ring

theorem antipodes34 {q x : ℂ} (hq : IsPrimitiveRoot q 12)
    (hx : x^13=1) (z : ℂ) :
    wave p34A q z x =
      (2-qBlock x)+(q^3*z⁻¹)*skew31 q*(eBlock x-fBlock x) ∧
    wave p34A q z (-x) =
      -(skew31 q)*qBlock x+(q^3*z⁻¹)*(-2*dBlock x+eBlock x+fBlock x) := by
  have h6 := colour_six hq
  have s := (colour_pair hq).uv_sum
  have b : q^5 = -q^11 := by linear_combination q^5*h6
  have c : q^7 = -q := by linear_combination q*h6
  have d : q^9 = -q^3 := by linear_combination q^3*h6
  have hp : q+q^11=q^3*skew31 q := by
    unfold skew31
    linear_combination c
  have hm : q-q^11=q^3 := by
    linear_combination q*s - q^3*h6 - b
  constructor
  · rw [raw_A34,hx,b,c,d]
    unfold dBlock eBlock fBlock qBlock
    linear_combination (x^2+x^5+x^6)*s +
      z⁻¹*(x^4+x^10+x^12-x^7-x^8-x^11)*hp
  · have hn : (-x)^13= -1 := by linear_combination -hx
    rw [raw_A34,hn,b,c,d]
    unfold dBlock eBlock fBlock qBlock skew31
    linear_combination z⁻¹*(x^4+x^10+x^12+x^7+x^8+x^11)*hm

end RFT31.OriginalSix.Pilot

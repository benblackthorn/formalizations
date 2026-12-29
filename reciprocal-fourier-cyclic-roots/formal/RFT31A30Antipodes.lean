module

public import RFT31A31Phase

import RFT31LiteralTap

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open RFT31.OriginalSix.LiteralTap renaming tap → tap30

/-- Pair the literal labels i and i+13. The second column in every
pair contributes the factor w¹³, including the pair at i=3. -/
theorem raw_A30 (q z w : ℂ) :
    wave p30A q z w =
      (1+w^13)*w^3 + (q^4+w^13*q^8)*(w^5+w^9) + (q^8+w^13*q^4)*w^8 +
      (q^3*z)*((q^8+w^13*q^4)*(1+w+w^2+w^11) +
        (q^4+w^13*q^8)*(w^7+w^10) + (1+w^13)*(w^4+w^6+w^12)) := by
  unfold wave
  simp only [Label, Fin.sum_univ_succ, Fin.sum_univ_zero]
  let t := tap30 q z w
  change
    t 0 11 1 + (t 1 11 1 + (t 2 11 1 + (
    t 3 0 0 + (t 4 3 1 + (t 5 4 0 + (
    t 6 3 1 + (t 7 7 1 + (t 8 8 0 + (
    t 9 4 0 + (t 10 7 1 + (t 11 11 1 + (
    t 12 3 1 + (t 13 7 1 + (t 14 7 1 + (
    t 15 7 1 + (t 16 0 0 + (t 17 3 1 + (
    t 18 8 0 + (t 19 3 1 + (t 20 11 1 + (
    t 21 4 0 + (t 22 8 0 + (t 23 11 1 + (
    t 24 7 1 + (t 25 3 1 + (0)))))))))))))))))))))))))) = _
  simp only [t, tap30, zpow_zero, zpow_one]
  ring

/-- The same x³, not (−x)³, factors out on both slots.
On the negative slot both height blocks acquire the same skew. -/
theorem antipodes30 {q x : ℂ} (hs : q^4+q^8 = -1) (hx : x^13=1) (z : ℂ) :
    wave p30A q z x =
      x^3*((2-qBlock x)+(q^3*z)*(2*dBlock x-eBlock x-fBlock x)) ∧
    wave p30A q z (-x) =
      x^3*skew31 q*(qBlock x+(q^3*z)*(eBlock x-fBlock x)) := by
  constructor
  · rw [raw_A30, hx]
    unfold qBlock dBlock eBlock fBlock
    linear_combination
      (x^5+x^8+x^9+(q^3*z)*(1+x+x^2+x^7+x^10+x^11))*hs +
      (q^3*z)*(1+x+x^2)*hx
  · have hn : (-x)^13 = -1 := by linear_combination -hx
    rw [raw_A30, hn]
    unfold qBlock eBlock fBlock skew31
    linear_combination -(q^8-q^4)*(q^3*z)*(1-x+x^2)*hx

end RFT31.OriginalSix.Pilot

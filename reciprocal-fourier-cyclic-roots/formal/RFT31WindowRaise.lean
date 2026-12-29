module

public import RFT31WindowColors
public import RFT31HalfTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus Finite29.HalfGuard

variable {t ω : ℂ} {q : ℕ} {V : Chart 26}

theorem termLift (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (hq : 0 < q) (ht : t ^ (78*q) = 1) (d : ℕ) (k h j : ZMod 26) :
    follows (78*q) (1+78*d)
      (character ω k h * (atPhase V t (j+h) / atPhase V t j))
      (character ω k h *
        (atPhase V (t^(1+78*d)) (j+h) / atPhase V (t^(1+78*d)) j)) := by
  let : NeZero (78*q) := ⟨(Nat.mul_pos (by decide : 0 < 78) hq).ne'⟩
  have hm : (character ω k h * (atPhase V t (j+h) / atPhase V t j)) ^ (78*q) = 1 := by
    rw [mul_pow, div_pow, extendPower (frequencyOrder hw k h),
      wordOrder hv ht, wordOrder hv ht, div_one, mul_one]
  have he := follow_root hm (1+78*d)
  rw [mul_pow, div_pow, fixColor (frequencyOrder hw k h),
    wordTurn hv, wordTurn hv] at he
  exact he

theorem amountLift (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (hq : 0 < q) (ht : t ^ (78*q) = 1) (d : ℕ) (S : Finset (ZMod 26)) :
    follows (78*q) (1+78*d) (amount V ω S t) (amount V ω S (t^(1+78*d))) := by
  unfold amount
  apply follow_sum
  intro k _
  unfold profile transform
  apply follow_sum
  intro h _
  unfold lag
  rw [Finset.mul_sum, Finset.mul_sum]
  apply follow_sum
  intro j _
  exact termLift hv hw hq ht d k h j

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

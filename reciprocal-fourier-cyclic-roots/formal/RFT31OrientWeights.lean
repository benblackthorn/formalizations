module

public import RFT31OrientLabels
public import RFT31HalfTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus Finite29.HalfGuard

variable {t ω : ℂ} {a : ℕ} {V : Chart 26}

theorem moveSummand (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (ht : window t) (ha : a%6 = 1) (k h j : ZMod 26) :
    follows 4680 a
      (character ω k h * (atPhase V t (j+h) / atPhase V t j))
      (character ω (moveLabel a k) h *
        (atPhase V (t^a) (j+h) / atPhase V (t^a) j)) := by
  have hz : t^(78*60) = 1 := universalPower ht
  have hm : (character ω k h * (atPhase V t (j+h) / atPhase V t j)) ^ 4680 = 1 := by
    rw [show 4680 = 78*60 by decide, mul_pow, div_pow, extendPower (frequencyOrder hw k h),
      wordOrder hv hz, wordOrder hv hz, div_one, mul_one]
  have he := follow_root hm a
  rw [mul_pow, div_pow, characterMoves hw, timeFixed hv ha, timeFixed hv ha] at he
  exact he

theorem moveWeight (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (ht : window t) (ha : a%6 = 1) (k : ZMod 26) :
    follows 4680 a (profile ω (atPhase V t) k)
      (profile ω (atPhase V (t^a)) (moveLabel a k)) := by
  unfold profile transform
  apply follow_sum
  intro h _
  unfold lag
  rw [Finset.mul_sum, Finset.mul_sum]
  apply follow_sum
  intro j _
  exact moveSummand hv hw ht ha k h j

theorem moveLevel (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (ht : window t) (hu : a.Coprime 4680) (ha : a%6 = 1)
    {S : Finset (ZMod 26)} {r : ℕ}
    (he : amount V ω S t = ((26 : ℕ) : ℂ) * (r : ℂ)) :
    amount V ω (S.image (moveLabel a)) (t^a) = ((26 : ℕ) : ℂ) * (r : ℂ) := by
  have hf : follows 4680 a (amount V ω S t) (amount V ω (S.image (moveLabel a)) (t^a)) := by
    unfold amount
    rw [Finset.sum_image (labelInjective hu).injOn]
    apply follow_sum
    intro k _
    exact moveWeight hv hw ht ha k
  exact (follow_value (by decide) hu hf (he.trans (Nat.cast_mul _ _).symm)).trans
    (Nat.cast_mul _ _)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

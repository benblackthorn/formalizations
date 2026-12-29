module

public import RFT31WindowStatement
import RFT31GraphFourier
import RFT31CircleOrder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus

variable {t ω : ℂ} {q : ℕ} {V : Chart 26}

theorem extendPower {z : ℂ} (h : z ^ 78 = 1) (d : ℕ) : z ^ (78*d) = 1 := by
  rw [pow_mul, h, one_pow]

theorem fixColor {z : ℂ} (h : z ^ 78 = 1) (d : ℕ) : z ^ (1+78*d) = z := by
  rw [pow_add, pow_one, extendPower h, mul_one]

theorem colorOrder (hv : narrow 0 2 V) (j : ZMod 26) : V.start j ^ 78 = 1 :=
  enlarged (hv.1.2 j) (by decide)

theorem frequencyOrder (hw : IsPrimitiveRoot ω 26) (k h : ZMod 26) :
    character ω k h ^ 78 = 1 := by
  have he : ω ^ 78 = 1 := enlarged hw.pow_eq_one (by decide)
  have hc : (ω ^ k.val) ^ 78 = 1 := by
    rw [pow_flip ω k.val 78, he, one_pow]
  rw [character, pow_flip (ω ^ k.val) h.val 78, hc, one_pow]

theorem wordOrder (hv : narrow 0 2 V) (ht : t ^ (78*q) = 1) (j : ZMod 26) :
    atPhase V t j ^ (78*q) = 1 := by
  rw [atPhase, mul_pow, extendPower (colorOrder hv j), pow_flip t, ht, one_pow, one_mul]

theorem wordTurn (hv : narrow 0 2 V) (t : ℂ) (d : ℕ) (j : ZMod 26) :
    atPhase V t j ^ (1+78*d) = atPhase V (t^(1+78*d)) j := by
  unfold atPhase
  rw [mul_pow, fixColor (colorOrder hv j), pow_flip t]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

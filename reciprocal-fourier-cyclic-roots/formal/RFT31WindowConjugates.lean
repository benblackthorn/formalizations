module

public import RFT31WindowRaise
public import RFT31WindowChoice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus Finite29.HalfGuard

variable {t ω : ℂ} {q a m j : ℕ} {V : Chart 26}

theorem onProgression (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (hq : 0 < q) (hz : IsPrimitiveRoot (t^78) q) (ha : q = a*m)
    {S : Finset (ZMod 26)} {r : ℕ} (he : amount V ω S t = ((26 : ℕ) : ℂ) * (r : ℂ))
    (hj : usable (78*a) m j) :
    amount V ω S (t * ((t^78)^a)^j) = ((26 : ℕ) : ℂ) * (r : ℂ) := by
  have ht : t ^ (78*q) = 1 := by rw [pow_mul, hz.pow_eq_one]
  have hunit : (1 + 78*(a*j)).Coprime (78*q) := by
    rw [ha, ← Nat.mul_assoc 78 a j, ← Nat.mul_assoc 78 a m]
    exact hj
  have hc : amount V ω S t = ((26*r : ℕ) : ℂ) := he.trans (Nat.cast_mul _ _).symm
  have hf := follow_value (Nat.mul_pos (by decide : 0 < 78) hq) hunit
    (amountLift hv hw hq ht (a*j) S) hc
  have hp : t ^ (1 + 78*(a*j)) = t * ((t^78)^a)^j := by
    rw [pow_add, pow_one, pow_mul, pow_mul]
  rw [hp] at hf
  exact hf.trans (Nat.cast_mul _ _)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

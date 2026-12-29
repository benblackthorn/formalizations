module

public import RFT31P17Lag
import RFT31RigidFourier
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

variable {ξ u v : ℂ} {h : Time}

theorem half_sample (hξ : ξ ^ 3 = 1) (u : ℂ) (j : Time) :
    sample ξ u (j + 13) = sample (ξ ^ 2) u j := by
  simp only [sample, bit, repeated, opposite, RigidTrace.periodic_power hξ, pow_mul]

/-- Negating the lag exchanges the two individual parameter directions
after translating the time labels by the original half-period. -/
theorem negative_lag (hξ : ξ ^ 3 = 1) (u v : ℂ) (h : Time) :
    lag ξ u v (-h) = lag ξ v u h := by
  refine Fintype.sum_equiv (Equiv.addRight (-h + 13)) _ _ ?_
  intro j
  change sample ξ u (j + -h) * sample (ξ ^ 2) v j =
    sample ξ v (j + (-h + 13) + h) * sample (ξ ^ 2) u (j + (-h + 13))
  have he : j + (-h + 13) + h = j + 13 := by abel
  have h2 : (ξ ^ 2) ^ 3 = 1 := by rw [RigidTrace.exchange, hξ, one_pow]
  rw [he, ← add_assoc j (-h) 13, half_sample hξ, half_sample h2, folded hξ, mul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

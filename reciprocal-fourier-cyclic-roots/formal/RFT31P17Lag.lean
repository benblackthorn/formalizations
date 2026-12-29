module

public import RFT31P17Literal
public import RFT31P17Scalars
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem bit_inverse {u v : ℂ} (hu : u * v = 1) (j : Time) : bit u j * bit v j = 1 := by
  unfold bit
  split
  · exact hu
  · exact one_mul 1

theorem sample_inverse {ξ u v : ℂ} (hx : ξ ^ 3 = 1) (hu : u * v = 1) (j : Time) :
    sample ξ u j * sample (ξ ^ 2) v j = 1 := by
  have hc : ξ * ξ ^ 2 = 1 := by rw [← pow_succ']; exact hx
  rw [sample, sample, mul_mul_mul_comm, ← mul_pow, hc, one_pow, one_mul, bit_inverse hu]

theorem step_thirteen {ξ u v : ℂ} (hx : ξ ^ 3 = 1) (hu : u * v = 1) (j : Time) :
    sample ξ u (j + 13) * sample (ξ ^ 2) v j = ξ ^ digit j := by
  have hd : ξ ^ digit (j + 13) = (ξ ^ 2) ^ digit j := by
    rw [opposite, RigidTrace.periodic_power hx, pow_mul]
  have hh : bit u (j + 13) = bit u j := by rw [bit, bit, repeated]
  rw [sample, sample, hd, hh, mul_mul_mul_comm, ← mul_pow, bit_inverse hu, mul_one,
    ← sq, folded hx]

theorem lag_zero {ξ u v : ℂ} (hx : ξ ^ 3 = 1) (hu : u * v = 1) :
    lag ξ u v 0 = 26 := by
  simp only [lag, add_zero, sample_inverse hx hu]
  simp [ZMod.card]

theorem lag_half {ξ u v : ℂ} (hh : ξ + ξ ^ 2 = -1) (hx : ξ ^ 3 = 1)
    (hu : u * v = 1) : lag ξ u v 13 = -1 := by
  calc
    _ = ∑ j : Time, ξ ^ digit j :=
      Finset.sum_congr rfl fun j _ => step_thirteen hx hu j
    _ = amplitude ξ 1 1 := by simp [amplitude, sample, bit]
    _ = -1 := constant_term hh 1

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

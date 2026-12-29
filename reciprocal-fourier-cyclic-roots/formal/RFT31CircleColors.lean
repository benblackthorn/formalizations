module

public import RFT31AmplitudeStatement
public import RFT31CircleStatement
public import RFT31PeelTwist
import Mathlib.Algebra.Ring.Parity

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

/-- Signed colors are in the same integral order. -/
theorem color_mem {ρ z : ℂ} (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hz : z ^ period s = 1) : z ∈ palette ρ := by
  have he : (z ^ (3 ^ (s+1)))^2 = (1 : ℂ)^2 := by
    rw [← pow_mul, Nat.mul_comm, hz, one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
  · exact roots_mem hρ hh
  · have ho : Odd (3 ^ (s+1) : ℕ) := Nat.odd_iff.mpr (by rw [Nat.pow_mod]; simp)
    have hm : (-z) ^ (3 ^ (s+1)) = 1 := by rw [ho.neg_pow, hh, neg_neg]
    simpa only [neg_neg] using (palette ρ).neg_mem (roots_mem hρ hm)

theorem integral_pair {ρ : ℂ} (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hv : fixedOrder v (period s)) :
    ordinary v ∈ palette ρ ∧ alternating v ∈ palette ρ := by
  refine ⟨(palette ρ).sum_mem (fun j _ => color_mem hρ (hv.2 j)), ?_⟩
  exact (palette ρ).sum_mem fun j _ =>
    (palette ρ).mul_mem ((palette ρ).pow_mem ((palette ρ).neg_mem (palette ρ).one_mem) j.val)
      (color_mem hρ (hv.2 j))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

module

public import RFT31CircleStatement
public import RFT31CircleLinear
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

variable {b : ℕ} [NeZero b]

theorem shift_exponent (c d : ℂ) {i j : ℕ} (hj : j ≤ r) (ht : t ≠ 0) :
    t ^ r * ((c * t ^ i) / (d * t ^ j)) = t ^ (i + r - j) * (c / d) := by
  rw [pow_sub₀ t ht (by omega : j ≤ i + r), pow_add, div_eq_mul_inv, mul_inv_rev,
    div_eq_mul_inv]
  ring

omit [NeZero n] in
theorem stagger (hr : 2*r < b) (hv : narrow s r V) (i j : ZMod n) :
    band b r (fun t => atPhase V t i / atPhase V t j) := by
  have hi := hv.2 i
  have hj := hv.2 j
  have he : V.height i + r - V.height j < b := by omega
  exact one_term he (V.start i / V.start j) (fun _ ht => shift_exponent _ _ hj ht)

theorem lag_band (hr : 2*r < b) (hv : narrow s r V) (h : ZMod n) :
    band b r (fun t => lag (atPhase V t) h) :=
  total Finset.univ (fun j t => atPhase V t (j+h) / atPhase V t j)
    (fun j => stagger hr hv (j+h) j)

theorem value_band (hr : 2*r < b) (hv : narrow s r V) (ω : ℂ) (k : ZMod n) :
    band b r (fun t => profile ω (atPhase V t) k) :=
  total Finset.univ (fun h t => character ω k h * lag (atPhase V t) h)
    (fun h => left _ (lag_band hr hv h))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

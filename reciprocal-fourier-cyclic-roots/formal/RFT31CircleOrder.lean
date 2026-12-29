module

public import RFT31CircleStatement
public import RFT31IncidenceOrder
import RFT31GraphFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

theorem period_pos (s : ℕ) : 0 < period s := Nat.mul_pos (by decide) (pow_pos (by decide) _)

omit [NeZero n] in
theorem phase_order (hv : narrow s r V) (ht : t ^ period s = 1) :
    fixedOrder (atPhase V t) (period s) := by
  refine ⟨hv.1.1, fun j => ?_⟩
  rw [atPhase, mul_pow, hv.1.2, pow_flip t, ht, one_pow, mul_one]

theorem enlarged {k l : ℕ} {z : ℂ} (h : z ^ k = 1) (hd : k ∣ l) : z ^ l = 1 :=
  (raise_power (h.trans (one_pow k).symm) hd).trans (one_pow _)

omit [NeZero n] in
theorem phase_lcm (hv : narrow s r V) (hq : 0 < q) (ht : t ^ q = 1) :
    fixedOrder (atPhase V t) (Nat.lcm (period s) q) := by
  let C := Nat.lcm (period s) q
  have ha : t ^ C = 1 := enlarged ht (Nat.dvd_lcm_right _ _)
  refine ⟨Nat.lcm_pos hv.1.1 hq, fun j => ?_⟩
  have hb : V.start j ^ C = 1 := enlarged (hv.1.2 j) (Nat.dvd_lcm_left _ _)
  rw [atPhase, mul_pow, hb, pow_flip t, ha, one_pow, mul_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

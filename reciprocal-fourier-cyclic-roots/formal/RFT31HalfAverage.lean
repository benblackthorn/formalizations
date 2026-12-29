module

import RFT31ShortIndicator
public import RFT31HalfMoment

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem average (hc : represents f c) (ht : t ≠ 0)
    (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m) :
    (∑ j ∈ Finset.range m, f (t * v^j)) = (m : ℂ) * c 2 := by
  have hp : 0 < m := by omega
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [Finset.mul_sum]
  simp only [at_twist hc ht (hv.ne_zero hp.ne')]
  rw [Finset.sum_comm, Finset.sum_eq_single (2 : ZMod 5)]
  · rw [show (2 : ZMod 5).val = 2 by decide]
    simp only [div_self (pow_ne_zero 2 (hv.ne_zero hp.ne')), one_pow, one_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro l _ hl
    have h1 (a : ℕ) : (v^a)^m = 1 := by rw [pow_flip, hv.pow_eq_one, one_pow]
    rw [← Finset.sum_mul, ShortRelation.geometric hp (h1 l.val) (h1 2),
      ite_eq_right (mt (middle_only hv hm l).mp hl), zero_mul]
  · simp

theorem three_average (hc : represents f c) (hu : IsPrimitiveRoot u 3) :
    (∑ j ∈ Finset.range 3, f (u^j)) = 3*c 2 := by
  simpa only [one_mul, Nat.cast_ofNat] using average hc (t := 1) one_ne_zero hu le_rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

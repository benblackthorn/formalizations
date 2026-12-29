module

import RFT31ShortIndicator
public import RFT31HalfFive

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

variable {D K e : ℂ}

theorem cube_balance (hc : c 1 ^ 3 + c 3 ^ 3 = 0) (he : e^6 = 1) (D K : ℂ) :
    (fifth c D K e 1)^3 + (fifth c D K e 3)^3 = 0 := by
  rw [fifth, fifth, ite_eq_right (by decide : (1 : ZMod 5) ≠ 2),
    ite_eq_right (by decide : (3 : ZMod 5) ≠ 2), show (1 : ZMod 5).val = 1 by decide,
    show (3 : ZMod 5).val = 3 by decide]
  linear_combination (D^3*e^3) * hc + D^3*e^3*(c 3)^3 * he

theorem impossible (hc : represents f c) (hm : c 2 = -1)
    (hb : c 1 ^ 3 + c 3 ^ 3 = 0) (hv : IsPrimitiveRoot v 5) (he : e^6 = 1)
    (hk : K ≠ 0) (h : ∀ j : ZMod 5, j ≠ 0 → K = D*(f (e * v^j.val) + 1)) : False := by
  have hn := ShortRelation.nonzero (by decide) he
  have hz (j : ZMod 5) (hj : j ≠ 0) : transform v (fifth c D K e) j = 0 := by
    rw [evaluate hc hn hv, ← h j hj, sub_self, mul_zero]
  have h3 := cube_balance hb he D K
  rw [off_zero hv hz 1, off_zero hv hz 3] at h3
  have hm' : fifth c D K e 2 = -(e^2*K) := by
    rw [fifth, ite_eq_left rfl, show (2 : ZMod 5).val = 2 by decide, hm]
    ring
  rw [hm', ← two_mul] at h3
  exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    (pow_ne_zero 3 (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hn) hk))) h3

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

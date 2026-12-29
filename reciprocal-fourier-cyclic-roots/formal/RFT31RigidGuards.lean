module

public import RFT31RigidSigns
public import RFT31RigidPalette
import RFT31RigidHalf

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem half_lag (b : Bool) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 9) :
    autocorrelation (rigid b) ξ 13 = -1 := by
  change (∑ j : Time, ξ ^ (difference (rigid b) 13 j).val) = -1
  rw [plain]
  simp only [halves]
  exact uniform_eval hξ

theorem jump_energy {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 9) :
    jump ξ * (starRingEnd ℂ) (jump ξ) = 27 := by
  have hn := hξ.ne_zero (by decide)
  have hp : ξ ^ 3 * ξ ^ 6 = 1 := by rw [← pow_add]; exact hξ.pow_eq_one
  have hc : (starRingEnd ℂ) (ξ ^ 3) = ξ ^ 6 :=
    mul_left_cancel₀ (pow_ne_zero 3 hn)
      ((unit_conj_power (unit_conj hξ (by decide)) 3).trans hp.symm)
  have hd : (starRingEnd ℂ) (ξ ^ 6) = ξ ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 6 hn)
      ((unit_conj_power (unit_conj hξ (by decide)) 6).trans ((mul_comm _ _).trans hp).symm)
  have hs : ξ ^ 3 + ξ ^ 6 = -1 := by
    calc
      _ = (1 + ξ ^ 3 + ξ ^ 6) - 1 := by ring
      _ = -1 := by rw [third hξ]; ring
  rw [jump, map_mul, map_sub, hc, hd, map_ofNat]
  calc
    _ = 9 * (4 * (ξ ^ 3 * ξ ^ 6) - (ξ ^ 3 + ξ ^ 6) ^ 2) := by ring
    _ = 27 := by rw [hp, hs]; norm_num

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
